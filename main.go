// mdnsplane: mDNS server (announcer) and multicast proxy/reflector (IPv4 + IPv6)
// Single-binary utility written in Go with Cobra CLI, JSON config, per-interface ACLs,
// Prometheus metrics, a stats command, file logging, and a console runtime view.
//
// Commands:
//   serve  — Announce a host/service over mDNS (Bonjour/Avahi-compatible)
//   proxy  — Reflect/bridge mDNS between interfaces/subnets (IPv4 & IPv6)
//   stats  — Print runtime and traffic stats (use --details for allocations & per-IF breakdown)
//
// Build:
//   go mod init example.com/mdnsplane
//   go get github.com/spf13/cobra@v1.8.0
//   go get github.com/grandcat/zeroconf@v1.0.0
//   go get golang.org/x/net/ipv4@latest
//   go get golang.org/x/net/ipv6@latest
//   go get github.com/prometheus/client_golang@v1.19.1
//   go get github.com/rivo/tview@v0.0.0-20230821191415-8b73b6a5c1e9
//   go get github.com/gdamore/tcell/v2@v2.6.0
//   go build -trimpath -ldflags "-s -w" -o mdnsplane

package main

import (
	"bufio"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"hash/fnv"
	"io"
	"log"
	"net"
	"net/http"
	"os"
	"path/filepath"
	"runtime"
	"sort"
	"strings"
	"sync"
	"sync/atomic"
	"syscall"
	"time"

	"github.com/gdamore/tcell/v2"
	"github.com/grandcat/zeroconf"
	"github.com/prometheus/client_golang/prometheus"
	"github.com/prometheus/client_golang/prometheus/promauto"
	"github.com/prometheus/client_golang/prometheus/promhttp"
	"github.com/rivo/tview"
	"github.com/spf13/cobra"
	"golang.org/x/net/ipv4"
	"golang.org/x/net/ipv6"
)

const (
	mdnsPort      = 5353
	mdnsGroupV4   = "224.0.0.251"
	mdnsGroupV6   = "ff02::fb"
	defaultLog    = "mdnsplane.log"
	defaultMetric = ":9465"
)

// --------------------------- Config ---------------------------

type ServiceCfg struct {
	Type string   `json:"type"`
	Name string   `json:"name"`
	Port int      `json:"port"`
	Host string   `json:"host"`
	TXT  []string `json:"txt"`

	IPs []string `json:"ips,omitempty"`
}

type ACL struct { // per-interface ACL
	Allow []string `json:"allow"` // PTR suffixes allowed; empty means allow all (unless denied)
	Deny  []string `json:"deny"`  // PTR suffixes denied (wins over Allow)
}

type Config struct {
	Ifaces          []string       `json:"ifaces"`
	Allow           []string       `json:"allow"`
	Quiet           bool           `json:"quiet"`
	MetricsAddr     string         `json:"metrics_addr"`
	ACLs            map[string]ACL `json:"acls"`
	Services        []ServiceCfg   `json:"services,omitempty"`
	ConsoleMaxLines int            `json:"console_max_lines,omitempty"`
	LogPackets      bool           `json:"log_packets"`
}

// --------------------------- Daemon (logger + console) ---------------------------

type Daemon struct {
	logger   *log.Logger
	console  *ConsoleUI
	nocolour bool
}

// NewDaemon constructs the logger + (optional) tview console UI.
// Waits (briefly) for the UI loop to mark itself started so first logs are guaranteed visible.
func NewDaemon(logger *log.Logger, nocolour bool, console bool, maxLines int) *Daemon {
	// fmt.Fprintf(os.Stderr, "[DEBUG] NewDaemon: nocolour=%v console=%v maxLines=%d\n", nocolour, console, maxLines)

	d := &Daemon{logger: logger, nocolour: nocolour}
	if console {
		// fmt.Fprintf(os.Stderr, "[DEBUG] NewDaemon: constructing ConsoleUI...\n")
		ui := NewConsoleUI(nocolour, maxLines)
		d.console = ui

		// fmt.Fprintf(os.Stderr, "[DEBUG] NewDaemon: starting ConsoleUI.Run goroutine...\n")
		go func() {
			if err := ui.Run(); err != nil && d.logger != nil {
				d.logger.Printf("console ui error: %v", err)
			}
		}()

		// Block a short time for ui.started to become true (Run() sets it).
		deadline := time.Now().Add(750 * time.Millisecond)
		for !ui.started.Load() && time.Now().Before(deadline) {
			time.Sleep(10 * time.Millisecond)
		}
		// fmt.Fprintf(os.Stderr, "[DEBUG] NewDaemon: ui.started=%v (after wait)\n", ui.started.Load())

		// Now it’s safe to emit an initial breadcrumb to both file and console.
		d.logf("console: started")
	} else {
		// fmt.Fprintf(os.Stderr, "[DEBUG] NewDaemon: console disabled\n")
	}
	return d
}

func (d *Daemon) logf(format string, args ...any) {
	msg := fmt.Sprintf(format, args...)
	if d.logger != nil {
		d.logger.Print(msg) // clean file logger
	}
	// Only append to the console after the UI loop has started.
	if d.console != nil && d.console.started.Load() {
		d.console.Append(msg)
	}
}

func (d *Daemon) errorf(format string, args ...any) {
	msg := fmt.Sprintf(format, args...)
	if d.logger != nil {
		d.logger.Print("[ERROR] " + msg)
	}
	// Only append to the console after the UI loop has started.
	if d.console != nil && d.console.started.Load() {
		if d.nocolour {
			d.console.Append("[ERROR] " + msg)
		} else {
			d.console.Append("[red::b]ERROR[-:-:-] " + msg)
		}
	}
}

// setupLogger: file-only if path set, else stdout. (Parity with dhcplane.)
func setupLogger(path string) (*log.Logger, error) {
	// fmt.Fprintf(os.Stderr, "[DEBUG] setupLogger: path=%q\n", path)

	var w io.Writer
	if strings.TrimSpace(path) == "" {
		// fmt.Fprintf(os.Stderr, "[DEBUG] setupLogger: using stdout\n")
		w = os.Stdout
	} else {
		dir := filepath.Dir(path)
		if dir != "." && dir != "" {
			if err := os.MkdirAll(dir, 0o755); err != nil {
				// fmt.Fprintf(os.Stderr, "[DEBUG] setupLogger: MkdirAll(%q) error: %v\n", dir, err)
				return nil, fmt.Errorf("make log dir %s: %w", dir, err)
			}
		}
		f, err := os.OpenFile(path, os.O_CREATE|os.O_WRONLY|os.O_APPEND, 0o644)
		if err != nil {
			// fmt.Fprintf(os.Stderr, "[DEBUG] setupLogger: OpenFile(%q) error: %v\n", path, err)
			return nil, fmt.Errorf("open log file %s: %w", path, err)
		}
		// fmt.Fprintf(os.Stderr, "[DEBUG] setupLogger: opened log file %q\n", path)
		w = f
	}
	l := log.New(w, "", log.LstdFlags|log.Lmicroseconds)
	// fmt.Fprintf(os.Stderr, "[DEBUG] setupLogger: logger created\n")
	return l, nil
}

// --------------------------- Globals ---------------------------

var (
	cfgPath         string
	logPath         string
	consoleOn       bool
	nocolourFlag    bool
	consoleMaxLines int
	quietFlag       bool
	metricsAddr     string

	currentCfg = &Config{}
	d          *Daemon

	uptimeStart = time.Now()
)

// Prometheus metrics
var (
	mPacketsRead = promauto.NewCounterVec(
		prometheus.CounterOpts{Name: "mdnsplane_packets_read_total", Help: "Packets read on interface"},
		[]string{"iface", "ipver"},
	)
	mPacketsFwd = promauto.NewCounterVec(
		prometheus.CounterOpts{Name: "mdnsplane_packets_forwarded_total", Help: "Packets forwarded src->dst"},
		[]string{"src", "dst", "ipver"},
	)
	mPacketsDroppedDu = promauto.NewCounter(
		prometheus.CounterOpts{Name: "mdnsplane_packets_dropped_duplicate_total", Help: "Dropped due to de-dup"},
	)
	mPacketsDroppedFl = promauto.NewCounter(
		prometheus.CounterOpts{Name: "mdnsplane_packets_dropped_filtered_total", Help: "Dropped due to filter/ACL"},
	)
	mErrors = promauto.NewCounter(
		prometheus.CounterOpts{Name: "mdnsplane_errors_total", Help: "I/O or join errors"},
	)
	mInterfaces = promauto.NewGauge(
		prometheus.GaugeOpts{Name: "mdnsplane_interfaces", Help: "Number of active interfaces"},
	)
)

// Local stats (for `stats` command)
var (
	stReadV4   atomic.Uint64
	stReadV6   atomic.Uint64
	stFwd      atomic.Uint64
	stDupDrop  atomic.Uint64
	stFiltDrop atomic.Uint64
)

// --------------------------- Cobra ---------------------------

var rootCmd = &cobra.Command{
	Use:   "mdnsplane",
	Short: "mDNS announcer and multicast proxy (IPv4/IPv6) with ACLs & metrics",
	PersistentPreRunE: func(cmd *cobra.Command, args []string) error {
		// Parse config (if provided)
		if strings.TrimSpace(cfgPath) != "" {
			b, err := os.ReadFile(cfgPath)
			if err != nil {
				return fmt.Errorf("read config: %w", err)
			}
			if err := json.Unmarshal(b, currentCfg); err != nil {
				return fmt.Errorf("parse config: %w", err)
			}
		}

		// Apply overrides
		if metricsAddr != "" {
			currentCfg.MetricsAddr = metricsAddr
		}
		if currentCfg.ConsoleMaxLines > 0 && !cmd.Flags().Changed("console-max-lines") {
			consoleMaxLines = currentCfg.ConsoleMaxLines
		}

		// Logger + Console (dhcplane pattern)
		logger, err := setupLogger(logPath)
		if err != nil {
			return err
		}
		d = NewDaemon(logger, nocolourFlag, consoleOn, consoleMaxLines)
		d.logf("mdnsplane %s/%s | log=%s | console=%v", runtime.GOOS, runtime.GOARCH, logPath, consoleOn)

		// Metrics
		if addr := strings.TrimSpace(valOr(currentCfg.MetricsAddr, defaultMetric)); addr != "" {
			go runMetricsHTTP(d, addr)
		}
		return nil
	},
}

var serveCmd = &cobra.Command{
	Use:   "serve",
	Short: "Announce an mDNS service",
	RunE: func(cmd *cobra.Command, args []string) error {
		mergeServeFlags(currentCfg, cmd)
		return runServe(d, currentCfg)
	},
}

var proxyCmd = &cobra.Command{
	Use:   "proxy",
	Short: "Reflect mDNS between interfaces (IPv4 & IPv6)",
	RunE: func(cmd *cobra.Command, args []string) error {
		mergeProxyFlags(currentCfg, cmd)
		return runProxy(d, currentCfg)
	},
}

var statsCmd = &cobra.Command{
	Use:   "stats",
	Short: "Print runtime and traffic stats",
	RunE: func(cmd *cobra.Command, args []string) error {
		details, _ := cmd.Flags().GetBool("details")
		printStats(details)
		return nil
	},
}

// --------------------------- main ---------------------------

func main() {
	rootCmd.PersistentFlags().StringVar(&cfgPath, "config", "", "Path to JSON config file")
	rootCmd.PersistentFlags().StringVar(&logPath, "log", defaultLog, "Path to log file (default: ./mdnsplane.log)")
	rootCmd.PersistentFlags().BoolVar(&consoleOn, "console", false, "Enable interactive console (tview) and route logs there (file remains clean)")
	rootCmd.PersistentFlags().BoolVar(&nocolourFlag, "nocolour", false, "Disable colour in console view")
	rootCmd.PersistentFlags().IntVar(&consoleMaxLines, "console-max-lines", 10000, "Max lines kept in console ring buffer")
	rootCmd.PersistentFlags().BoolVar(&quietFlag, "quiet", false, "Reduce log verbosity")
	rootCmd.PersistentFlags().StringVar(&metricsAddr, "metrics-addr", defaultMetric, "Prometheus metrics HTTP listen address (empty to disable)")

	serveCmd.Flags().String("service", "_http._tcp", "Service type, e.g. _http._tcp, _ssh._tcp")
	serveCmd.Flags().String("name", "Example Service", "Instance name (Bonjour display name)")
	serveCmd.Flags().Int("port", 8080, "Service port")
	serveCmd.Flags().String("host", "", "FQDN host override (not used by zeroconf v1.0.0)")
	serveCmd.Flags().String("txt", "", "TXT records (space-separated key=val). Example: k1=v1 k2=v2")

	proxyCmd.Flags().String("ifaces", "", "Comma-separated interface names to bridge. Empty=auto-select multicast-up IPv4/IPv6 ifaces")
	proxyCmd.Flags().String("allow", "", "Comma-separated service types (PTR suffix) to forward globally; empty=all")

	statsCmd.Flags().Bool("details", false, "Show allocation and per-IF details")

	rootCmd.AddCommand(serveCmd, proxyCmd, statsCmd)

	flag.CommandLine.Parse([]string{})

	if err := rootCmd.Execute(); err != nil {
		fmt.Fprintln(os.Stderr, "error:", err)
		os.Exit(1)
	}
}

// ------------------------ Serve Mode ------------------------

// runServe announces one or more mDNS services and (optionally) logs every mDNS packet on the link.
func runServe(d *Daemon, conf *Config) error {
	// Build the set of services to register: require conf.Services (legacy single Service has been removed).
	if len(conf.Services) == 0 {
		return fmt.Errorf("no services configured; add entries under \"services\" or pass --service/--name/--port on the CLI")
	}

	// Register all services (local or proxy depending on Host/IPs).
	servers := make([]*zeroconf.Server, 0, len(conf.Services))
	for _, s := range conf.Services {
		stype := valOr(s.Type, "_http._tcp")
		sname := valOr(s.Name, "Example Service")
		sport := intOr(s.Port, 8080)
		txt := s.TXT

		var srv *zeroconf.Server
		var err error

		// If Host or IPs are provided, advertise **on behalf of another host** (proxy mode).
		if strings.TrimSpace(s.Host) != "" || len(s.IPs) > 0 {
			// Domain is "local." for mDNS.
			srv, err = zeroconf.RegisterProxy(sname, stype, "local.", sport, s.Host, s.IPs, txt, nil)
			if err != nil {
				return fmt.Errorf("register proxy mdns (%s %s): %w", sname, stype, err)
			}
			d.logf("mDNS proxy announced: name=%q type=%q port=%d host=%q ips=%v txt=%v", sname, stype, sport, s.Host, s.IPs, txt)
		} else {
			// Advertise a service for this machine.
			srv, err = zeroconf.Register(sname, stype, "local.", sport, txt, nil)
			if err != nil {
				return fmt.Errorf("register mdns (%s %s): %w", sname, stype, err)
			}
			d.logf("mDNS service announced: name=%q type=%q port=%d txt=%v", sname, stype, sport, txt)
		}
		servers = append(servers, srv)
	}

	d.logf("Press Ctrl+C to stop…")

	// Optional packet sniffer: uses multicast listeners to coexist with Avahi/others.
	if conf.LogPackets {
		var want string
		if len(conf.Ifaces) > 0 {
			want = strings.Join(conf.Ifaces, ",")
		}
		ifcs, err := selectIfaces(want)
		if err != nil {
			d.errorf("serve-sniffer: interface select: %v", err)
		} else {
			for _, ifc := range ifcs {
				s, err := openSnifferOnInterface(d, &ifc)
				if err != nil {
					d.errorf("serve-sniffer: open %s: %v", ifc.Name, err)
					continue
				}
				if s.p4 != nil {
					go serveReadLoopV4(d, s)
				}
				if s.p6 != nil {
					go serveReadLoopV6(d, s)
				}
				d.logf("serve-sniffer: listening mDNS on %s (index=%d) v4=%v v6=%v", ifc.Name, ifc.Index, s.p4 != nil, s.p6 != nil)
			}
		}
	}

	// Clean shutdown of all registrations on exit.
	defer func() {
		for _, srv := range servers {
			if srv != nil {
				srv.Shutdown()
			}
		}
	}()

	select {}
}

// openSnifferOnInterface opens read-only multicast sockets that *coexist* with other mDNS listeners.
// IMPORTANT: Enable multicast loopback so we also see packets sent by the local host.
func openSnifferOnInterface(d *Daemon, ifc *net.Interface) (*ifaceSock, error) {
	s := &ifaceSock{
		ifc:    ifc,
		maddr4: &net.UDPAddr{IP: net.ParseIP(mdnsGroupV4), Port: mdnsPort},
		maddr6: &net.UDPAddr{IP: net.ParseIP(mdnsGroupV6), Port: mdnsPort},
	}

	// IPv4 multicast listener (shared)
	if uc4, err := net.ListenMulticastUDP("udp4", ifc, s.maddr4); err == nil {
		p4 := ipv4.NewPacketConn(uc4)
		_ = p4.SetMulticastLoopback(true)
		s.uc4, s.p4 = uc4, p4
	} else {
		d.errorf("iface %s: ipv4 multicast listen failed: %v", ifc.Name, err)
	}

	// IPv6 multicast listener (shared)
	if uc6, err := net.ListenMulticastUDP("udp6", ifc, s.maddr6); err == nil {
		p6 := ipv6.NewPacketConn(uc6)
		_ = p6.SetMulticastLoopback(true)
		s.uc6, s.p6 = uc6, p6
	} else {
		d.errorf("iface %s: ipv6 multicast listen failed: %v", ifc.Name, err)
	}

	if s.p4 == nil && s.p6 == nil {
		return nil, errors.New("no IPv4/IPv6 mcast listener on iface")
	}
	return s, nil
}

func mergeServeFlags(base *Config, cmd *cobra.Command) {
	// If the user supplied single-service flags, synthesize one ServiceCfg and append it.
	// We **do not** mutate existing base.Services entries.
	f := cmd.Flags()

	changed := f.Changed("service") || f.Changed("name") || f.Changed("port") || f.Changed("host") || f.Changed("txt")
	if !changed {
		return
	}

	stype, _ := f.GetString("service")
	if strings.TrimSpace(stype) == "" {
		stype = "_http._tcp"
	}
	sname, _ := f.GetString("name")
	if strings.TrimSpace(sname) == "" {
		sname = "Example Service"
	}
	port, _ := f.GetInt("port")
	if port == 0 {
		port = 8080
	}
	host, _ := f.GetString("host")
	txtRaw, _ := f.GetString("txt")

	svc := ServiceCfg{
		Type: stype,
		Name: sname,
		Port: port,
		Host: host,
		TXT:  splitTXT(txtRaw),
	}

	// Append the synthesized service to the list.
	base.Services = append(base.Services, svc)
}

// ------------------------ Proxy Mode ------------------------

type ifaceSock struct {
	ifc    *net.Interface
	uc4    *net.UDPConn
	p4     *ipv4.PacketConn
	uc6    *net.UDPConn
	p6     *ipv6.PacketConn
	maddr4 *net.UDPAddr
	maddr6 *net.UDPAddr
	acl    ACL
}

type forwarder struct {
	d          *Daemon
	socks      []*ifaceSock
	allow      map[string]struct{}
	seen       *seenCache
	logPackets bool
}

func runProxy(d *Daemon, conf *Config) error {
	var ifcsv string
	if len(conf.Ifaces) > 0 {
		ifcsv = strings.Join(conf.Ifaces, ",")
	}
	ifcs, err := selectIfaces(ifcsv)
	if err != nil {
		return err
	}
	if len(ifcs) < 2 {
		return fmt.Errorf("need at least two interfaces to proxy, got %d", len(ifcs))
	}

	mInterfaces.Set(float64(len(ifcs)))

	allow := map[string]struct{}{}
	for _, a := range conf.Allow {
		if s := strings.TrimSpace(a); s != "" {
			allow[s] = struct{}{}
		}
	}

	var socks []*ifaceSock
	for _, ifc := range ifcs {
		s, err := openOnInterface(d, &ifc)
		if err != nil {
			mErrors.Inc()
			return fmt.Errorf("iface %s: %w", ifc.Name, err)
		}
		if conf.ACLs != nil {
			if acl, ok := conf.ACLs[ifc.Name]; ok {
				s.acl = normalizeACL(acl)
			}
		}
		socks = append(socks, s)
		d.logf("listening mDNS on %s (index=%d) v4=%v v6=%v", ifc.Name, ifc.Index, s.p4 != nil, s.p6 != nil)
	}
	fw := &forwarder{
		d:          d,
		socks:      socks,
		allow:      allow,
		seen:       newSeenCache(8192, 2*time.Second),
		logPackets: conf.LogPackets,
	}
	return fw.loop()
}

func mergeProxyFlags(base *Config, cmd *cobra.Command) {
	f := cmd.Flags()
	if f.Changed("ifaces") {
		v, _ := f.GetString("ifaces")
		if strings.TrimSpace(v) != "" {
			base.Ifaces = splitCSV(v)
		}
	}
	if f.Changed("allow") {
		v, _ := f.GetString("allow")
		if strings.TrimSpace(v) != "" {
			base.Allow = splitCSV(v)
		} else {
			base.Allow = nil
		}
	}
}

func normalizeACL(a ACL) ACL {
	trim := func(xs []string) []string {
		out := make([]string, 0, len(xs))
		for _, x := range xs {
			x = strings.TrimSpace(x)
			if x != "" {
				out = append(out, x)
			}
		}
		return out
	}
	a.Allow = trim(a.Allow)
	a.Deny = trim(a.Deny)
	return a
}

func selectIfaces(csv string) ([]net.Interface, error) {
	all, err := net.Interfaces()
	if err != nil {
		return nil, err
	}

	var want map[string]struct{}
	if strings.TrimSpace(csv) != "" {
		want = map[string]struct{}{}
		for _, name := range strings.Split(csv, ",") {
			want[strings.TrimSpace(name)] = struct{}{}
		}
	}

	var out []net.Interface
	for _, ifc := range all {
		if want != nil {
			if _, ok := want[ifc.Name]; !ok {
				continue
			}
		}
		if (ifc.Flags&net.FlagUp) == 0 || (ifc.Flags&net.FlagMulticast) == 0 || (ifc.Flags&net.FlagLoopback) != 0 {
			continue
		}
		addrs, _ := ifc.Addrs()
		v4orv6 := false
		for _, a := range addrs {
			if ipn, ok := a.(*net.IPNet); ok {
				ip := ipn.IP
				if ip.To4() != nil || ip.To16() != nil {
					v4orv6 = true
					break
				}
			}
		}
		if !v4orv6 {
			continue
		}
		out = append(out, ifc)
	}
	if len(out) == 0 {
		return nil, errors.New("no suitable interfaces found (need multicast IPv4/IPv6)")
	}
	if want != nil {
		sort.SliceStable(out, func(i, j int) bool {
			ai := strings.Index(","+csv+",", ","+out[i].Name+",")
			aj := strings.Index(","+csv+",", ","+out[j].Name+",")
			return ai < aj
		})
	}
	return out, nil
}

func openOnInterface(d *Daemon, ifc *net.Interface) (*ifaceSock, error) {
	s := &ifaceSock{ifc: ifc, maddr4: &net.UDPAddr{IP: net.ParseIP(mdnsGroupV4), Port: mdnsPort}, maddr6: &net.UDPAddr{IP: net.ParseIP(mdnsGroupV6), Port: mdnsPort}}
	// IPv4
	if uc4, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4zero, Port: mdnsPort}); err == nil {
		p4 := ipv4.NewPacketConn(uc4)
		if err := p4.SetControlMessage(ipv4.FlagDst|ipv4.FlagInterface, true); err != nil {
			return nil, err
		}
		if err := p4.JoinGroup(ifc, &net.UDPAddr{IP: s.maddr4.IP}); err != nil {
			return nil, err
		}
		if err := p4.SetMulticastInterface(ifc); err != nil {
			return nil, err
		}
		_ = p4.SetMulticastLoopback(false)
		s.uc4, s.p4 = uc4, p4
	} else {
		d.errorf("iface %s: ipv4 disabled: %v", ifc.Name, err)
	}
	// IPv6
	if uc6, err := net.ListenUDP("udp6", &net.UDPAddr{IP: net.IPv6unspecified, Port: mdnsPort}); err == nil {
		p6 := ipv6.NewPacketConn(uc6)
		if err := p6.SetControlMessage(ipv6.FlagDst|ipv6.FlagInterface, true); err != nil {
			return nil, err
		}
		if err := p6.JoinGroup(ifc, &net.UDPAddr{IP: s.maddr6.IP}); err != nil {
			return nil, err
		}
		if err := p6.SetMulticastInterface(ifc); err != nil {
			return nil, err
		}
		_ = p6.SetMulticastLoopback(false)
		s.uc6, s.p6 = uc6, p6
	} else {
		d.errorf("iface %s: ipv6 disabled: %v", ifc.Name, err)
	}
	if s.p4 == nil && s.p6 == nil {
		return nil, errors.New("no IPv4/IPv6 mcast on iface")
	}
	return s, nil
}

func (fw *forwarder) loop() error {
	var wg sync.WaitGroup
	for _, s := range fw.socks {
		if s.p4 != nil {
			wg.Add(1)
			go fw.readLoopV4(&wg, s)
		}
		if s.p6 != nil {
			wg.Add(1)
			go fw.readLoopV6(&wg, s)
		}
	}
	wg.Wait()
	return nil
}

func (fw *forwarder) readLoopV4(wg *sync.WaitGroup, s *ifaceSock) {
	defer wg.Done()
	buf := make([]byte, 9000)
	for {
		n, _, _, err := s.p4.ReadFrom(buf)
		if err != nil {
			mErrors.Inc()
			fw.d.errorf("%s v4 read: %v", s.ifc.Name, err)
			return
		}
		if n == 0 {
			continue
		}
		mPacketsRead.WithLabelValues(s.ifc.Name, "4").Inc()
		stReadV4.Add(1)
		pkt := append([]byte(nil), buf[:n]...)

		// NEW: per-packet logging (query/response, counts, first question/type)
		if fw.logPackets {
			logPacketSummary(fw.d, s.ifc.Name, 4, pkt)
		}

		fw.handlePacket(s, pkt, 4)
	}
}

func (fw *forwarder) readLoopV6(wg *sync.WaitGroup, s *ifaceSock) {
	defer wg.Done()
	buf := make([]byte, 9000)
	for {
		n, _, _, err := s.p6.ReadFrom(buf)
		if err != nil {
			mErrors.Inc()
			fw.d.errorf("%s v6 read: %v", s.ifc.Name, err)
			return
		}
		if n == 0 {
			continue
		}
		mPacketsRead.WithLabelValues(s.ifc.Name, "6").Inc()
		stReadV6.Add(1)
		pkt := append([]byte(nil), buf[:n]...)

		// NEW: per-packet logging (query/response, counts, first question/type)
		if fw.logPackets {
			logPacketSummary(fw.d, s.ifc.Name, 6, pkt)
		}

		fw.handlePacket(s, pkt, 6)
	}
}

func serveReadLoopV4(d *Daemon, s *ifaceSock) {
	buf := make([]byte, 9000)
	for {
		n, _, _, err := s.p4.ReadFrom(buf)
		if err != nil {
			mErrors.Inc()
			d.errorf("serve-sniffer %s v4 read: %v", s.ifc.Name, err)
			return
		}
		if n == 0 {
			continue
		}
		mPacketsRead.WithLabelValues(s.ifc.Name, "4").Inc()
		stReadV4.Add(1)
		pkt := append([]byte(nil), buf[:n]...)
		logPacketSummary(d, s.ifc.Name, 4, pkt)
	}
}

func serveReadLoopV6(d *Daemon, s *ifaceSock) {
	buf := make([]byte, 9000)
	for {
		n, _, _, err := s.p6.ReadFrom(buf)
		if err != nil {
			mErrors.Inc()
			d.errorf("serve-sniffer %s v6 read: %v", s.ifc.Name, err)
			return
		}
		if n == 0 {
			continue
		}
		mPacketsRead.WithLabelValues(s.ifc.Name, "6").Inc()
		stReadV6.Add(1)
		pkt := append([]byte(nil), buf[:n]...)
		logPacketSummary(d, s.ifc.Name, 6, pkt)
	}
}

// logPacketSummary prints one compact line per packet.
// Example:
//
//	mdns [Q] if=eth0 v4 QD=1 AN=0 NS=0 AR=0 name=_http._tcp.local. type=PTR
//	mdns [R] if=eth0 v4 QD=0 AN=2 NS=0 AR=2
func logPacketSummary(d *Daemon, ifname string, ipver int, pkt []byte) {
	if len(pkt) < 12 {
		d.logf("mdns [.] if=%s v%d <short %dB>", ifname, ipver, len(pkt))
		return
	}
	flags := int(pkt[2])<<8 | int(pkt[3])
	qr := (flags & 0x8000) != 0 // RFC 1035: QR bit is msb of the flags
	qd := int(pkt[4])<<8 | int(pkt[5])
	an := int(pkt[6])<<8 | int(pkt[7])
	ns := int(pkt[8])<<8 | int(pkt[9])
	ar := int(pkt[10])<<8 | int(pkt[11])

	prefix := "Q"
	if qr {
		prefix = "R"
	}

	// Try to extract the first question (name + type)
	var extra string
	if qd > 0 {
		if name, qtype, ok := firstQuestion(pkt); ok {
			extra = fmt.Sprintf(" name=%s type=%s", name, dnsTypeToString(qtype))
		}
	}
	d.logf("mdns [%s] if=%s v%d QD=%d AN=%d NS=%d AR=%d%s", prefix, ifname, ipver, qd, an, ns, ar, extra)
}

// firstQuestion returns the first question name and type code.
func firstQuestion(pkt []byte) (name string, qtype int, ok bool) {
	if len(pkt) < 12 {
		return "", 0, false
	}
	qd := int(pkt[4])<<8 | int(pkt[5])
	off := 12
	if qd == 0 {
		return "", 0, false
	}
	nm, nOff, ok := parseDNSName(pkt, off)
	if !ok {
		return "", 0, false
	}
	off = nOff
	if off+4 > len(pkt) {
		return "", 0, false
	}
	qtype = int(pkt[off])<<8 | int(pkt[off+1])
	// qclass := int(pkt[off+2])<<8 | int(pkt[off+3]) // not used
	return nm, qtype, true
}

func dnsTypeToString(t int) string {
	switch t {
	case 1:
		return "A"
	case 12:
		return "PTR"
	case 16:
		return "TXT"
	case 28:
		return "AAAA"
	case 33:
		return "SRV"
	case 255:
		return "ANY"
	default:
		return fmt.Sprintf("%d", t)
	}
}

func (fw *forwarder) handlePacket(src *ifaceSock, pkt []byte, ipver int) {
	if len(fw.allow) > 0 && !packetAllowed(pkt, fw.allow) {
		mPacketsDroppedFl.Inc()
		stFiltDrop.Add(1)
		return
	}
	if !applyACL(pkt, src.acl) {
		mPacketsDroppedFl.Inc()
		stFiltDrop.Add(1)
		return
	}
	key := hashPacket(pkt, src.ifc.Index)
	if fw.seen.has(key) {
		mPacketsDroppedDu.Inc()
		stDupDrop.Add(1)
		return
	}
	fw.seen.add(key)
	fw.fwd(src, pkt, ipver)
}

func (fw *forwarder) fwd(src *ifaceSock, pkt []byte, ipver int) {
	for _, dst := range fw.socks {
		if dst == src {
			continue
		}
		var err error
		if ipver == 4 && dst.p4 != nil {
			_ = dst.p4.SetMulticastInterface(dst.ifc)
			_, err = dst.p4.WriteTo(pkt, nil, dst.maddr4)
		} else if ipver == 6 && dst.p6 != nil {
			_ = dst.p6.SetMulticastInterface(dst.ifc)
			_, err = dst.p6.WriteTo(pkt, nil, dst.maddr6)
		}
		if err != nil {
			mErrors.Inc()
			fw.d.errorf("%s -> %s v%d write: %v", src.ifc.Name, dst.ifc.Name, ipver, err)
		}
		mPacketsFwd.WithLabelValues(src.ifc.Name, dst.ifc.Name, fmt.Sprint(ipver)).Inc()
		stFwd.Add(1)
	}
}

// --------------------- DNS helpers (left as-is, from your mdnsplane) ---------------------

func packetAllowed(pkt []byte, allow map[string]struct{}) bool {
	if len(pkt) < 12 {
		return false
	}
	qd := int(pkt[4])<<8 | int(pkt[5])
	off := 12
	for i := 0; i < qd; i++ {
		name, nOff, ok := parseDNSName(pkt, off)
		if !ok {
			return false
		}
		off = nOff
		if off+4 > len(pkt) {
			return false
		}
		typeCode := int(pkt[off])<<8 | int(pkt[off+1])
		off += 4
		if typeCode == 12 {
			for k := range allow {
				if strings.HasSuffix(strings.ToLower(name), strings.ToLower(k)+".") || strings.EqualFold(name, k) {
					return true
				}
			}
		}
	}
	return false
}

func applyACL(pkt []byte, acl ACL) bool {
	if len(acl.Allow) == 0 && len(acl.Deny) == 0 {
		return true
	}
	name := firstPTRName(pkt)
	if name == "" {
		return true
	}
	lname := strings.ToLower(name)
	for _, d := range acl.Deny {
		ld := strings.ToLower(d)
		if strings.HasSuffix(lname, ld+".") || lname == ld {
			return false
		}
	}
	if len(acl.Allow) == 0 {
		return true
	}
	for _, a := range acl.Allow {
		la := strings.ToLower(a)
		if strings.HasSuffix(lname, la+".") || lname == la {
			return true
		}
	}
	return false
}

func firstPTRName(pkt []byte) string {
	if len(pkt) < 12 {
		return ""
	}
	qd := int(pkt[4])<<8 | int(pkt[5])
	off := 12
	for i := 0; i < qd; i++ {
		name, nOff, ok := parseDNSName(pkt, off)
		if !ok {
			return ""
		}
		off = nOff
		if off+4 > len(pkt) {
			return ""
		}
		typeCode := int(pkt[off])<<8 | int(pkt[off+1])
		off += 4
		if typeCode == 12 {
			return name
		}
	}
	return ""
}

func parseDNSName(pkt []byte, off int) (string, int, bool) {
	var labels []string
	start := off
	for {
		if off >= len(pkt) {
			return "", off, false
		}
		l := int(pkt[off])
		off++
		if l == 0 {
			break
		}
		if l&0xC0 == 0xC0 {
			if off >= len(pkt) {
				return "", off, false
			}
			ptr := ((l & 0x3F) << 8) | int(pkt[off])
			off++
			name, _, ok := parseDNSName(pkt, ptr)
			if !ok {
				return "", off, false
			}
			labels = append(labels, name)
			break
		}
		if off+l > len(pkt) {
			return "", off, false
		}
		labels = append(labels, string(pkt[off:off+l]))
		off += l
		if off-start > 255 {
			return "", off, false
		}
	}
	return strings.Join(labels, "."), off, true
}

// --------------------- Dedup cache ---------------------

type seenCache struct {
	mu     sync.Mutex
	order  []uint64
	set    map[uint64]time.Time
	max    int
	expiry time.Duration
}

func newSeenCache(max int, expiry time.Duration) *seenCache {
	return &seenCache{set: make(map[uint64]time.Time, max), max: max, expiry: expiry}
}

func (c *seenCache) has(k uint64) bool {
	c.mu.Lock()
	defer c.mu.Unlock()
	if t, ok := c.set[k]; ok {
		if time.Since(t) < c.expiry {
			return true
		}
		delete(c.set, k)
	}
	return false
}

func (c *seenCache) add(k uint64) {
	c.mu.Lock()
	defer c.mu.Unlock()
	c.set[k] = time.Now()
	c.order = append(c.order, k)
	for len(c.order) > c.max {
		old := c.order[0]
		c.order = c.order[1:]
		delete(c.set, old)
	}
}

func hashPacket(b []byte, ifIndex int) uint64 {
	h := fnv.New64a()
	_, _ = h.Write(b)
	var ib [4]byte
	ib[0] = byte(ifIndex >> 24)
	ib[1] = byte(ifIndex >> 16)
	ib[2] = byte(ifIndex >> 8)
	ib[3] = byte(ifIndex)
	_, _ = h.Write(ib[:])
	return h.Sum64()
}

// ------------------------- Metrics HTTP -------------------------

// runMetricsHTTP serves /metrics.
func runMetricsHTTP(d *Daemon, addr string) {
	// fmt.Fprintf(os.Stderr, "[DEBUG] runMetricsHTTP: starting HTTP server on %s\n", addr)
	mux := http.NewServeMux()
	mux.Handle("/metrics", promhttp.Handler())
	srv := &http.Server{Addr: addr, Handler: mux}
	d.logf("metrics listening on %s", addr)
	if err := srv.ListenAndServe(); err != nil && !errors.Is(err, http.ErrServerClosed) {
		// fmt.Fprintf(os.Stderr, "[DEBUG] runMetricsHTTP: ListenAndServe error: %v\n", err)
		d.errorf("metrics http error: %v", err)
	} else {
		// fmt.Fprintf(os.Stderr, "[DEBUG] runMetricsHTTP: server exited cleanly\n")
	}
}

// ------------------------- Stats command -------------------------

func printStats(details bool) {
	w := os.Stdout
	fmt.Fprintln(w, "mdnsplane stats:")
	fmt.Fprintf(w, "  uptime_sec: %d\n", int64(time.Since(uptimeStart).Seconds()))
	fmt.Fprintf(w, "  read_v4: %d\n", stReadV4.Load())
	fmt.Fprintf(w, "  read_v6: %d\n", stReadV6.Load())
	fmt.Fprintf(w, "  forwarded: %d\n", stFwd.Load())
	fmt.Fprintf(w, "  dropped_duplicate: %d\n", stDupDrop.Load())
	fmt.Fprintf(w, "  dropped_filtered: %d\n", stFiltDrop.Load())
	if details {
		var m runtime.MemStats
		runtime.ReadMemStats(&m)
		fmt.Fprintln(w, "  runtime:")
		fmt.Fprintf(w, "    goroutines: %d\n", runtime.NumGoroutine())
		fmt.Fprintf(w, "    alloc: %dB\n", m.Alloc)
		fmt.Fprintf(w, "    total_alloc: %dB\n", m.TotalAlloc)
		fmt.Fprintf(w, "    sys: %dB\n", m.Sys)
		fmt.Fprintf(w, "    gc_pause_total_ns: %d\n", m.PauseTotalNs)
	}
}

// ---- TXT & misc helpers ----

func splitTXT(s string) []string {
	scanner := bufio.NewScanner(strings.NewReader(s))
	scanner.Split(scanArgs)
	var out []string
	for scanner.Scan() {
		out = append(out, scanner.Text())
	}
	return out
}

func scanArgs(data []byte, atEOF bool) (advance int, token []byte, err error) {
	i := 0
	for i < len(data) && (data[i] == ' ' || data[i] == '\t') {
		i++
	}
	start := i
	if start >= len(data) && atEOF {
		return 0, nil, nil
	}
	inQuote := false
	for i < len(data) {
		c := data[i]
		if c == '"' {
			inQuote = !inQuote
			i++
			continue
		}
		if !inQuote && (c == ' ' || c == '\t') {
			break
		}
		i++
	}
	return i, bytesTrimQuotes(data[start:i]), nil
}

func bytesTrimQuotes(b []byte) []byte {
	if len(b) >= 2 && b[0] == '"' && b[len(b)-1] == '"' {
		return b[1 : len(b)-1]
	}
	return b
}

func splitCSV(s string) []string {
	parts := strings.Split(s, ",")
	out := make([]string, 0, len(parts))
	for _, p := range parts {
		p = strings.TrimSpace(p)
		if p != "" {
			out = append(out, p)
		}
	}
	return out
}
func valOr(s, def string) string {
	if strings.TrimSpace(s) == "" {
		return def
	}
	return s
}
func intOr(v, def int) int {
	if v == 0 {
		return def
	}
	return v
}

// ------------------------- Console UI (copied/adapted from dhcplane) -------------------------

// ConsoleUI represents the interactive console UI using tview.
type ConsoleUI struct {
	app        *tview.Application
	logView    *tview.TextView
	inputField *tview.InputField
	topSep     *tview.TextView
	bottomSep  *tview.TextView

	mu                  sync.Mutex
	lines               []string // ring buffer content
	maxLines            int      // buffer cap
	filter              string
	filterActive        bool
	filterCaseSensitive bool
	paused              bool
	nocolour            bool
	mouseOn             bool
	lastFocus           string // "log" or "input"

	// NEW: becomes true as soon as Run() enters the tview loop.
	started atomic.Bool
}

// NewConsoleUI builds the interactive console using tview.
func NewConsoleUI(nocolour bool, maxLines int) *ConsoleUI {
	if maxLines <= 0 {
		maxLines = 10000
	}

	app := tview.NewApplication()
	ui := &ConsoleUI{
		app:      app,
		nocolour: nocolour,
		maxLines: maxLines,
		mouseOn:  false, // terminal-native selection by default
	}

	// Main log view
	logView := tview.NewTextView().
		SetDynamicColors(!nocolour).
		SetScrollable(true).
		SetWrap(false)
	// Redraw safely when text changes (callback runs off the UI goroutine).
	logView.SetChangedFunc(func() { ui.app.Draw() })
	ui.logView = logView

	// Separators
	ui.topSep = tview.NewTextView().SetWrap(false)
	ui.bottomSep = tview.NewTextView().SetWrap(false)

	// Input field
	input := tview.NewInputField().
		SetLabel("> ").
		SetFieldWidth(0)
	ui.inputField = input

	// Root layout
	root := tview.NewFlex().
		SetDirection(tview.FlexRow).
		AddItem(ui.topSep, 1, 0, false).
		AddItem(logView, 0, 1, false).
		AddItem(ui.bottomSep, 1, 0, false).
		AddItem(input, 1, 0, true)

	ui.bindKeys()

	// All of these are synchronous and safe pre-Run.
	app.EnableMouse(false)
	app.SetRoot(root, true)
	app.SetFocus(input)

	// Set initial separators synchronously (no QueueUpdateDraw before Run()).
	ui.setLogSeparators(false)

	return ui
}

// Run starts the tview application.
// Marks the UI as started right before entering the event loop.
func (ui *ConsoleUI) Run() error {
	// fmt.Fprintf(os.Stderr, "[DEBUG] ConsoleUI.Run: entering (starting tview event loop)\n")

	// Signal that it's now safe to queue updates via QueueUpdateDraw.
	ui.started.Store(true)

	// Small initial refresh so any pre-start synchronous text is visible.
	go func() {
		time.Sleep(20 * time.Millisecond)
		ui.refresh()
	}()

	err := ui.app.Run()
	// fmt.Fprintf(os.Stderr, "[DEBUG] ConsoleUI.Run: app.Run returned: %v\n", err)
	return err
}

// Do schedules a UI update on tview's UI goroutine.
func (ui *ConsoleUI) Do(fn func()) {
	ui.app.QueueUpdateDraw(fn)
}

func (ui *ConsoleUI) bindKeys() {
	// Handle Enter/Esc inside the input field.
	ui.inputField.SetDoneFunc(func(key tcell.Key) {
		switch key {
		case tcell.KeyEnter:
			ui.mu.Lock()
			txt := ui.inputField.GetText()
			if ui.filterActive {
				ui.filterActive = false // keep text for quick re-enable
			} else {
				ui.filterActive = true
				ui.filter = txt
			}
			ui.mu.Unlock()
			// Full rebuild directly (event handler is already on UI loop).
			ui.refreshDirect()
		case tcell.KeyEsc:
			ui.mu.Lock()
			ui.filterActive = false
			ui.filter = ""
			ui.inputField.SetText("")
			ui.mu.Unlock()
			ui.refreshDirect()
		}
	})

	// Global keymap.
	ui.app.SetInputCapture(func(ev *tcell.EventKey) *tcell.EventKey {
		switch ev.Key() {
		case tcell.KeyTab:
			// Toggle focus: input <-> log
			if ui.app.GetFocus() == ui.inputField {
				ui.app.SetFocus(ui.logView)
				ui.setLogSeparators(true)
			} else {
				ui.app.SetFocus(ui.inputField)
				ui.setLogSeparators(false)
			}
			return nil // consume
		case tcell.KeyBacktab:
			// Reverse toggle: log <-> input
			if ui.app.GetFocus() == ui.logView {
				ui.app.SetFocus(ui.inputField)
				ui.setLogSeparators(false)
			} else {
				ui.app.SetFocus(ui.logView)
				ui.setLogSeparators(true)
			}
			return nil // consume
		case tcell.KeyCtrlC:
			ui.app.EnableMouse(false)
			ui.app.Stop()
			_ = syscall.Kill(syscall.Getpid(), syscall.SIGINT)
			return nil
		case tcell.KeyRune:
			switch ev.Rune() {
			case 'q':
				ui.app.EnableMouse(false)
				ui.app.Stop()
				_ = syscall.Kill(syscall.Getpid(), syscall.SIGINT)
				return nil
			case 'm':
				ui.app.EnableMouse(true)
				ui.mouseOn = true
				return nil
			case ' ':
				ui.paused = !ui.paused
				return nil
			case 'c':
				ui.filterCaseSensitive = !ui.filterCaseSensitive
				ui.refreshDirect()
				return nil
			}
		}
		return ev // let focused primitive handle everything else
	})
}

func (ui *ConsoleUI) setLogSeparators(double bool) {
	line := "────────────────────────────────────────────────────────────────────────────────"
	if double {
		line = "════════════════════════════════════════════════════════════════════════════════"
	}

	// IMPORTANT: This function is called from input handlers.
	// Per tview docs, DO NOT call QueueUpdate/Draw from key event callbacks;
	// update primitives directly and let the main loop draw. Doing otherwise deadlocks.
	// (Refs: tview Concurrency wiki + pkg docs)
	// We therefore do *synchronous* updates here.
	ui.topSep.SetText(line)
	ui.bottomSep.SetText(line)
}

// Append adds a line to the ring buffer and streams it to the TextView immediately.
func (ui *ConsoleUI) Append(s string) {
	if ui.paused || s == "" {
		return
	}
	lines := strings.Split(s, "\n")

	// Ring buffer
	ui.mu.Lock()
	for _, ln := range lines {
		if ln == "" {
			continue
		}
		ui.lines = append(ui.lines, ln)
		if len(ui.lines) > ui.maxLines {
			ui.lines = ui.lines[len(ui.lines)-ui.maxLines:]
		}
	}
	filterOn := ui.filterActive
	caseSens := ui.filterCaseSensitive
	filterVal := ui.filter
	nocol := ui.nocolour
	ui.mu.Unlock()

	// Stream to TextView (UI goroutine).
	ui.app.QueueUpdateDraw(func() {
		for _, ln := range lines {
			if ln == "" {
				continue
			}
			if filterOn && !matchFilter(ln, filterVal, caseSens) {
				continue
			}
			if nocol {
				_, _ = ui.logView.Write([]byte(ln + "\n"))
			} else {
				_, _ = ui.logView.Write([]byte(ui.colourize(ln) + "\n"))
			}
		}
		// Keep view stuck to the bottom when new logs arrive.
		ui.logView.ScrollToEnd()
	})
}

// Full redraw from buffer (on filter changes)
func (ui *ConsoleUI) refresh() {
	ui.app.QueueUpdateDraw(ui.refreshDirect)
}

func (ui *ConsoleUI) refreshDirect() {
	ui.logView.Clear()
	ui.mu.Lock()
	defer ui.mu.Unlock()
	for _, ln := range ui.lines {
		if ui.filterActive && !matchFilter(ln, ui.filter, ui.filterCaseSensitive) {
			continue
		}
		if ui.nocolour {
			_, _ = ui.logView.Write([]byte(ln + "\n"))
		} else {
			_, _ = ui.logView.Write([]byte(ui.colourize(ln) + "\n"))
		}
	}
}

func matchFilter(ln, filter string, caseSens bool) bool {
	if filter == "" {
		return true
	}
	if caseSens {
		return strings.Contains(ln, filter)
	}
	return strings.Contains(strings.ToLower(ln), strings.ToLower(filter))
}

// Colourize common mDNS tokens for readability (tview color tags)
func (ui *ConsoleUI) colourize(ln string) string {
	if ui.nocolour {
		return ln
	}
	repl := []struct{ find, tag string }{
		{" PTR ", "[yellow] PTR [-]"},
		{" SRV ", "[lightcyan] SRV [-]"},
		{" A ", "[lightgreen] A [-]"},
		{" AAAA ", "[lightgreen] AAAA [-]"},
		{" TXT ", "[lightmagenta] TXT [-]"},
		{" QUERY ", "[white::b]QUERY[-:-:-]"},
		{" RESPONSE ", "[white::b]RESPONSE[-:-:-]"},
	}
	out := ln
	for _, r := range repl {
		out = strings.ReplaceAll(out, r.find, r.tag)
	}
	return out
}
