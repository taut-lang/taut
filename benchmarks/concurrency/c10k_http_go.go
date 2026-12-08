// Benchmark C10K-1 (Go): Idiomatic Go net/http Keep-Alive Server (identical endpoints & payloads)
package main

import (
	"context"
	"fmt"
	"net"
	"net/http"
	"os"
	"sync/atomic"
	"time"
)

func main() {
	portStr := os.Getenv("BENCH_PORT")
	if portStr == "" {
		portStr = "0"
	}
	ln, err := net.Listen("tcp4", "127.0.0.1:"+portStr)
	if err != nil {
		fmt.Fprintln(os.Stderr, "FAILED_BIND:", err)
		os.Exit(1)
	}
	tcpAddr := ln.Addr().(*net.TCPAddr)

	var served atomic.Int64
	doneCh := make(chan struct{})
	var shuttingDown atomic.Bool

	mux := http.NewServeMux()
	pingBody := []byte(`{"ok":true}`)
	orderBody := []byte(`{"ok":true,"book":"BTC-USD"}`)
	byeBody := []byte(`{"bye":true}`)

	mux.HandleFunc("/ping", func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Content-Type", "application/json")
		w.WriteHeader(http.StatusOK)
		_, _ = w.Write(pingBody)
		served.Add(1)
	})
	mux.HandleFunc("/order", func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Content-Type", "application/json")
		w.WriteHeader(http.StatusOK)
		_, _ = w.Write(orderBody)
		served.Add(1)
	})
	mux.HandleFunc("/shutdown", func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Content-Type", "application/json")
		w.WriteHeader(http.StatusOK)
		_, _ = w.Write(byeBody)
		served.Add(1)
		if shuttingDown.CompareAndSwap(false, true) {
			close(doneCh)
		}
	})

	srv := &http.Server{
		Handler:      mux,
		ReadTimeout:  30 * time.Second,
		WriteTimeout: 30 * time.Second,
		IdleTimeout:  120 * time.Second,
	}

	go func() {
		_ = srv.Serve(ln)
	}()

	fmt.Printf("READY %d\n", tcpAddr.Port)
	_ = os.Stdout.Sync()

	<-doneCh
	ctx, cancel := context.WithTimeout(context.Background(), 2*time.Second)
	defer cancel()
	_ = srv.Shutdown(ctx)
	fmt.Printf("SERVED %d\n", served.Load())
}
