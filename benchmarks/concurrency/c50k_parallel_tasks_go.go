// Benchmark C50K-3 (Go): 50,000 Concurrent Goroutines Parallel Fan-out & Join
package main

import (
	"fmt"
	"runtime"
	"sync"
	"time"
)

func workKernel(seed int64) int64 {
	z := uint64(seed)
	for i := 0; i < 400; i++ {
		z += uint64(0x9e3779b97f4a7c15)
		z = (z ^ (z >> 30)) * uint64(0xbf58476d1ce4e5b9)
		z = (z ^ (z >> 27)) * uint64(0x94d049bb133111eb)
		z = z ^ (z >> 31)
	}
	return int64(z)
}

func main() {
	const nTasks = 50000
	t0 := time.Now()
	results := make([]int64, nTasks)
	var wg sync.WaitGroup
	wg.Add(nTasks)
	for i := 0; i < nTasks; i++ {
		idx := i
		id := int64(i + 1)
		go func() {
			defer wg.Done()
			results[idx] = workKernel(id)
		}()
	}
	wg.Wait()
	var checksum int64
	for i := 0; i < nTasks; i++ {
		checksum += results[i]
	}
	elapsedUs := time.Since(t0).Microseconds()
	fmt.Printf("RESULT {\"checksum\":%d,\"tasks\":%d,\"elapsed_us\":%d,\"workers\":%d}\n",
		checksum, nTasks, elapsedUs, runtime.GOMAXPROCS(0))
}
