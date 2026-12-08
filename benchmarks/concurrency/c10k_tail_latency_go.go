// Benchmark C10K-2 (Go): Identical C10K In-Flight Request Window over a 500k Live-Heap Session Store
package main

import (
	"fmt"
	"slices"
	"strconv"
	"sync"
	"sync/atomic"
	"time"
)

type SessionNode struct {
	id      int64
	account int64
	balance int64
	epoch   int64
	tag     string
	region  string
}

type RespEnvelope struct {
	reqID   int64
	sessID  int64
	digest  int64
	payload string
}

func mix64(x int64) int64 {
	// Match Taut's unsigned/logical 64-bit right shifts (`lshr`) bit-for-bit
	z := uint64(x) + uint64(0x9e3779b97f4a7c15)
	z = (z ^ (z >> 30)) * uint64(0xbf58476d1ce4e5b9)
	z = (z ^ (z >> 27)) * uint64(0x94d049bb133111eb)
	return int64(z ^ (z >> 31))
}

func main() {
	const liveN = 500000
	const workers = 8
	const streamsPerWorker = 1250
	const waves = 120

	regions := [4]string{"us-east", "eu-west", "ap-sgp", "ap-tok"}
	sessions := make([]*SessionNode, liveN)
	for i := 0; i < liveN; i++ {
		h := mix64(int64(i + 1))
		tag := "sess-" + strconv.Itoa(i&1023) + "-" + strconv.FormatUint((uint64(h)>>8)&255, 10)
		sessions[i] = &SessionNode{
			id:      int64(i),
			account: int64((uint64(h) & 65535) + 1000),
			balance: int64(((uint64(h) >> 16) & 1048575) + 500),
			epoch:   int64(i & 63),
			tag:     tag,
			region:  regions[i&3],
		}
	}

	var totalChk atomic.Int64
	latBatches := make([][]int64, workers)
	tStart := time.Now()

	var wg sync.WaitGroup
	wg.Add(workers)
	for wi := 0; wi < workers; wi++ {
		wid := wi
		go func() {
			defer wg.Done()
			totalLocal := streamsPerWorker * waves
			localLats := make([]int64, totalLocal)
			emptyEnv := &RespEnvelope{}
			inflight := make([]*RespEnvelope, streamsPerWorker)
			for k := 0; k < streamsPerWorker; k++ {
				inflight[k] = emptyEnv
			}
			var chk int64
			pos := 0
			for w := 0; w < waves; w++ {
				for s := 0; s < streamsPerWorker; s++ {
					t0 := time.Now()
					streamID := wid*streamsPerWorker + s
					sid := (streamID*37 + w*997) % liveN
					sess := sessions[sid]
					reqID := int64(streamID*1000 + w)
					payload := `{"r":` + strconv.FormatInt(reqID, 10) +
						`,"u":` + strconv.FormatInt(sess.account, 10) +
						`,"reg":"` + sess.region +
						`","t":"` + sess.tag + `"}`
					dig := mix64(reqID ^ sess.balance ^ int64(len(payload)*31) ^ int64(int64(payload[len(payload)-2])*17))
					prev := inflight[s]
					chk += dig ^ prev.digest
					inflight[s] = &RespEnvelope{
						reqID:   reqID,
						sessID:  sess.id,
						digest:  dig,
						payload: payload,
					}
					localLats[pos] = time.Since(t0).Nanoseconds()
					pos++
				}
			}
			for k := 0; k < streamsPerWorker; k++ {
				chk += inflight[k].digest ^ int64(len(inflight[k].payload))
			}
			totalChk.Add(chk)
			latBatches[wid] = localLats
		}()
	}
	wg.Wait()
	elapsedUs := time.Since(tStart).Microseconds()

	allLats := make([]int64, 0, workers*streamsPerWorker*waves)
	for _, b := range latBatches {
		allLats = append(allLats, b...)
	}
	slices.Sort(allLats)
	n := len(allLats)
	p50 := allLats[(n-1)*50/100]
	p99 := allLats[(n-1)*99/100]
	p999 := allLats[(n-1)*999/1000]
	p9999 := allLats[(n-1)*9999/10000]
	pmax := allLats[n-1]

	fmt.Printf("RESULT {\"checksum\":%d,\"live_objs\":%d,\"ops\":%d,\"elapsed_us\":%d,\"p50_ns\":%d,\"p99_ns\":%d,\"p999_ns\":%d,\"p9999_ns\":%d,\"max_ns\":%d}\n",
		totalChk.Load(), liveN, n, elapsedUs, p50, p99, p999, p9999, pmax)
}
