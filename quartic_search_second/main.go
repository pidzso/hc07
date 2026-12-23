// Second program for the point search of Proposition 7.3, written separately from quartic_search.
// Searches primitive (s,t), 1 <= s,t <= L, with a s^4 + b s^2 t^2 + c t^4 a perfect square (>= 0).
// Exact: residue filters mod M1 = 64*63*65*11 and M2 = 17*19*23*29 (necessary conditions), then big.Int check.
// Usage: quartic_search_second L
package main

import (
	"fmt"
	"math/big"
	"os"
	"strconv"
)

type quart struct {
	name    string
	a, b, c *big.Int
}

func gcd(x, y int64) int64 {
	for y != 0 {
		x, y = y, x%y
	}
	return x
}

func mod(x *big.Int, m int64) uint64 {
	r := new(big.Int).Mod(x, big.NewInt(m))
	return r.Uint64()
}

func sqTable(m int64) []bool {
	t := make([]bool, m)
	for i := int64(0); i < m; i++ {
		t[(i*i)%m] = true
	}
	return t
}

func mk(name string, N int64, side int, d int64) quart {
	A := big.NewInt(2 * (2*N*N - 2*N - 1))
	B := big.NewInt(4*N + 1)
	if side == 0 { // E: d s^4 + A s^2t^2 + (B/d) t^4
		c := new(big.Int).Quo(B, big.NewInt(d))
		return quart{name, big.NewInt(d), A, c}
	}
	// E': d s^4 - 2A s^2t^2 + ((A^2-4B)/d) t^4
	b2 := new(big.Int).Sub(new(big.Int).Mul(A, A), new(big.Int).Mul(big.NewInt(4), B))
	c := new(big.Int).Quo(b2, big.NewInt(d))
	return quart{name, big.NewInt(d), new(big.Int).Mul(big.NewInt(-2), A), c}
}

func main() {
	L, _ := strconv.ParseInt(os.Args[1], 10, 64)
	qs := []quart{
		mk("CONTROL N=26 E d=-3", 26, 0, -3),
		mk("CONTROL N=218 E' d'=3", 218, 1, 3),
		mk("CONTROL N=218 E d=-3", 218, 0, -3),
		mk("N=98 E d=-3", 98, 0, -3),
		mk("N=98 E' d'=7", 98, 1, 7),
		mk("N=162 E d=-11", 162, 0, -11),
		mk("N=162 E' d'=3", 162, 1, 3),
		mk("N=426 E d=-11", 426, 0, -11),
		mk("N=426 E' d'=71", 426, 1, 71),
	}
	const M1 = int64(64 * 63 * 65 * 11)
	const M2 = int64(17 * 19 * 23 * 29)
	T1, T2 := sqTable(M1), sqTable(M2)
	s2a := make([]uint64, L+1)
	s4a := make([]uint64, L+1)
	s2b := make([]uint64, L+1)
	s4b := make([]uint64, L+1)
	for s := int64(0); s <= L; s++ {
		x := uint64(s % M1)
		s2a[s] = x * x % uint64(M1)
		s4a[s] = s2a[s] * s2a[s] % uint64(M1)
		y := uint64(s % M2)
		s2b[s] = y * y % uint64(M2)
		s4b[s] = s2b[s] * s2b[s] % uint64(M2)
	}
	for _, q := range qs {
		a1, b1, c1 := mod(q.a, M1), mod(q.b, M1), mod(q.c, M1)
		a2, b2, c2 := mod(q.a, M2), mod(q.b, M2), mod(q.c, M2)
		found := 0
		cand := 0
		var first []string
		for t := int64(1); t <= L; t++ {
			ct1 := c1 * s4a[t] % uint64(M1)
			bt1 := b1 * s2a[t] % uint64(M1)
			ct2 := c2 * s4b[t] % uint64(M2)
			bt2 := b2 * s2b[t] % uint64(M2)
			for s := int64(1); s <= L; s++ {
				v1 := (a1*s4a[s] + bt1*s2a[s]%uint64(M1) + ct1) % uint64(M1)
				if !T1[v1] {
					continue
				}
				v2 := (a2*s4b[s] + bt2*s2b[s]%uint64(M2) + ct2) % uint64(M2)
				if !T2[v2] {
					continue
				}
				cand++
				if gcd(s, t) != 1 {
					continue
				}
				S, Tt := big.NewInt(s), big.NewInt(t)
				S2 := new(big.Int).Mul(S, S)
				T2b := new(big.Int).Mul(Tt, Tt)
				val := new(big.Int).Mul(q.a, new(big.Int).Mul(S2, S2))
				val.Add(val, new(big.Int).Mul(q.b, new(big.Int).Mul(S2, T2b)))
				val.Add(val, new(big.Int).Mul(q.c, new(big.Int).Mul(T2b, T2b)))
				if val.Sign() < 0 {
					continue
				}
				w := new(big.Int).Sqrt(val)
				if new(big.Int).Mul(w, w).Cmp(val) == 0 {
					found++
					if len(first) < 4 {
						first = append(first, fmt.Sprintf("(%d,%d,W=%s)", s, t, w.String()))
					}
				}
			}
		}
		fmt.Printf("L=%d %s: primitive solutions=%d filter-candidates=%d first=%v\n", L, q.name, found, cand, first)
	}
}
