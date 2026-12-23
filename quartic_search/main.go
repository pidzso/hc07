// Direct search for primitive integer solutions of W^2 = c4 s^4 + c2 s^2 t^2 + c0 t^4, 1 <= s,t <= L.
// Filter by quadratic-residue tables modulo several moduli, then an exact big-integer check.
// Usage: quartic_search c4 c2 c0 L   (prints every solution (s,t,W) found and a summary line)
package main

import (
	"fmt"
	"math/big"
	"os"
	"strconv"
)

func gcd(a, b int64) int64 {
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

func mod(a, m int64) int64 {
	r := a % m
	if r < 0 {
		r += m
	}
	return r
}

func main() {
	c4, _ := strconv.ParseInt(os.Args[1], 10, 64)
	c2, _ := strconv.ParseInt(os.Args[2], 10, 64)
	c0, _ := strconv.ParseInt(os.Args[3], 10, 64)
	L, _ := strconv.ParseInt(os.Args[4], 10, 64)
	mods := []int64{64, 63, 65, 11, 17, 19, 23, 29, 31, 37, 41, 43, 47}
	sq := make([][]bool, len(mods))
	for i, m := range mods {
		sq[i] = make([]bool, m)
		for x := int64(0); x < m; x++ {
			sq[i][x*x%m] = true
		}
	}
	ok := make([][]bool, len(mods))
	for i, m := range mods {
		ok[i] = make([]bool, m)
	}
	B4, B2, B0 := big.NewInt(c4), big.NewInt(c2), big.NewInt(c0)
	found := 0
	checked := int64(0)
	for t := int64(1); t <= L; t++ {
		for i, m := range mods {
			tm := t % m
			t2 := tm * tm % m
			t4 := t2 * t2 % m
			a := mod(c2, m) * t2 % m
			b := mod(c0, m) * t4 % m
			cc := mod(c4, m)
			for s := int64(0); s < m; s++ {
				s2 := s * s % m
				v := (cc*s2%m*s2 + a*s2 + b) % m
				ok[i][s] = sq[i][v]
			}
		}
		for s := int64(1); s <= L; s++ {
			pass := true
			for i, m := range mods {
				if !ok[i][s%m] {
					pass = false
					break
				}
			}
			if !pass {
				continue
			}
			if gcd(s, t) != 1 {
				continue
			}
			checked++
			S := big.NewInt(s)
			T := big.NewInt(t)
			s2 := new(big.Int).Mul(S, S)
			t2 := new(big.Int).Mul(T, T)
			g := new(big.Int).Mul(B4, new(big.Int).Mul(s2, s2))
			g.Add(g, new(big.Int).Mul(B2, new(big.Int).Mul(s2, t2)))
			g.Add(g, new(big.Int).Mul(B0, new(big.Int).Mul(t2, t2)))
			if g.Sign() < 0 {
				continue
			}
			r := new(big.Int).Sqrt(g)
			if new(big.Int).Mul(r, r).Cmp(g) == 0 {
				fmt.Printf("SOL s=%d t=%d W=%s\n", s, t, r.String())
				found++
			}
		}
	}
	fmt.Printf("DONE c4=%d c2=%d c0=%d L=%d exact-checked=%d found=%d\n", c4, c2, c0, L, checked, found)
}
