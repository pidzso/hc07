// Enumeration of positive triples x <= y <= z <= L with gcd 1.
// Usage: triple_enumeration L
// Prints, for every integer n = (x+y+z)(1/x+1/y+1/z) found, n mod 4 and the first triple;
// and for R/r = 2 + 1/M (P - 8xyz divides 4xyz) the first triple per M <= 300.
package main

import (
	"fmt"
	"os"
	"sort"
	"strconv"
)

func gcd(a, b int64) int64 {
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

func main() {
	L, _ := strconv.ParseInt(os.Args[1], 10, 64)
	type tr struct{ x, y, z int64 }
	first := map[int64]tr{}
	fam := map[int64]tr{}
	for z := int64(1); z <= L; z++ {
		for y := int64(1); y <= z; y++ {
			gyz := gcd(y, z)
			for x := int64(1); x <= y; x++ {
				if gcd(x, gyz) != 1 {
					continue
				}
				P := (x + y) * (y + z) * (z + x)
				Q := x * y * z
				if P%Q == 0 {
					n := P/Q + 1
					if _, ok := first[n]; !ok {
						first[n] = tr{x, y, z}
					}
				}
				D := P - 8*Q
				if D > 0 && (4*Q)%D == 0 {
					M := 4 * Q / D
					if M <= 300 {
						if _, ok := fam[M]; !ok {
							fam[M] = tr{x, y, z}
						}
					}
				}
			}
		}
	}
	ns := []int64{}
	for n := range first {
		ns = append(ns, n)
	}
	sort.Slice(ns, func(i, j int) bool { return ns[i] < ns[j] })
	for _, n := range ns {
		t := first[n]
		fmt.Printf("n %d mod4 %d triple %d %d %d\n", n, n%4, t.x, t.y, t.z)
	}
	ms := []int64{}
	for M := range fam {
		ms = append(ms, M)
	}
	sort.Slice(ms, func(i, j int) bool { return ms[i] < ms[j] })
	for _, M := range ms {
		t := fam[M]
		fmt.Printf("M %d triple %d %d %d\n", M, t.x, t.y, t.z)
	}
}
