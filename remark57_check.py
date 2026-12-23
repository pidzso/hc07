# Remark 5.7: for N = 2 mod 8, 10 <= N <= 40000, v2(N-2) even, delta = 3 mod 8 and (L-3), the Jacobi symbol
# (-delta / part of N-2 prime to 6) must be -1.  Run: python remark57_check.py
# Control: python remark57_check.py odd   takes v2(N-2) odd instead; exceptions must then appear.
import sys
from sympy import jacobi_symbol as J
from sympy import factorint
def v(x,p):
    k=0
    while x%p==0:x//=p;k+=1
    return k
want_even=len(sys.argv)==1
c=b0=0
for N in range(10,40001,8):
    if (v(N-2,2)%2==0)!=want_even: continue
    n=4*N+1;ds=[1]
    for p in factorint(n): ds+=[x*p for x in ds]
    m=N-2
    for p in(2,3): m//=p**v(m,p)
    for d in ds:
        if d%8!=3: continue
        e=n//d
        if n%3==0:
            E=v(n,3);b=v(N-2,3);M=(N-2)//3**b;d0=d//3**v(d,3);e0=e//3**v(e,3)
            ok=(d%3==2 or(E>=2 and e0%3==2)) if d%3 else (e%3==2 if E==1 else (d0%3==2 or e0%3==2) if E>=3 else b>=3 and d0%3==1 and M%3==2)
            if not ok: continue
        c+=1; b0+=J(-d,m)!=-1
print('cases',c,'exceptions',b0)
