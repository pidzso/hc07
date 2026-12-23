"""Proposition 7.2: the two points used for rank E_218 >= 2 and their classes, in exact arithmetic.
Run: python rank218.py [control]   (control: (s,t) = (252,2) in place of (252,1); the first two tests must be False)"""
import sys
from fractions import Fraction as F
N=218; A=2*(2*N*N-2*N-1); B=4*N+1; Bp=A*A-4*B
s,t=252,(2 if sys.argv[1:]==['control'] else 1); d=3; W2=d*s**4-2*A*s*s*t*t+(Bp//d)*t**4
from math import isqrt
W=isqrt(W2); print('(s,t)=(%d,%d) on the quartic of class 3:'%(s,t), W*W==W2, 'W =', W)
U=F(d*s*s,t*t); V=F(W*d*s,t**3); print("P' on E'", V*V==U**3-2*A*U*U+Bp*U)
a,b,c=763,12493,13225; x,y,z=b+c-a,c+a-b,a+b-c
u=F(-(x*y+y*z+z*x),y*y); m=F(2*N*(x-z),x+z); v=m*u
print('Q on E', v*v==u**3+A*u*u+B*u, 'u<0',u<0, u)
def sqf(n):
    sg=-1 if n<0 else 1; n=abs(n); r=1; p=2
    while p*p<=n:
        while n%(p*p)==0: n//=p*p
        if n%p==0: r*=p; n//=p
        p+=1
    return sg*r*n
print('classes: alpha(Q)',sqf(u.numerator*u.denominator),'alpha(T)',sqf(B),"alpha'(T')",sqf(Bp),"alpha'(P')",sqf(U.numerator*U.denominator))
print('K=4N^3(N-2) check', all((2*M*M-2*M-1)**2-(4*M+1)==4*M**3*(M-2) for M in range(-50,50)))
