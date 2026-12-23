# Second program for Theorem D(b), written separately from fibres.py. Run: python fibres_second.py
# Fibres of E_N: v^2 = u^3 + A u^2 + B u over the N-line, A = 2(2N^2-2N-1), B = 4N+1.
import sympy as sp
N, T, u, U = sp.symbols('N T u U')
A = 2*(2*N**2 - 2*N - 1); B = 4*N + 1
# general Weierstrass with a1=a3=a6=0: b2=4A, b4=2B, b6=0, b8=-B^2
b2, b4, b6, b8 = 4*A, 2*B, 0, -B**2
c4 = sp.expand(b2**2 - 24*b4)
Delta = sp.factor(sp.expand(-b2**2*b8 - 8*b4**3 - 27*b6**2 + 9*b2*b4*b6))
print('Delta =', Delta, ' degree', sp.degree(sp.expand(Delta), N))
print('c4 =', sp.factor(c4), ' degree', sp.degree(c4, N))
for pt in [0, 2, sp.Rational(-1, 4)]:
    print(f'N={pt}: ord Delta = {sp.roots(sp.Poly(Delta, N))[pt]}, c4 = {c4.subs(N, pt)}, curve u^3+Au^2+Bu =', sp.factor((u**3 + A*u**2 + B*u).subs(N, pt)))
# infinity: N = 1/T, u = U/T^2 ; weights: A has degree 2 (<=2), B degree 1 (<=4): rational surface model
At = sp.expand(T**2 * A.subs(N, 1/T)); Bt = sp.expand(T**4 * B.subs(N, 1/T))
print('at infinity: A_T =', At, ' B_T =', Bt)
c4T = sp.expand((4*At)**2 - 24*2*Bt); DT = sp.factor(sp.expand(-(4*At)**2*(-Bt**2) - 8*(2*Bt)**3))
print('Delta_T =', DT, ' ord_T =', min(m[0] for m in sp.Poly(sp.expand(DT), T).monoms()) if True else '', ' c4_T(0) =', c4T.subs(T, 0))
print('fibre at T=0: U^3 + A_T(0) U^2 + B_T(0) U =', sp.factor(U**3 + At.subs(T, 0)*U**2 + Bt.subs(T, 0)*U))
# Kodaira: c4 != 0 at a zero of Delta => multiplicative I_n with n = ord Delta
fib = {'N=-1/4': 2, 'N=0': 3, 'N=2': 1, 'N=inf': 6}
e = sum(fib.values()); print('fibres I_n:', fib, ' Euler number', e)
print('Shioda-Tate rank over Qbar(N):', 10 - 2 - sum(n - 1 for n in fib.values()))
# quadratic base changes N = c k^2 + b: ramified at k=0 (N=b) and k=inf
for b, name in [(2, 'b=2'), (0, 'b=0'), (sp.Rational(-1, 4), 'b=-1/4'), (5, 'generic b')]:
    newf = [12]  # I_6 at infinity becomes I_12
    for pt, n in [(sp.Rational(-1, 4), 2), (0, 3), (2, 1)]:
        newf += [2*n] if pt == b else [n, n]
    eu = sum(newf); rk = 20 - 2 - sum(n - 1 for n in newf)
    print(f'{name}: fibres {sorted(newf)} Euler {eu} rank bound {rk}')
