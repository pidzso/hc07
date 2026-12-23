\\ Proposition 7.3 and Remark 7.4, second method: L(E_N, 1) is not 0.
\\ Run from this folder: gp -q rank_analytic.gp < /dev/null
\\ For a curve of conductor C and root number +1, L(E,1) = 2 * sum_{m>=1} a_m/m * q^m, q = exp(-2*Pi/sqrt(C)).
\\ Since |a_m| <= 2m, the tail after M terms is at most 4*q^(M+1)/(1-q); M is chosen so that this is below 10^-12.
\\ A line ends with NONZERO when |sum| - tail bound - rounding bound > 0. The last line is RESULT PASS when
\\ every N of the list has root number +1 and a NONZERO line.
\\ Controls: the curve 11a1 must give NONZERO (L = 0.2538...); the curve 389a1 (rank 2) and E_218 (rank 2)
\\ have L(E,1) = 0, so their sums must stay inside the bound and the lines must end with NOT SHOWN NONZERO.
\p 60
default(parisizemax, 3500000000);
E(N) = ellinit([0, 2*(2*N^2-2*N-1), 0, 4*N+1, 0]);
L3 = [98, 162, 426];
L21 = [1058, 1178, 1922, 1946, 2050, 2218, 2538, 2714, 3130, 3194, 3802, 4410, 5146, 5178, 5706, 6410, 6586, 6778, 7434, 7642, 7866];
lser(e, tag) =
{
  my(C = ellglobalred(e)[1], w = ellrootno(e), q, M, a, S = 0., tail, rnd, good);
  if (w != 1, print(tag, " conductor ", C, " root number -1: L(E,1) = 0, NOT SHOWN NONZERO"); return(0));
  q = exp(-2*Pi/sqrt(C));
  M = ceil(sqrt(C)/(2*Pi)*log(10^12*4/(1-q)));
  a = ellan(e, M);
  for (m = 1, M, S += a[m]/m*q^m);
  S *= 2; tail = 4*q^(M+1)/(1-q); rnd = M*4.*10^-55;
  good = (abs(S) - tail - rnd > 0);
  print(tag, " conductor ", C, " root number +1 terms ", M, " L(E,1) = ", Strprintf("%.10f", S),
        if (good, " NONZERO", " NOT SHOWN NONZERO"));
  good
};
{
  my(ok = 1);
  print("== N = 98, 162, 426 (Proposition 7.3) ==");
  for (i = 1, #L3, if (!lser(E(L3[i]), Str("N=", L3[i])), ok = 0));
  print("== 21 further values (Remark 7.4) ==");
  for (i = 1, #L21, if (!lser(E(L21[i]), Str("N=", L21[i])), ok = 0));
  print("== controls ==");
  lser(ellinit([0, -1, 1, -10, -20]), "control 11a1");
  lser(ellinit([0, 1, 1, -2, 0]), "control 389a1 (rank 2)");
  lser(E(218), "control N=218 (rank 2)");
  print(if (ok, "RESULT PASS: L(E_N,1) is not 0 for 24 of 24 values", "RESULT FAIL"));
}
