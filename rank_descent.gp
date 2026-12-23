\\ Proposition 7.3 and Remark 7.4: the rank of E_N: v^2 = u^3 + 2(2N^2-2N-1) u^2 + (4N+1) u
\\ by ellrank (2-descent with the Cassels pairing), and the torsion subgroup.
\\ Run from this folder: gp -q rank_descent.gp < /dev/null
\\ Output per N: the bounds [r1, r2] with r1 <= rank <= r2, the value s of ellrank, the order of the
\\ torsion subgroup, whether the points O, (0,0), (1,+-2N), (n,+-2Nn) are all of it, and how many of
\\ them have u < 0. The last line is RESULT PASS when every N of the list has r2 = 0, torsion of
\\ order 6 equal to the listed points, and no torsion point with u < 0.
\\ Controls: N = 26, 74 (rank 1, a point with u < 0) and N = 218 (rank 2) must not give r2 = 0,
\\ and the curve 571a1 (rank 0, Tate-Shafarevich group of order 4) must give [0, 0] with s > 0.
E(N) = ellinit([0, 2*(2*N^2-2*N-1), 0, 4*N+1, 0]);
L3 = [98, 162, 426];
L21 = [1058, 1178, 1922, 1946, 2050, 2218, 2538, 2714, 3130, 3194, 3802, 4410, 5146, 5178, 5706, 6410, 6586, 6778, 7434, 7642, 7866];
check(N) =
{
  my(e = E(N), n = 4*N+1, r = ellrank(e), tor = elltors(e), P, on = 1, neg = 0, g, M, same = 1);
  P = [[0,0], [1,2*N], [1,-2*N], [n,2*N*n], [n,-2*N*n]];
  for (i = 1, #P, if (!ellisoncurve(e, P[i]), on = 0); if (P[i][1] < 0, neg++));
  if (tor[1] != 6, same = 0,
    g = tor[3][1]; M = vector(5, k, ellmul(e, g, k));
    for (i = 1, #P, if (!vecsearch(vecsort(M), P[i]), same = 0)));
  print("N=", N, " bounds [", r[1], ", ", r[2], "] s=", r[3], " torsion order ", tor[1],
        " listed points on the curve: ", on, " equal to the torsion: ", same, " torsion points with u<0: ", neg);
  (r[2] == 0 && tor[1] == 6 && on && same && neg == 0)
};
{
  my(ok = 1, c, r, neg);
  print("== N = 98, 162, 426 (Proposition 7.3) ==");
  for (i = 1, #L3, if (!check(L3[i]), ok = 0));
  print("== 21 further values (Remark 7.4) ==");
  for (i = 1, #L21, if (!check(L21[i]), ok = 0));
  print("== controls ==");
  foreach ([26, 74, 218], N,
    r = ellrank(E(N)); neg = sum(i = 1, #r[4], r[4][i][1] < 0);
    print("control N=", N, " bounds [", r[1], ", ", r[2], "] points found: ", #r[4], " with u<0: ", neg,
          if (r[2] == 0, " CONTROL WRONG", " rank not 0, as it must be")));
  c = ellinit([0, -1, 1, -929, -10595]); r = ellrank(c);
  print("control 571a1 bounds [", r[1], ", ", r[2], "] s=", r[3],
        if (r[2] == 0 && r[3] > 0, " rank 0 with a nontrivial Tate-Shafarevich group, as it must be", " CONTROL WRONG"));
  print(if (ok, "RESULT PASS: rank 0 and no torsion point with u<0 for 24 of 24 values", "RESULT FAIL"));
}
