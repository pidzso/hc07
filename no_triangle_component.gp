\\ No triangle for N = 2274, 3458, 3626, 3714, 4042, 6794, 7242: every rational point of
\\ E_N: v^2 = u^3 + A u^2 + n u, A = 2(2N^2-2N-1), n = 4N+1, lies on the component of O (u >= 0),
\\ while a triangle gives a point with u < 0 (Lemma 2.2).
\\ Run from this folder: gp -q no_triangle_component.gp < /dev/null
\\ Printed per N: A > 0, n > 0 and A^2 - 4n = 16N^3(N-2) > 0, so that the points with u < 0 form
\\ the real component that does not contain O; the bounds [r1, r2] of ellrank (seed setrand(1),
\\ effort 0, 2, 4, 8 in turn until it returns r2 points); the points returned and the sign of
\\ their u; the order of the torsion subgroup and the signs of u of its points (O counted as
\\ u >= 0); for every class that the argument needs (P + T for rank 1, a P1 + b P2 + T with
\\ (a, b) = (1, 0), (0, 1), (1, 1) for rank 2, T running over the torsion points) the answer of
\\ ellisdivisible(E, ., 2), 1 if the point is twice a rational point; and bnfcertify of the
\\ 2-torsion field Q(sqrt(N(N-2))) with its class number.
\\ A value passes when r1 = r2 = number of points returned, every point returned has u > 0, the
\\ torsion has order 6 with no point with u < 0, no class is divisible by 2, and bnfcertify gives 1.
\\ Then the returned points and the torsion generate E_N(Q) up to odd index, so every rational
\\ point lies on the component of O. The upper bound r2 is that of ellrank.
\\ Controls: N = 26, where the point returned has u < 0, must be reported on the other component
\\ and fail; on E_26, the point 2P + T (T of order 3) must be divisible by 2 (answer 1).
default(debugmem, 0);
default(parisizemax, 2000000000);
curve(N) = ellinit([0, 2*(2*N^2-2*N-1), 0, 4*N+1, 0]);
EFFORTS = [0, 2, 4, 8];
V = [2274, 3458, 3626, 3714, 4042, 6794, 7242];

torsionpoints(E) =
{
  my(T = elltors(E), G = T[3], pts = List([[0]]));
  if (#G == 1, for (k = 1, T[1]-1, listput(pts, ellmul(E, G[1], k))));
  if (#G == 2, for (i = 0, T[2][1]-1, for (j = 0, T[2][2]-1,
    if (i || j, listput(pts, elladd(E, ellmul(E, G[1], i), ellmul(E, G[2], j)))))));
  Vec(pts);
}

\\ sign of u: "+" for u >= 0 or O, "-" for u < 0
usign(P) = if (#P == 2 && P[1] < 0, "-", "+");

check(N) =
{
  my(E = curve(N), A = 2*(2*N^2-2*N-1), n = 4*N+1, tp = torsionpoints(E), r, eff, pts, classes = List(), divs,
     d, K, cert, ok, real, pos, torsok);
  real = (A > 0 && n > 0 && A^2 - 4*n == 16*N^3*(N-2) && A^2 - 4*n > 0);
  setrand(1);
  for (i = 1, #EFFORTS, eff = EFFORTS[i]; r = ellrank(E, eff); if (#r[4] >= r[2], break));
  pts = r[4];
  for (j = 1, #pts, if (!ellisoncurve(E, pts[j]) || ellorder(E, pts[j]) != 0, error("returned point not of infinite order, N=", N)));
  pos = (sum(j = 1, #pts, usign(pts[j]) == "-") == 0);
  torsok = (#tp == 6 && sum(k = 1, #tp, usign(tp[k]) == "-") == 0);
  if (#pts == 1, listput(classes, [[1], pts[1]]));
  if (#pts == 2,
    listput(classes, [[1, 0], pts[1]]); listput(classes, [[0, 1], pts[2]]);
    listput(classes, [[1, 1], elladd(E, pts[1], pts[2])]));
  divs = vector(#classes, j, vector(#tp, k, ellisdivisible(E, elladd(E, classes[j][2], tp[k]), 2)));
  d = core(N*(N-2)); K = bnfinit(x^2 - d, 1); cert = bnfcertify(K);
  ok = real && r[1] == r[2] && r[2] == #pts && #pts >= 1 && pos && torsok
       && vecsum(apply(vecsum, divs)) == 0 && cert == 1;
  print("N=", N, " A>0, n>0, A^2-4n=16N^3(N-2)>0: ", real);
  print("  effort ", eff, " bounds [", r[1], ", ", r[2], "] points returned: ", #pts);
  for (j = 1, #pts, print("  point ", j, ": u=", pts[j][1], " sign of u: ", usign(pts[j])));
  print("  torsion order ", #tp, " signs of u of the torsion points: ", concat(vector(#tp, k, usign(tp[k]))));
  for (j = 1, #classes,
    print("  class ", if (#pts == 1, "P", Str(classes[j][1][1], "*P1+", classes[j][1][2], "*P2")),
          " + T, T over the ", #tp, " torsion points: ellisdivisible by 2 = ", divs[j],
          " sign of u of the class: ", concat(vector(#tp, k, usign(elladd(E, classes[j][2], tp[k]))))));
  print("  2-torsion field Q(sqrt ", d, ") class number ", K.no, " bnfcertify ", cert);
  print("  ", if (ok, "ok: every rational point on the component of O", "FAIL"));
  ok;
}

{
  my(okcount = 0, E, P, tp, Q);
  print("== the 7 values ==");
  for (i = 1, #V, if (check(V[i]), okcount++));
  print("== controls ==");
  print("control N=26 (a triangle exists):");
  if (check(26), print("control N=26 CONTROL WRONG"), print("control N=26 fails, as it must: a point on the other component"));
  E = curve(26); setrand(1); P = ellrank(E)[4][1]; tp = torsionpoints(E);
  Q = 0; for (k = 1, #tp, if (ellorder(E, tp[k]) == 3, Q = elladd(E, ellmul(E, P, 2), tp[k]); break));
  print("control N=26 point 2P+T with T of order 3: u=", Q[1], " ellisdivisible by 2 = ", ellisdivisible(E, Q, 2),
        if (ellisdivisible(E, Q, 2) == 1, ", as it must be", " CONTROL WRONG"));
  print("control N=26 point P: ellisdivisible by 2 = ", ellisdivisible(E, P, 2));
  print(if (okcount == #V,
    Str("RESULT PASS: rank bounds equal, generators on the identity component and not divisible by 2 modulo torsion, for ", okcount, " of ", #V, " values"),
    Str("RESULT FAIL: ", okcount, " of ", #V, " values")));
}
