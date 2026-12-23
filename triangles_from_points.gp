\\ Proposition 7.1, the 23 values N found from the points that ellrank returns:
\\ for each N, a rational point of E_N: v^2 = u^3 + 2(2N^2-2N-1) u^2 + (4N+1) u with u < 0,
\\ and the triangle it gives.
\\ Run from this folder: gp -q triangles_from_points.gp < /dev/null
\\ For each N the random seed is set to 1 (setrand(1)) and ellrank is called with the effort
\\ 0, 2, 4, 8 in turn until the points P it returns (each with every torsion point T added, and
\\ for two points also P1 + P2 + T) include one with u < 0. A point with u < 0 is mapped to a
\\ triangle by inverting Lemma 2.2 with y = 1: mu = v/u, x + z = u(n-1)/(u-n),
\\ x - z = (x + z) mu/(2N); the sides are (y+z)/2, (z+x)/2, (x+y)/2, scaled to coprime integers.
\\ Of the triangles found, the one with the smallest largest side is printed. Each is checked
\\ exactly: x z = -(x+z+1) u/n, positive sides, the strict triangle inequalities, gcd 1,
\\ 2abc = N(b+c-a)(c+a-b)(a+b-c), and Lemma 2.2 applied to the triangle gives back the point.
\\ Printed per N: the effort, the bounds of ellrank, the number of points returned, the
\\ triangle, the checks, the squarefree part D of xy+yz+zx (found among the divisors of n),
\\ D mod 8, v_2(N-2), and whether the triangle equals the line of data/triangles_ellrank.txt.
\\ Control: N = 2274 (rank 1, the point returned has u > 0) must give no point with u < 0.
\\ ellrank is randomized: another seed or another version of PARI/GP may return other points,
\\ and so other triangles for the same N; every triangle printed is checked as above.
default(debugmem, 0);
default(parisizemax, 2000000000);
curve(N) = ellinit([0, 2*(2*N^2-2*N-1), 0, 4*N+1, 0]);
EFFORTS = [0, 2, 4, 8];
V = [1578, 1658, 2186, 2594, 2826, 2978, 3386, 3554, 3746, 3914, 4058, 4378, 4538, 4730, 5002, 5258, 5346, 5386, 5402, 5858, 7202, 7226, 7586];

\\ the torsion points of E, O written as [0]
torsionpoints(E) =
{
  my(T = elltors(E), G = T[3], pts = List([[0]]));
  if (#G == 1, for (k = 1, T[1]-1, listput(pts, ellmul(E, G[1], k))));
  if (#G == 2, for (i = 0, T[2][1]-1, for (j = 0, T[2][2]-1,
    if (i || j, listput(pts, elladd(E, ellmul(E, G[1], i), ellmul(E, G[2], j)))))));
  Vec(pts);
}

\\ a point (u, v) with u < 0 -> [a, b, c] sorted, coprime; 0 if x or z is not positive;
\\ -1 if the identity x z = -(x+z+1) u/n fails
triangle(N, P) =
{
  my(n = 4*N+1, u = P[1], v = P[2], mu, S, x, z, y = 1, a, b, c, g);
  mu = v/u; S = u*(n-1)/(u-n);
  x = (S + mu*S/(2*N))/2; z = (S - mu*S/(2*N))/2;
  if (x*z != -(S+1)*u/n, return(-1));
  if (x <= 0 || z <= 0, return(0));
  a = (y+z)/2; b = (z+x)/2; c = (x+y)/2;
  g = denominator([a, b, c]); a *= g; b *= g; c *= g;
  g = gcd([a, b, c]); a /= g; b /= g; c /= g;
  vecsort([a, b, c]);
}

\\ exact check of a triangle: sides, inequalities, gcd, 2abc = N xyz
trianglecheck(N, t) =
{
  my(a = t[1], b = t[2], c = t[3], x = b+c-a, y = c+a-b, z = a+b-c);
  a > 0 && b > 0 && c > 0 && x > 0 && y > 0 && z > 0 && gcd([a, b, c]) == 1 && 2*a*b*c == N*x*y*z;
}

\\ Lemma 2.2 applied to the triangle (any order of the sides that gives back u): 1 if it gives the point P or -P
backtopoint(N, t, P) =
{
  my(a = t[1], b = t[2], c = t[3], xs = [b+c-a, c+a-b, a+b-c], x, y, z, u, v, ok = 0);
  forperm(3, s,
    x = xs[s[1]]; y = xs[s[2]]; z = xs[s[3]];
    u = -(x*y + y*z + z*x)/y^2; v = 2*N*(x-z)/(x+z)*u;
    if (u == P[1] && (v == P[2] || v == -P[2]), ok = 1));
  ok;
}

\\ squarefree divisor D of n with (xy+yz+zx)/D a square; 0 if there is none
Dpart(N, t) =
{
  my(a = t[1], b = t[2], c = t[3], x = b+c-a, y = c+a-b, z = a+b-c, e2 = x*y + y*z + z*x, n = 4*N+1);
  fordiv(n, d, if (issquarefree(d) && e2 % d == 0 && issquare(e2/d), return(d)));
  0;
}

\\ the lines of the data file as [N, a, b, c]
datalines() =
{
  my(L = readstr("data/triangles_ellrank.txt"), out = List());
  for (i = 1, #L, my(f = apply(eval, strsplit(L[i], " "))); if (#f == 4, listput(out, f)));
  Vec(out);
}

\\ ellrank with growing effort; returns [effort, ellrank result, list of triangles from points with u < 0]
search(N) =
{
  my(E = curve(N), tp = torsionpoints(E), r, eff, tl, cand);
  setrand(1);
  for (i = 1, #EFFORTS,
    eff = EFFORTS[i]; r = ellrank(E, eff); tl = List(); cand = List();
    for (j = 1, #r[4],
      if (!ellisoncurve(E, r[4][j]) || ellorder(E, r[4][j]) != 0, error("returned point not of infinite order, N=", N));
      for (k = 1, #tp, listput(cand, elladd(E, r[4][j], tp[k]))));
    if (#r[4] >= 2, for (k = 1, #tp, listput(cand, elladd(E, elladd(E, r[4][1], r[4][2]), tp[k]))));
    for (j = 1, #cand,
      my(P = cand[j]);
      if (#P == 2 && P[1] < 0, my(t = triangle(N, P)); if (type(t) == "t_VEC", listput(tl, [t, P]))));
    if (#tl, break));
  [eff, r, Vec(tl)];
}

{
  my(data = datalines(), okcount = 0, s, best, t, P, ok, D, eq, line);
  print("== the 23 values ==");
  for (i = 1, #V,
    my(N = V[i]);
    s = search(N);
    if (#s[3] == 0,
      print("N=", N, " effort ", s[1], " bounds [", s[2][1], ", ", s[2][2], "] points returned: ", #s[2][4], " no point with u<0 returned FAIL"),
      best = vecsort(s[3], w -> w[1][3])[1]; t = best[1]; P = best[2];
      D = Dpart(N, t);
      line = 0; for (j = 1, #data, if (data[j][1] == N, line = data[j]));
      eq = (type(line) == "t_VEC" && line[2..4] == t);
      ok = trianglecheck(N, t) && backtopoint(N, t, P) && D > 0 && D % 8 == 3 && valuation(N-2, 2) % 2 == 1;
      if (ok, okcount++);
      print("N=", N, " effort ", s[1], " bounds [", s[2][1], ", ", s[2][2], "] points returned: ", #s[2][4],
            " triangles from points with u<0: ", #s[3], " triangle ", t[1], " ", t[2], " ", t[3],
            " 2abc=N*xyz: ", trianglecheck(N, t), " back to the point: ", backtopoint(N, t, P),
            " D=", D, " D mod 8=", D % 8, " v2(N-2)=", valuation(N-2, 2),
            " equal to the data file: ", eq, if (ok, " ok", " FAIL"))));
  print("== control ==");
  s = search(2274);
  print("control N=2274 effort up to ", s[1], " bounds [", s[2][1], ", ", s[2][2], "] points returned: ", #s[2][4],
        " u of the points: ", vector(#s[2][4], j, s[2][4][j][1]),
        if (#s[3] == 0, " no point with u<0 returned, as it must be", " CONTROL WRONG"));
  print(if (okcount == #V, Str("RESULT PASS: a triangle from a point with u<0 for ", okcount, " of ", #V, " values"),
        Str("RESULT FAIL: ", okcount, " of ", #V, " values")));
}
