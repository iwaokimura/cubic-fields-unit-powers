\\ check-e167-runge-q5q7.gp --- E167: for q = 5 and q = 7 the only integral point of
\\ C_q : F_q(A,B) = 0 (paper 2, (3)) is (A,B) = (3,3), which lies over b = 0.  Hence, by
\\ paper 2, Prop. 2.2, 5 does not divide n(b) and 7 does not divide n(b) for every b != 0, 1
\\ (paper 2, Prop. 7.4 and Theorem B(v)).
\\
\\ The result is H. Umemoto's; this script re-proves it independently.  The proof is
\\ written out in paper 2, Prop. 7.4.
\\ Chain (w = 1/A, y = B/A^2):
\\  (G) G(y,w) = w^(2q) F_q(1/w, y/w^2) lies in Z[y,w], has degree q in y with constant
\\      leading coefficient -3, and G(y,0) = -(3y - 1) f(y) with f of degree q - 1 having
\\      q - 1 real roots, isolated here by exact rational intervals (sign changes).
\\  (R) Rouche: for |w| <= RHO each disc |y - u| <= R, u a root of G(y,0), contains exactly
\\      one root y_u(w) of G(.,w); the q discs are disjoint, so they hold all q roots, and
\\      for real w the root in a disc centred on the real axis is real.  So every integral
\\      point with |A| >= 1/RHO is (1/w, y_u(w)/w^2) for one u.  y_u is analytic on
\\      |w| <= RHO and its Taylor series is the formal root computed exactly below.
\\  (0) u = 1/3 (the rational point at infinity, paper 2 Prop. 7.2): phi_0 = 3B - A^2
\\      = (3 y_0(w) - 1)/w^2 is analytic, |phi_0| <= 3R/RHO^2 on |w| = RHO; Cauchy's
\\      bound for the tail and the exact head give 0 < |phi_0(w)| < 3.1e-6 < 1 for
\\      0 < |w| <= 1/A0.
\\      But 3B - A^2 is an integer.
\\  (H) u = v_j a root of f (the other points at infinity): an auxiliary h in Z[A,B] with
\\      no pole on these branches (kernel of an exact linear system over Q, computed in
\\      Q[t]/(f), so it holds on all q - 1 conjugate branches at once; LLL-reduced).
\\      phi_j = h(1/w, y_j/w^2) is analytic on |w| <= RHO, bounded there by M_j (triangle
\\      inequality), and |phi_j(w) - L_j| <= E_j for |w| <= 1/A0 (exact head + Cauchy).
\\      E_j < dist(L_j, Z) while h(A,B) is an integer: no integral point.
\\  (S) |A| < A0: all integer roots of F_q(A,.) for every such A, exactly.
\\  Answer keys for (S) with |A| < AKEY: q = 2 (only square-exceptions, paper 1's Pell
\\  description), q = 3 (b = 9), q = 4 (b = -75, -3, 5, 96), q = 13 (b = 3).
\\
\\ Exact: integer, rational and Q[t]/(f) arithmetic; floating point only proposes the
\\ isolating intervals, which are then verified by exact sign changes, and chooses the
\\ basis of the kernel in (H) (LLL); no bound depends on it.  The log prints each bound
\\ to 4 significant digits rounded in the safe direction (upper bounds up, lower bounds
\\ down), so every printed inequality is true as printed.
\\ Run:  gp -q -f -D parisize=800000000 -D parisizemax=8000000000 -D threadsizemax=2000000000 \
\\          check-e167-runge-q5q7.gp < /dev/null > check-e167-runge-q5q7.out

FAIL = 0;
check(c, msg) = { if(!c, printf("   [FAIL] %s\n", msg); FAIL++); return(c); };

\\ parameters; a wrapper may set them first (RED tests)
if(type(A0) != "t_INT", A0 = 10^6);              \\ search bound and 1/w0
if(type(AKEY) != "t_INT", AKEY = 10^4);          \\ range of the answer keys
if(type(ASKIP) != "t_INT", ASKIP = 0);           \\ RED test (b): skip |A| < ASKIP in the search
if(type(HBREAK) != "t_INT", HBREAK = 0);         \\ RED test (a): add 1 to a coefficient of h
if(type(RDISC) != "t_FRAC", RDISC = 1/100);      \\ disc radius R
if(type(QLIST) != "t_VEC", QLIST = [5, 7]);
\\ per q: [W, RHO, KT, VAN]: weight of h, radius in w, number of exact terms, extra zeros
if(type(PAR5) != "t_VEC", PAR5 = [28, 1/1000, 60, 0]);
if(type(PAR7) != "t_VEC", PAR7 = [48, 1/10000, 140, 0]);
PARQ(q) = {
  if(q == 5, return(PAR5));
  if(q == 7, return(PAR7));
  error("PARQ");
};
IBITS = 400;                                     \\ width 3*2^-IBITS of the isolating intervals

\\ a bound for the log: x >= 0 exact rational -> "d.ddd e<k>", 4 significant digits, rounded
\\ up (dir = 1, for upper bounds) or down (dir = -1, for lower bounds), integer arithmetic only
fmtb(x, dir) = {
  my(e, m);
  if(x == 0, return("0"));
  if(x < 0, return(Str("-", fmtb(-x, -dir))));
  e = logint(numerator(x), 10) - logint(denominator(x), 10);
  while(10^e > x, e--);
  while(10^(e + 1) <= x, e++);
  m = x * 10^(3 - e);                            \\ 1000 <= m < 10000
  m = if(dir > 0, ceil(m), floor(m));
  if(m == 10000, m = 1000; e++);
  return(Str(m \ 1000, ".", Strprintf("%03d", m % 1000), " e", e));
};
fup(x) = { return(fmtb(x, 1)); };
fdn(x) = { return(fmtb(x, -1)); };

pqA(q, A, B) = {
  my(p = vector(q + 3));
  p[1] = 3; p[2] = B; p[3] = B^2 - 2*A;
  for(k = 3, q, p[k+1] = B*p[k] - A*p[k-1] + p[k-2]);
  return(p[q+1]);
};
Fq(q) = { my(s = pqA(q, 'A, 'B), t = pqA(q, 'B, 'A)); return(t^2 - 3*t + 9 - 3*s); };

\\ ---------- (G) ----------
Gq(q) = {
  my(F = Fq(q), G = 0, c);
  \\ A^a B^b -> w^(2q-a-2b) y^b; requires a + 2b <= 2q
  for(b = 0, poldegree(F, 'B),
    c = polcoef(F, b, 'B);
    for(a = 0, poldegree(c, 'A),
      if(polcoef(c, a, 'A) != 0,
        check(a + 2*b <= 2*q, "weighted degree <= 2q");
        G += polcoef(c, a, 'A) * 'w^(2*q - a - 2*b) * 'y^b)));
  return(G);
};

\\ exact isolating intervals [lo, hi] of the real roots of f in Q[y], sorted
isolate(f) = {
  my(n = poldegree(f, 'y), xs, I = vector(n), s = 2^IBITS, lo, hi);
  localprec(ceil(IBITS * 0.302) + 40);
  xs = polrootsreal(f);
  check(#xs == n, "all roots of f real");
  for(i = 1, n,
    lo = floor(xs[i] * s)/s - 1/s; hi = lo + 3/s;
    check(sign(subst(f, 'y, lo)) * sign(subst(f, 'y, hi)) < 0, "sign change on an interval");
    I[i] = [lo, hi]);
  for(i = 1, n - 1, check(I[i][2] < I[i+1][1], "intervals disjoint"));
  return(I);
};

secG(q) = {
  my(G = Gq(q), G0, fa, f, I, ok);
  check(poldegree(G, 'y) == q && polcoef(G, q, 'y) == -3, "deg_y G = q, leading coefficient -3");
  G0 = subst(G, 'w, 0);
  check(polcoef(G, 1, 'w) == 0 && polcoef(G, 2, 'w) == 0, "G has no w^1, w^2 terms");
  f = G0 / (-(3*'y - 1));
  check(type(f) == "t_POL" && pollead(f, 'y) == 1, "G(y,0) = -(3y-1) f, f monic in Z[y]");
  check(polisirreducible(f), "f irreducible");
  check(polsturm(f) == q - 1, "f has q-1 real roots (Sturm)");
  I = isolate(f);
  printf("   q=%d: f = %s\n", q, f);
  return([G, f, I]);
};

\\ ---------- (R) ----------
\\ U: sorted intervals of all q roots of G(y,0) (1/3 as [1/3,1/3])
rouche(G, U, R, rho) = {
  my(q = #U, G0 = subst(G, 'w, 0), D = G - subst(G, 'w, 0), lead = abs(pollead(G0, 'y)),
     Rj, low, pert, g, c);
  for(i = 1, q - 1, check(U[i+1][1] - U[i][2] > 2*R, "discs disjoint"));
  for(j = 1, q,
    Rj = max(abs(U[j][1]), abs(U[j][2])) + R;
    low = lead * R;
    for(i = 1, q, if(i != j,
      g = if(i < j, U[j][1] - U[i][2], U[i][1] - U[j][2]);
      low *= (g - R)));
    pert = 0;
    for(a = 0, poldegree(D, 'y),
      c = polcoef(D, a, 'y);
      for(b = 1, poldegree(c, 'w), pert += abs(polcoef(c, b, 'w)) * Rj^a * rho^b));
    check(pert < low, Str("Rouche on disc ", j));
    printf("   disc %d: min|G(y,0)| >= %s > %s >= |G(y,w)-G(y,0)|\n", j, fdn(low), fup(pert)));
  return(1);
};

\\ formal root y(w) of G(y,w) with y(0) = v, to precision O(w^N), exactly
branchser(G, v, N) = {
  my(Gy = deriv(G, 'y), y = v + O('w), n = 1);
  check(subst(subst(Gy, 'w, 0), 'y, v) != 0, "simple root");
  while(n < N,
    n = min(2*n, N);
    y = truncate(y) + O('w^n);
    y = y - subst(G, 'y, y) / subst(Gy, 'y, y));
  check(subst(G, 'y, y) == 0 && serprec(y, 'w) >= N, "series is a root to O(w^N)");
  return(y);
};

\\ coefficient of w^k in a series s (0 if k beyond the terms but within precision)
sc(s, k) = { if(k < 0, return(0)); check(k < serprec(s, 'w), "series precision"); return(polcoef(s, k, 'w)); };

\\ enclosure [|value| upper bound, value midpoint, error] of P(t) at the root in [lo, hi]
encl(P, I) = {
  my(t = variable(P), m = (I[1] + I[2])/2, d = (I[2] - I[1])/2, Rv = max(abs(I[1]), abs(I[2])),
     val, err = 0);
  if(type(P) != "t_POL", return([abs(P), P, 0]));
  val = subst(P, t, m);
  for(i = 1, poldegree(P, t), err += abs(i * polcoef(P, i, t)) * Rv^(i - 1));
  err *= d;
  return([abs(val) + err, val, err]);
};

\\ ---------- (0) ----------
sec0(G, R, rho, KT) = {
  my(w0 = 1/A0, y0, e, S, M);
  check(w0 < rho, "1/A0 < RHO");
  y0 = branchser(G, 1/3, KT + 3);
  e = vector(KT, k, 3 * sc(y0, k + 2));             \\ phi_0 = sum_{k>=1} e[k] w^k
  check(sc(y0, 0) == 1/3 && sc(y0, 1) == 0 && sc(y0, 2) == 0 && e[1] != 0, "phi_0 = e1 w + O(w^2), e1 != 0");
  M = 3 * R / rho^2;
  S = sum(k = 2, KT - 1, abs(e[k]) * w0^(k - 1)) + M * w0^(KT - 1) / rho^KT / (1 - w0/rho);
  printf("   rational branch: 3B - A^2 = %s/A + %s/A^3 + ...; |phi_0/w - e1| <= %s < |e1|, |phi_0| <= %s < 3.1 e-6 < 1\n",
    e[1], e[3], fup(S), fup((abs(e[1]) + S) * w0));
  check(S < abs(e[1]), "phi_0 != 0 for 0 < |w| <= 1/A0");
  check((abs(e[1]) + S) * w0 < 1, "|phi_0| < 1 for |w| <= 1/A0");
  check((abs(e[1]) + S) * w0 < 31/10^7, "|phi_0| < 3.1e-6 for |w| <= 1/A0 (the bound in the paper)");
  return(1);
};

\\ ---------- (H) ----------
monos(q, W) = {
  my(L = List());
  for(b = 0, q - 1, for(a = 0, W - 2*b, if(a + b > 0, listput(L, [a, b]))));
  return(Vec(L));
};

\\ Laurent coefficient of w^k in h(1/w, y/w^2), h given by vector c over monos mo, Yp[b+1] = y^b
lcoef(c, mo, Yp, k) = {
  my(s = 0);
  for(i = 1, #mo, if(c[i], s += c[i] * sc(Yp[mo[i][2] + 1], mo[i][1] + 2*mo[i][2] + k)));
  return(s);
};

\\ a better basis of the kernel for branch j: LLL for the quadratic form
\\ sum_k |sigma_j(e_k)|^2 w0^(2k) (k = 1..KF) + (tail proxy)^2.  Floating point only chooses
\\ the basis; every bound is then computed exactly.  Lk0[n][k+1] = e_k of Kb[,n], k >= 0.
runge_reduce(Kb, Lk0, mo, Ij, R, rho, KT, t) = {
  my(nk = #Kb, KF = 12, w0 = 1/A0, rt, Phi, U, Rj);
  localprec(400);
  rt = ((Ij[1] + Ij[2])/2) * 1.;
  Rj = abs(rt) + R;
  Phi = matrix(KF + #mo, nk);
  for(n = 1, nk,
    for(k = 1, KF, Phi[k, n] = subst(Lk0[n][k + 1], t, rt) * w0^k * 1.);
    for(i = 1, #mo,
      Phi[KF + i, n] = Kb[i, n] * (rho * 1.)^(-(mo[i][1] + 2*mo[i][2])) * Rj^mo[i][2] * (w0/rho * 1.)^KT));
  U = qflll(Phi);
  check(#U == nk && abs(matdet(U)) == 1, "LLL transform unimodular");
  return(U);
};

secH(G, f, I, R, rho, W, KT, VAN) = {
  my(q = poldegree(f, 'y) + 1, t = varlower("t"), T, v, y1, Yp, mo, M, rows, Kb, nk, w0 = 1/A0,
     best, c, Lk0, Lk, U, Kj, Lc, d, Mj, Ej, hd, Rj, chosen = vector(q - 1), H = vector(q - 1), den, ok);
  check(w0 < rho, "1/A0 < RHO (irrational branches)");
  T = subst(f, 'y, t); v = Mod(t, T);
  y1 = branchser(G, v, W + KT + 1);
  Yp = vector(q, b, y1^(b - 1));
  mo = monos(q, W);
  \\ equations: the Laurent coefficients of w^-W, ..., w^-1 vanish (no pole), and so do
  \\ those of w^1, ..., w^VAN (optional)
  rows = List();
  for(m = -VAN, W, if(m != 0,
    for(i = 0, q - 2,
      listput(rows, vector(#mo, n, polcoef(lift(sc(Yp[mo[n][2] + 1], mo[n][1] + 2*mo[n][2] - m)), i, t))))));
  M = matconcat(Vec(rows)~);
  den = denominator(M); M = M * den;
  Kb = matkerint(M);
  nk = #Kb;
  printf("   q=%d W=%d VAN=%d: %d monomials, %d equations, kernel rank %d (Riemann-Roch: W-g+1 = %d)\n",
    q, W, VAN, #mo, matsize(M)[1], nk, W - (q-1)*(q-2)/2 + 1);
  check(nk > 0, "nontrivial auxiliary function");
  \\ Laurent coefficients of w^0..w^(KT-1) of each kernel vector (linear in the vector)
  Lk0 = vector(nk, n, vector(KT, k, lift(lcoef(Kb[, n], mo, Yp, k - 1))));
  for(j = 1, q - 1,
    Rj = max(abs(I[j][1]), abs(I[j][2])) + R;
    U = runge_reduce(Kb, Lk0, mo, I[j], R, rho, KT, t);
    Kj = Kb * U;
    best = [-oo, 0, 0, 0, 0, 0];
    for(n = 1, nk,
      c = Kj[, n];
      Lk = vector(KT, k, sum(m = 1, nk, U[m, n] * Lk0[m][k]));
      Lc = encl(Lk[1], I[j]);
      d = abs(Lc[2] - round(Lc[2])) - Lc[3];
      Mj = sum(i = 1, #mo, abs(c[i]) * rho^(-(mo[i][1] + 2*mo[i][2])) * Rj^mo[i][2]);
      hd = sum(k = 1, KT - 1, encl(Lk[k + 1], I[j])[1] * w0^k);
      Ej = hd + Mj * (w0/rho)^KT / (1 - w0/rho);
      if(d - Ej > best[1], best = [d - Ej, n, d, Ej, Lc[2], hd]));
    chosen[j] = best; H[j] = Kj[, best[2]];
    printf("   branch %d (v = %.6f): L = %.6e, dist(L,Z) >= %s > %s >= |h - L| (head %s), max|coef h| <= %s\n",
      j, (I[j][1] + I[j][2])/2., best[5], fdn(best[3]), fup(best[4]), fup(best[6]), fup(vecmax(apply(abs, H[j]))));
    check(best[1] > 0, Str("branch ", j, ": no integral point with |A| >= A0")));
  \\ re-verify each chosen h exactly: integral, no negative powers (RED test (a) breaks it here)
  for(j = 1, q - 1,
    c = H[j];
    if(HBREAK, c[1] += 1);
    ok = (denominator(c) == 1);
    for(m = 1, W, if(lcoef(c, mo, Yp, -m) != 0, ok = 0));
    check(ok, Str("h of branch ", j, " is in Z[A,B] and has no pole on the irrational branches")));
  return(H);
};

\\ ---------- (S) ----------
intpoints(q, Amax, Askip) = {
  my(F = Fq(q), L = List(), rt);
  for(A = -(Amax - 1), Amax - 1,
    if(abs(A) < Askip, next);
    rt = nfroots(, subst(F, 'A, A));
    for(i = 1, #rt, if(denominator(rt[i]) == 1, listput(L, [A, rt[i]]))));
  return(Vec(L));
};
bofpt(q, P) = { return(pqA(q, P[2], P[1]) / 3 - 1); };  \\ (eq:fibre): p_q(B,A) = 3(b+1)

\\ b with eta_b a square (paper 1, thm:iff), |b| < Bmax
pellb(Bmax) = {
  my(L = List(), D = 1, E = 0, Dn, Aa, bb);
  while(D <= Bmax,
    foreach([1 + D, 1 - D], Aa,
      foreach([1, -1], s,
        bb = 1 - Aa^2 + 2*s*E*(Aa + 1);
        if(abs(bb) < Bmax, listput(L, bb))));
    Dn = 2*D + 3*E; E = D + 2*E; D = Dn);
  return(Set(L));
};

secKeys() = {
  my(P, bs, sq);
  P = intpoints(2, AKEY, 0); bs = Set(apply(z -> bofpt(2, z), P));
  sq = pellb(10^12);
  check(#setminus(bs, setunion(sq, [0, 1])) == 0, "q=2: every b is a square-exception");
  printf("   q=2, |A| < %d: b in %s\n", AKEY, bs);
  P = intpoints(3, AKEY, 0); bs = Set(apply(z -> bofpt(3, z), P));
  check(setminus(bs, [0, 1]) == [9], "q=3: b = 9");
  printf("   q=3: points %s, b in %s\n", P, bs);
  P = intpoints(4, AKEY, 0); bs = Set(apply(z -> bofpt(4, z), P));
  check(setminus(bs, [0, 1]) == [-75, -3, 5, 96], "q=4: b in {-75,-3,5,96}");
  printf("   q=4: points %s, b in %s\n", P, bs);
  P = intpoints(13, AKEY, 0); bs = Set(apply(z -> bofpt(13, z), P));
  check(setminus(bs, [0, 1]) == [3], "q=13: b = 3");
  printf("   q=13: points %s, b in %s\n", P, bs);
  return(1);
};

run() = {
  my(t0 = getabstime(), g, G, f, I, U, par, P, f0 = 0);
  printf("E167: integral points of C_5 and C_7 (A0 = %d, R = %s)\n", A0, RDISC);
  printf("-- answer keys for the search, |A| < %d\n", AKEY);
  secKeys();
  foreach(QLIST, q,
    par = PARQ(q);
    printf("-- q = %d: W = %d, RHO = %s, KT = %d\n", q, par[1], par[2], par[3]);
    g = secG(q); G = g[1]; f = g[2]; I = g[3];
    U = vecsort(concat(I, [[1/3, 1/3]]), 1);
    rouche(G, U, RDISC, par[2]);
    sec0(G, RDISC, par[2], par[3]);
    secH(G, f, I, RDISC, par[2], par[1], par[3], par[4]);
    P = intpoints(q, A0, ASKIP);
    printf("   integral points with |A| < %d: %s\n", A0, P);
    check(P == [[3, 3]], Str("q=", q, ": only (3,3)"));
    check(bofpt(q, [3, 3]) == 0, "(3,3) lies over b = 0"));
  printf("time %d s\n", (getabstime() - t0) \ 1000);
  if(FAIL, printf("RED: %d failed checks\n", FAIL); quit(1));
  if(QLIST != [5, 7] || A0 != 10^6 || AKEY != 10^4 || ASKIP != 0 || RDISC != 1/100,
    printf("PARTIAL: parameters changed by a wrapper; no conclusion\n"); return(0));
  printf("GREEN: for q = 5, 7 the only integral point of C_q is (3,3) (b = 0); 5, 7 do not divide n(b) for b != 0, 1\n");
  return(1);
};
run();
