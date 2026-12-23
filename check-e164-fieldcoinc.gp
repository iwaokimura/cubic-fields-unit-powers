\\ check-e164-fieldcoinc.gp --- E164: the only coincidence K_b = K_b' (b != b', b, b' != 0, 1)
\\ in the family x^3 - 3bx - b^3 is K_{-1} = K_5.  Paper 2, Section 10: Lemma 10.19 (Lemma G),
\\ Proposition 10.20 (the 25 fields), Theorem 10.21 (Theorem E(iii)).
\\
\\ The argument is H. Umemoto's; this script re-implements its computation independently.
\\ Chain:
\\  (G) Lemma G.  If 1 <= j1 < j2, eta_0^j1 and eta_0^j2 are of family type and
\\      U1 = eta_0^j1 >= 10^6, then j2 > 0.17377 U1^(1/2).  Its numerical constants are
\\      checked in section G below in exact rational arithmetic.
\\  (R) Reduction.  Take b1 with eta_{b1} least in a coincidence class.  n(b1) = 1 is
\\      Theorem 10.5 (only {-1, 5}).  If n(b1) >= 2, Lemma G and Prop. 10.17 (j2 < M0)
\\      give eta_{b1} < (M0/0.17377)^2, and Lemma 8.1 gives |b1| < BMAX = 2.1 * 10^7.
\\  (P) The b with n(b) even and |b| < BMAX: paper 1, Theorem thm:iff (Pell D^2 - 3E^2 = 1),
\\      enumerated exactly (section P), with a brute-force control for |b| <= NBRUTE.
\\  (Q) The b with n(b) odd and >= 3, |b| < BMAX: some odd prime q divides n(b), and by
\\      Prop. 2.2 the unit u = eta_0^(n(b)/q) gives an integral point (A,B) of C_q over b.
\\      u^q = eta_b < 3 BMAX^2 + 3 BMAX + 5 <= 4 BMAX^2 ((12)), u >= rho > RHO (Lemma 8.2), so
\\      RHO^q < 4 BMAX^2 (q <= 113), and |A| <= 2 floor((4 BMAX^2)^(1/2q)) + 3 (Lemma 8.1,
\\      the box (13)).  For every such q and A, the integral roots B of F_q(A, .) exactly:
\\      only (q, b) = (3, 9), (13, 3) (section Q).  As 9 is in the Pell list, b = 3 is the only
\\      b with n(b) odd and >= 3.  The same scan for q = 2 returns the Pell list.  So paper 2,
\\      Theorem C is not used.
\\  (U) For each such b: the fundamental unit eta_0 of K_b, exactly, by taking p-th roots
\\      while they exist (a p-th root of u > 1 needs RHO^p < u, Smyth = Lemma 8.2, decided by
\\      exact rational comparison with an upper bound of u; and it exists iff P_u(x^p) has a
\\      cubic factor).  So n(b) is computed, not assumed.
\\  (S) For 1 <= j <= J: is eta_0^j of family type (exact charpoly)?  For J < j < M0:
\\      ||j xi|| <= (13/pi) eta_0^(-j/2) (Lemma 10.10, valid once eta_0^j > 10^15) is
\\      excluded by the best-approximation certificate of check-two-logs.gp (Prop. 10.14).
\\      The uniform cap M0 = 6082138 (Prop. 10.17) is used for every field.
\\  (D) The 25 fields are pairwise distinct (polredabs), so no coincidence hides among them.
\\ Result: in each field the only j with eta_0^j of family type is j = n(b), except
\\ K_5 = K_{-1} with j in {1, 4}.  By Prop. 10.3, no coincidence other than {-1, 5}.
\\
\\ Exact: integer and rational arithmetic; floating point only proposes a root or an
\\ angle, which is then verified by a sign change or an interval inequality.
\\ Run:  gp -q -f -D parisizemax=8000000000 -D threadsizemax=2000000000 check-e164-fieldcoinc.gp < /dev/null

if(default(parisize) < 800000000, default(parisize, 800000000));

FAIL = 0;
check(c, msg) = { if(!c, printf("   [FAIL] %s\n", msg); FAIL++); return(c); };

\\ parameters; a wrapper may override them (then the gate says PARTIAL)
if(type(M0) != "t_INT", M0 = 6082138);          \\ Prop. 10.17
if(type(BMAX) != "t_INT", BMAX = 21000000);     \\ bound for |b1| from (R)
if(type(BLIST) != "t_INT", BLIST = BMAX);       \\ fields examined: |b| < BLIST (a quick test lowers it)
if(type(NBRUTE) != "t_INT", NBRUTE = 3000);     \\ brute-force control of the Pell list
if(type(GCONST) != "t_FRAC", GCONST = 17377/100000);  \\ Lemma G's constant (RED test raises it)
if(type(JSTART) != "t_INT", JSTART = 1);        \\ first exponent scanned (RED test sets 2)
if(type(QSTART) != "t_INT", QSTART = 3);        \\ first odd prime of section Q (RED test sets 17)
if(type(PCAP) != "t_INT", PCAP = 0);            \\ RED test: cap the primes tried in (U) (0 = no cap)
P = 320; SC = 2^P;
RHO = 13247/10000;                              \\ rho > RHO (checked in section G)

hb(b) = { return(x^3 - 3*(b^2+b+1)*x^2 + 3*(b+1)*x - 1); };
okb(b) = { return(b != 0 && b != 1); };

\\ [is family type, c] for a monic cubic X^3 - B X^2 + A X - 1 (paper 2, Lemma 10.1)
htype(cp) = {
  my(B = -polcoef(cp, 2, x), A = polcoef(cp, 1, x), N = -polcoef(cp, 0, x));
  if(N != 1 || 3*B != A^2 - 3*A + 9, return([0, 0]));
  return([1, A/3 - 1]);
};

\\ ---------- exact enclosures (as in check-two-logs.gp) ----------
atanbr(n, N) = {
  my(s = 0, lo = 0);
  for(k = 0, 2*N, s += (-1)^k / ((2*k+1) * n^(2*k+1)); if(k == 2*N-1, lo = s));
  return([lo, s]);
};
pibr() = {
  my(A = atanbr(5, 80), B = atanbr(239, 30));
  return([16*A[1] - 4*B[2], 16*A[2] - 4*B[1]]);
};
\\ cos x for rational x in [0, 4]: [lo, hi]
cosbr(x) = {
  my(Xl = floor(x*SC), Xh = ceil(x*SC), x2l, x2h, ml = SC, mh = SC, sl = SC, sh = SC, k = 0, d);
  if(x < 0 || x > 4, error("cosbr: x out of [0,4]"));
  x2l = (Xl*Xl) \ SC; x2h = -((-Xh*Xh) \ SC);
  while(1,
    k++; d = (2*k - 1)*(2*k);
    ml = (ml*x2l) \ (SC*d); mh = -((-mh*x2h) \ (SC*d));
    if(k % 2 == 1, sl -= mh; sh -= ml, sl += ml; sh += mh);
    if(mh == 0 || (k >= 4 && mh < 2), break);
    if(k > 400, error("cosbr: no convergence")));
  if(mh > 0 && k < 4, error("cosbr: too few terms"));
  return([(sl - mh - 1)/SC, (sh + mh + 1)/SC]);
};
fnorm(t) = { return(abs(t - round(t))); };

\\ ---------- (G) the constants of Lemma G ----------
\\ X = U^(-1/2) <= 10^-3.  cos is decreasing on [0, pi/2]; sin(pi/3 + d) = cos(pi/6 - d).
secG(PI) = {
  my(d = 1/500, clo, chi, rlo = 2590/1000, rhi = 26061/10000, elo = 2987/1000, ehi = 30131/10000,
     e2 = 2623/1000, umax, ep = 4/1000);
  print("### (G) Lemma G: constants ###");
  \\ (i) |R| <= 6X + 10X^2 <= 6.01X, r = |R|/2 <= 3.005e-3; pi r < 1/10; eps <= r/0.815 < 0.004
  check(10*(1/1000)^2 <= (1/100)*(1/1000), "(i) 10X^2 <= 0.01X for X <= 10^-3");
  check(9 + 2/10^3 + 3/10^6 + 1/10^12 <= 10, "(i) 9X^2+2X^3+3X^4+X^6 <= 10X^2 for X <= 10^-3");
  check(PI[2]*3005/10^6 < 1/10, "(i) pi r < 1/10, so Lemma 10.8's second bound applies");
  check(3005/10^6/(815/1000) < ep, "(i) eps <= r/0.815 < 0.004");
  \\ (iii) |cos j psi| in [cos(pi/6 + d), cos(pi/6 - d)], d = eps/2 < 0.002
  clo = cosbr(PI[2]/6 + d)[1];             \\ <= cos(pi/6 + d)
  chi = cosbr(PI[1]/6 - d)[2];             \\ >= cos(pi/6 - d)
  check(3*clo - 5/1000 >= rlo, "(iii) r >= (3 cos(pi/6+0.002) - 0.005) X >= 2.590 X");
  check(3*chi + 5/1000 <= rhi, "(iii) r <= (3 cos(pi/6-0.002) + 0.005) X <= 2.6061 X");
  \\ 2.606 would be slightly too small here (the bound is 2.60607..), so the constant is
  \\ 2.6061.  Step (iv) is unaffected.
  check(3*cosbr(PI[2]/6 - d)[1] + 5/1000 > 2606/1000, "(iii) 2.6061 is needed: the bound exceeds 2.606");
  \\ (ii)+(iv): sin(pi/3 - d) = cos(pi/6 + d) >= clo, sin(pi/3 + d) = cos(pi/6 - d) <= chi
  check(rlo/chi >= elo, "(iv) eps >= r / sin(pi/3+0.002) >= 2.987 X");
  check(rhi/(clo*(1 - ep^2/24)) <= ehi, "(iv) eps <= r / (sin(pi/3-0.002)(1-eps^2/24)) <= 3.0131 X");
  \\ (v) eps_2 <= 3.0131 (rho U1)^(-1/2) <= 2.623 U1^(-1/2) < 2.987 U1^(-1/2) <= eps_1
  check(subst(x^3 - x - 1, x, RHO) < 0, "(v) rho > 1.3247 (x^3-x-1 < 0 at 1.3247)");
  check(ehi^2 <= e2^2*RHO, "(v) 3.0131 / sqrt(1.3247) <= 2.623");
  check(e2 < elo, "(v) 2.623 < 2.987, so eps_2 < eps_1");
  \\ (vi) j2 > pi/(6 eps_1) >= pi/(6*3.0131) U1^(1/2) >= GCONST U1^(1/2)
  check(PI[1]/(6*ehi) >= GCONST, Str("(vi) pi/(6*3.0131) >= ", GCONST));
  \\ (R) U1 < (M0/GCONST)^2, eta_b > 3b^2 - 3|b| + 1 (Lemma 8.1) => |b1| < BMAX
  umax = (M0/GCONST)^2;
  check(3*BMAX^2 - 3*BMAX + 1 >= umax, Str("(R) 3B^2-3B+1 >= (M0/", GCONST, ")^2 at B = BMAX = ", BMAX));
  check(3*578^2 - 3*578 + 1 >= 10^6, "(R) U1 < 10^6 forces |b1| < 578 <= BMAX");
  \\ Lemma 10.10 for lam = eta_0: the steps need lam^j > 10^15 (as in Prop. 10.17)
  check((35*PI[2])^2 < 10^15, "(S) 3.5 pi lam^(-j/2) < 1/10 when lam^j > 10^15");
  printf("   (M0/c)^2 = %.4e, BMAX = %d\n", umax*1., BMAX);
  return(0);
};

\\ ---------- (P) the b with n(b) even: paper 1, Theorem thm:iff ----------
\\ returns the sorted list of [b, A, B]: alpha^2 = eta_b, charpoly(alpha) = X^3 - B X^2 + A X - 1
pellb(Bmax) = {
  my(L = List(), D = 1, E = 0, A, B, b, n = 0, small);
  while(1,
    small = 0;
    foreach([1 + D, 1 - D], A,
      foreach([1, -1], s,
        foreach([E, -E], e,
          B = 2*A^2 - 3 - 3*s*e*(A + 1);
          b = 1 - A^2 + 2*s*e*(A + 1);
          if(abs(b) < Bmax, small = 1);
          if(abs(b) < Bmax && okb(b), listput(L, [b, A, B])))));
    if(!small && n > 2, break);
    [D, E] = [2*D + 3*E, D + 2*E]; n++);
  L = vecsort(Vec(L), 1, 8);
  return(L);
};
\\ brute force: is +-eta_b a square in K_b?  (h_b(x^2) or h_b(-x^2) has a cubic factor)
sqbrute(b) = {
  my(F);
  foreach([subst(hb(b), x, x^2), subst(hb(b), x, -x^2)], f,
    F = factor(f)[, 1];
    for(i = 1, #F, if(poldegree(F[i]) == 3, return(1))));
  return(0);
};
secP() = {
  my(L = pellb(BMAX), bs, br = List(), ok = 1);
  print("### (P) b with n(b) even, |b| < BMAX (Pell, paper 1 thm:iff) ###");
  for(i = 1, #L,
    my(b = L[i][1], A = L[i][2], B = L[i][3]);
    ok = ok && (B^2 - 2*A == 3*(b^2 + b + 1)) && (A^2 - 2*B == 3*(b + 1)));
  check(ok, "(P) every listed (A,B) satisfies (I), (II): charpoly(alpha^2) = h_b");
  bs = apply(v -> v[1], L);
  printf("   %d values: %s\n", #bs, bs);
  foreach([-75, -3, 5, 9, 96], t, check(setsearch(Set(bs), t), Str("(P) positive control b = ", t, " listed")));
  for(b = -NBRUTE, NBRUTE, if(okb(b) && sqbrute(b), listput(br, b)));
  br = Vec(br);
  check(br == select(t -> abs(t) <= NBRUTE, bs), Str("(P) brute force agrees for |b| <= ", NBRUTE, ": ", br));
  return(L);
};

\\ ---------- (Q) the b with an odd prime q | n(b): the box (13) of paper 2, Section 8 ----------
\\ p_q(A,B) = sum e_i^q for the roots of X^3 - B X^2 + A X - 1 (Newton, paper 2 (2))
pqAB(q, A, B) = {
  my(p = vector(q + 3));
  p[1] = 3; p[2] = B; p[3] = B^2 - 2*A;
  for(k = 3, q, p[k+1] = B*p[k] - A*p[k-1] + p[k-2]);
  return(p[q+1]);
};
\\ all [b, A, B] with (A,B) integral on C_q over b, |b| < BMAX, b != 0, 1, A in the box (13)
qscanq(q) = {
  my(Ab = 2*sqrtnint(4*BMAX^2, 2*q) + 3, P1, P2, F, v, b, L = List(), nz = 1);
  for(A = -Ab, Ab,
    P2 = pqAB(q, 'y, A);  P1 = pqAB(q, A, 'y);   \\ p_q(B,A) and p_q(A,B) as polynomials in B = y
    F = P2^2 - 3*P2 + 9 - 3*P1;
    if(F == 0, nz = 0; next);
    foreach(nfroots(, F), B,
      if(denominator(B) == 1,
        v = subst(P2, 'y, B);
        if(v % 3 == 0,
          b = v/3 - 1;
          if(abs(b) < BMAX && okb(b) && subst(P1, 'y, B) == 3*(b^2 + b + 1), listput(L, [b, A, B]))))));
  check(nz, Str("(Q) F_", q, "(A, .) is not identically 0 in the box"));
  return([vecsort(Vec(L), 1), Ab]);
};
secQ(Lpell) = {
  my(qmax = 2, r, odd = List(), t0 = getabstime(), b2, s);
  print("### (Q) b with an odd prime q | n(b), |b| < BMAX (box (13), no Theorem C) ###");
  while(RHO^(qmax + 1) < 4*BMAX^2, qmax++);       \\ q with RHO^q < 4 BMAX^2
  check(RHO^qmax < 4*BMAX^2 && RHO^(qmax + 1) >= 4*BMAX^2, "(Q) q range");
  printf("   q <= %d (RHO^q < 4 BMAX^2), largest prime %d\n", qmax, precprime(qmax));
  r = qscanq(2);
  b2 = apply(v -> v[1], r[1]);
  printf("   q = 2: |A| <= %d, %d values of b\n", r[2], #b2);
  check(Set(b2) == Set(apply(v -> v[1], Lpell)), "(Q) q = 2 returns exactly the Pell list of (P)");
  forprime(q = QSTART, qmax,
    r = qscanq(q);
    if(#r[1] || q <= 13, printf("   q = %d: |A| <= %d, found %s\n", q, r[2], r[1]));
    for(i = 1, #r[1], listput(odd, [q, r[1][i][1], r[1][i][2], r[1][i][3]])));
  odd = Vec(odd);
  printf("   odd primes: (q, b, A, B) = %s  (%.1f s)\n", odd, (getabstime() - t0)/1000.);
  check(odd == [[3, 9, -3, 6], [13, 3, -1, 0]], "(Q) odd primes give exactly (3,9) and (13,3)");
  s = Set(apply(v -> v[1], Lpell));
  return(select(t -> !setsearch(s, t), Set(apply(v -> v[2], odd))));
};

\\ ---------- (U) the fundamental unit ----------
\\ real root bracket of a monic cubic with one real root, [lo, hi] of width 8/SC
rootbr(g) = {
  my(r = polrootsreal(g), L, lo, hi);
  if(#r != 1, return(0));
  L = floor(r[1]*SC); lo = (L - 4)/SC; hi = (L + 4)/SC;
  if(sign(subst(g, x, lo))*sign(subst(g, x, hi)) >= 0, return(0));
  return([lo, hi]);
};
\\ the unit u > 1 with charpoly g; returns [g0, e]: charpoly of the fundamental unit, u = eta_0^e
fundamental(g) = {
  my(e = 1, found = 1, L, P, F, r, h, cand);
  while(found,
    found = 0;
    \\ u = v^p with v > 1 a unit of K_b forces RHO^p <= v^p = u < hi (Lemma 8.2), so the
    \\ primes p <= P suffice; P is found by exact rational comparisons, no logarithm
    L = rootbr(g);
    if(!check(L != 0, "fundamental: bracket of the real root"), return([g, 0]));
    P = 1; while(RHO^(P + 1) <= L[2], P++);
    if(PCAP, P = min(P, PCAP));                   \\ RED test: too few primes
    forprime(p = 2, P,
      F = factor(subst(g, x, x^p))[, 1];
      cand = select(f -> poldegree(f) == 3, F);
      for(i = 1, #cand,
        h = cand[i];
        if(polsturm(h, [0, +oo]) == 0, h = -subst(h, x, -x));     \\ the factor with the positive real root
        if(pollead(h) != 1, next);
        if(charpoly(Mod(x, h)^p, x) == g && polsturm(h, [1, +oo]) == 1,
          g = h; e *= p; found = 1; break));
      if(found, break)));
  return([g, e]);
};

\\ ---------- (S) family-type powers ----------
\\ theta = 3 theta'/pi for the unit with charpoly g (trace T): [th_lo, th_hi, lam_lo] or [0, reason]
thetabr(g, PI) = {
  my(T = -polcoef(g, 2, x), L = rootbr(g), w, E, cl, ch, tt, tlo, thi, C1, C2, cf);
  if(L == 0, return([0, "lam bracket"]));
  cf = (y -> y*(T - y)^2/2 - 1);
  w = L[2] - L[1];
  E = w^2*(3*L[2] + 2*abs(T))/8;                 \\ (w^2/8) max |f''|, f'' = 3y - 2T
  cl = min(cf(L[1]), cf(L[2])) - E; ch = max(cf(L[1]), cf(L[2])) + E;
  tt = acos(((cl + ch)/2)*1.);
  tlo = floor((tt - 2.^(-250))*SC)/SC; thi = ceil((tt + 2.^(-250))*SC)/SC;
  if(!(tlo > 0 && thi < PI[1]), return([0, "theta' range"]));
  C1 = cosbr(thi); C2 = cosbr(tlo);
  if(!(C1[2] <= cl && ch <= C2[1]), return([0, "theta' bracket"]));
  return([3*tlo/PI[2], 3*thi/PI[1], L[1]]);
};
\\ every m <= M has ||m theta|| > (13/pi) lam^(-e): [ok, gap, rhs]
cfcertM(th1, th2, lamlo, PI, M, e) = {
  my(cf = contfrac(th1), qp = 0, qc = 1, qn = 0, gap, rhs);
  for(k = 2, #cf, qn = cf[k]*qc + qp; if(qn > M, break); qp = qc; qc = qn);
  if(qn <= M, return([0, "cf too short", 0]));
  gap = fnorm(qc*th1) - M*(th2 - th1);
  rhs = (13/PI[1]) / lamlo^e;
  return([gap > rhs, gap, rhs]);
};
\\ for the unit with charpoly g: [hits, J, cert]; hits = [[j, c], ...] for JSTART <= j <= J
fampowers(g, PI) = {
  my(t = thetabr(g, PI), lam, J, r, u, hits = List(), ht, nd = 0);
  if(t[1] == 0, return([0, 0, t, 0]));
  lam = t[3];
  J = 31; while(lam^J <= 10^15, J++);
  r = cfcertM(t[1], t[2], lam, PI, M0, J\2);
  while(r[1] != 1 && J < 4000, J = 2*J; nd++; r = cfcertM(t[1], t[2], lam, PI, M0, J\2));
  if(r[1] != 1, return([0, J, r, nd]));
  u = Mod(1, g);
  for(j = 1, J, u *= Mod(x, g); if(j >= JSTART, ht = htype(charpoly(u, x)); if(ht[1], listput(hits, [j, ht[2]]))));
  return([Vec(hits), J, r, nd]);
};

secS(L, Lodd, PI) = {
  my(fields = List(), F, g0, e, res, want, t0 = getabstime(), keys = List(), dbl = List(), Js = List(), sq);
  print("### (U)+(S) each field: fundamental unit, family-type powers j < M0 ###");
  for(i = 1, #L, if(abs(L[i][1]) < BLIST, listput(fields, [L[i][1], x^3 - L[i][3]*x^2 + L[i][2]*x - 1])));
  foreach(Lodd, b, if(abs(b) < BLIST, listput(fields, [b, hb(b)])));   \\ n(b) odd >= 3: section Q
  sq = Set(apply(v -> v[1], L));
  fields = vecsort(Vec(fields), 1);
  for(i = 1, #fields,
    my(b = fields[i][1]);
    F = fundamental(fields[i][2]); g0 = F[1];
    e = F[2] * if(setsearch(sq, b), 2, 1);               \\ the Pell list starts from alpha = sqrt(eta_b)
    check(charpoly(Mod(x, g0)^e, x) == hb(b), Str("b=", b, ": eta_0^", e, " == eta_b (charpoly)"));
    res = fampowers(g0, PI);
    want = if(b == 5, [[1, -1], [4, 5]], [[e, b]]);
    printf("   b=%9d n=%2d eta_0~%.6g J=%4d (doubled %d) gap/rhs=%.3g hits=%s\n", b, e,
           polrootsreal(g0)[1], res[2], res[4], if(type(res[1]) != "t_VEC", 0, res[3][2]/res[3][3]), res[1]);
    if(res[4], listput(dbl, b)); listput(Js, res[2]);
    check(type(res[1]) == "t_VEC", Str("b=", b, ": certificate for J < j < M0"));
    check(res[1] == want, Str("b=", b, ": family-type powers ", res[1], " == ", want));
    listput(keys, [Vec(polredabs(g0)), b]));
  keys = vecsort(Vec(keys), 1);
  for(i = 2, #keys, check(keys[i][1] != keys[i-1][1], Str("(D) K_", keys[i-1][2], " != K_", keys[i][2])));
  printf("   %d fields in %.1f s; J doubled for b = %s; J from %d to %d\n", #fields,
         (getabstime() - t0)/1000., Vec(dbl), vecmin(Vec(Js)), vecmax(Vec(Js)));
  return([#fields, Vec(dbl), vecmin(Vec(Js)), vecmax(Vec(Js))]);
};

run() = {
  my(PI, L, Lodd, nf, full);
  default(realprecision, 120);
  PI = pibr();
  secG(PI);
  L = secP();
  Lodd = secQ(L);
  check(Lodd == [3], Str("(Q) b with n(b) odd >= 3 and not in the Pell list: ", Lodd, " == [3]"));
  nf = secS(L, Lodd, PI);
  full = (M0 == 6082138 && BMAX == 21000000 && BLIST == BMAX && GCONST == 17377/100000 && JSTART == 1
          && QSTART == 3 && PCAP == 0);
  if(full,
    check(nf[1] == 25, Str("25 fields examined (got ", nf[1], ")"));
    check(nf[2] == [-3, 3, 5, 9] && nf[3] == 31 && nf[4] == 246,
          Str("J doubled exactly for b = -3, 3, 5, 9 and 31 <= J <= 246 (paper 2, Prop. 10.20)")));
  printf("\nE164 GATE: %s%s   (%d failures)\n", if(FAIL, "*** RED ***", "GREEN"),
         if(full, "", "  [PARTIAL: parameters lowered]"), FAIL);
  if(FAIL, quit(1));
  return(0);
};

run();
