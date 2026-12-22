# C audit: B's odd-prime degree-two coupled bank

**Pass for the analytic delta in RR-ODD-DEGREE-TWO-COUPLED-BANK.md.**
The argument keeps all label extension exponents m allowed once large
and all data rings admissible (signed coefficients).

- For the second GS tower with step p over its prime constant field,
  there are $(p^2-p)p^{j-1}=(p-1)p^j$ split Fp²-rational places
  coming from nonzero-trace starting values. Exactly p−1 of them
  remain rational over Fp: initially the possible Fp nonzero
  trace values are Fp*, and at each step $y^p+y=2y$ on Fp gives
  exactly one next Fp value, nonzero. Hence the remaining orbits
  all have length two, giving at least $(p-1)(p^j-1)/2$ degree-two
  places over Fp. Since $g_j\le p^j-1$ and $n=\lfloor g/2\rfloor$,
  there are enough *distinct* places for all $n(p-1)$ marked roles.
- The complete splitting lower count combined with the upper
  $g_j\le p^j$, then Drinfeld–Vlăduţ over Fp², gives $N_1/g\to p-1$.
  Each step is degree p, so $g_{j+1}/g_j\le p+o(1)$ as in the
  previous independent refined-tower audit (there is no need to
  insert intermediate degrees here). A maximal stage with
  $g\le m/(8p+5)$ therefore has $g>m/((8p+5)(p+.1))$
  eventually. The existence of the separate degree-m residue place
  follows via Hasse–Weil; it need not come from a tower extension step.
- $D_G=2(p-1)n\le(p-1)g$, RR surjectivity/injection is as before,
  and codimension $c=2D_G+3g-1\le(2p+1)g-1$ is smaller than
  $m/4$ by at least $g/4+1$. The inverse graph Fourier fibre
  therefore hits both s and $s^{-1}$ as intended.
- The odd symmetric offset has just $(\Delta v)^2/2$ for a fixed
  nonzero relative label; one zero at the specified role per
  nonzero coordinate costs $p^{-2}$ in the uniform projected
  type quotient. Random linear generator expectation is
  $(p^d-1)((1+(p-1)/p^2)/p)^n$, and for $d\approx.4n$ the
  bank factor $k$ still leaves strict negative exponent, since
  $(1+(p-1)/p^2)^5<p$. Worst case is p=3 by monotonicity,
  and $(11/9)^5<3$ is the exact integer test $161051<177147$.
  The estimator is itself <1 and excludes a nonzero kernel word.
  This matches the earlier coupled relative-label census, rather
  than multiplying separate global unions of types and offsets.
- $d/2\ge .2n-O(1)\ge .1g-O(1)$ verifies
  $\alpha<1/[10(8p+5)(p+.1)]$. For p=3 the denominator is 899,
  so $1/1000$ has strict slack. The field scalar $1/2$ stays in
  label arithmetic; no sign/interpolation change on ring data.
