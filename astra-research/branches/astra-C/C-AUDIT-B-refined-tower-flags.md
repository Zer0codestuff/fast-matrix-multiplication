# C audit: B's refined binary/ternary inverse-fibre tower

**Pass for the analytic delta in RR-REFINED-TOWER-BINARY-TERNARY-AFFINE-MASK.md.**
This audit covers the degree-p flags, descent, orbit counts and numerical
width/excess constants, not a new mask tape theorem.

- Work over $F_s$, $s=r_0^2$, $r_0=p^e$, $e=p$ for $p=2,3$.
  The original extension has exact degree $r_0$ by the pole argument,
  so this remains its degree after constant extension (the rational
  pole establishes the field of constants at both levels). The
  additive kernel $W$ has dimension e over $F_p$. Constant Frobenius
  fixes the defining original variables and acts on W by $u\mapsto u^p$.
  In both characteristics it satisfies $\sigma^e=-I$ and
  $(\sigma+I)^e=0$. Thus there is an invariant full flag, without a
  false assumption of diagonalizability. For each stable H in the
  flag, $H\rtimes\mathrm{Gal}(F_s/F_p)$ is a subgroup of the actual
  Galois group. Its fixed field descends, includes the original base
  level, and the next step has degree exactly p by index. The field
  lies inside the full original Fp next level, so cannot have added
  constants; it also inherits a rational place below the pole.
- At intermediate h after level j, use the degree $p^{e-h}$ remaining
  above it: Hurwitz gives $g_{\rm mid}-1\le(g_{j+1}-1)/p^{e-h}$,
  hence $g_{\rm mid}\le r_0^j p^h+1$. The degree-$p^h$ intermediate
  extension above j retains complete splitting of the starting
  $r_0^2-r_0$ nonzero-trace values. This yields
  $N_1(F_s)\ge(r_0-1)r_0^j p^h$. Since intermediate curves have
  genera tending to infinity, the limsup upper bound of
  [Drinfeld–Vlăduţ](https://doi.org/10.1007/BF01083182) forces
  $N_1/g\to r_0-1$ across the full refined sequence. Each degree-p
  step has at most p times the preceding F_s-rational places, so
  $g_{\rm next}/g\le p+o(1)$. This is separate from the approximate
  Hurwitz *upper* bound on intermediate g; one cannot infer genus
  jumps ≤p directly from that one-sided bound. Eventually the
  monotone choice of maximal stage under a genus cap is valid.
- Binary: all 12 chosen roots have F2-orbit size exactly four by
  the first coordinate alone. Count $3\cdot4^{j-1}2^h$ distinct
  descended degree-four places and at least $(.75-o(1))g$.
  $n=\lfloor .7g\rfloor$ fits; the RR arithmetic gives
  $c=8n+3g-1\le8.6g-1$ and $m/4\ge8.75g$. The chosen maximal stage
  ensures $g>4m/315$. Relative private exponent at least
  $1/2250-1/2500=1/22500>1/30000$. In the bank,
  $3d\le.3n$ against density exponent
  $1.2-H_2(.3)>.318$, whose resulting m-normalized margin
  exceeds $1/30000$.
- Ternary: the trace-zero kernel and F27 intersect only at zero
  because $2\ne0$, so their union has size 53. Removing F9 loses
  at most six more since F9 intersects F27 in F3. The 670 lower
  count has original F3-orbit size exactly six already in the
  first coordinate. Its descendant place count divided by g has
  liminf at least $670/(6\cdot 27)>4.13$, sufficient for 4g
  marked places. $m\ge208g$ yields $c=51g-1<m/4$ with linear
  slack. Stage jump $13/4$ implies $g>m/676$.
  $H_3(1/4)=H_2(1/4)/\log_2 3+\frac14\log_3 2<.67$,
  so rate .3 is feasible. The type exponent is
  $\rho=1.5-(5/4)\log_3 2>.71$, bank price exponent $2d-\rho n$
  is strictly negative. The symmetric intercept correction
  $-v_i^2/2$ is label-only and gives fixed offset
  $(v_j-v_i)^2/2$ under inverse increments; no division in data
  formulas. The private margin $.3/676-1/2500>1/30000$ also holds,
  and bank margin is larger.

The original-link citation in an early B draft labeled
10.1016/0022-314X(83)90004-4 should be corrected to
10.1007/BF01083182; the proof uses the standard DV bound and is not
affected by that metadata issue. The stricter masked product claim
at width $Q^{1/2500}$ follows in both prime label characteristics,
for all sufficiently large exponent m, if C910's projected
inverse-fibre construction is used unchanged.
