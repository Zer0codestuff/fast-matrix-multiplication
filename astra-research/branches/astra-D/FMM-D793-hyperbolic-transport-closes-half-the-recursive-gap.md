# D793 — Global ordinary rank-seven recursion lower base 4.4569465

**Improvement.** In the same Frobenius-input, maximum-output positive coefficient mass as D789–D792, for *every* real ordinary rank-seven seed the local mean is **strictly above 4.4569465**. The max coefficient mass in every depth L recursion using *arbitrary* such seeds therefore exceeds (4.4569465^L), including arbitrary nonstationary changes of the seed/gauge. D791 gives an upper 4.470367 with a subexponential prefactor, leaving a gap **<0.301% of that upper base**. This tightens D792's 4.44628869 by trading off the three physical triangle shapes with the non-rank-one atom instead of minimizing those components separately. No global optimum, rank lower, numerical accuracy floor, or nonrecursive bound is claimed.

## 1. Couple the full-rank atom to the triangle shapes

Use physical gauges (G_i) as in D786 and normalize (|\det G_i|=1) without changing any atom masses. Write (S_i=G_i^T G_i). For any physical reference vector (u
e0), the Rayleigh ratio (r=(u^TS_i u)/(u^TS_j u)) lies between the positive reciprocal eigenvalues of (S_j^{-1/2}S_i S_j^{-1/2}), whose determinant is one. Therefore
```
||G_i G_j^-1||_F² = tr(S_i S_j^-1) ≥ r+1/r.
```
For each exterior vertex (i∈{0,2}), minimize its mixed triangle product over orthogonal rotations of the same shape *only as a relaxation*. By D792 an axis side attains that minimum. Let u be its corresponding reference side, among (e_1,e_2,e_1-e_2). Define the two heights (v=1/||G_i u||²), (w=1/||G_1 u||²), and (C(v,w)=(v/w+w/v)/2). Since determinant-normalized heights are reciprocal to these squared side lengths, the displayed full-rank Frobenius factor squared is ≥(2C(v,w)). The full-rank output contribution has entrywise l¹ ≥2; the product across that atom is therefore ≥(X=4\sqrt{C(v_0,w_0)C(v_2,w_2)}). Taking exterior orientations separately for this bound does not discard the Rayleigh constraint: it uses the original common shape matrices, invariant under the orientation relaxation.

The exterior mixed products squared are bounded below by
```
S(v)=min_(0≤q≤1/4) A√B/v³,  A=v²+v+q, B=v²+(q-v²)²
```
as in D792. The middle Euclidean triangle product squared E² is ≥
```
e(w) = min_(0≤q≤1/4) [w²+(q-w²)²]/w³
     = {1/w if w≤1/2; (w²+1/4)²/w³ otherwise},
```
at either of the two heights selected by the outside vertices separately. This follows by the same clamping to (0≤u≤1/2) in the axial/rotation representation of the middle shape; it uses only the chosen side's height w. Thus the AM–GM bound on six rank-one atoms is ≥(Y=6[S(v₀)S(v₂)e(w₀)^{1/2}e(w₂)^{1/2}]^{1/3}). Both middle-height estimates are valid simultaneously because (E²≥\sqrt{e(w₀)e(w₂)}); the side labels need not coincide.

## 2. Weighted two-height relaxation and exact lower

The mean is at least ((X+Y)/4). Apply ((X+Y)≥(X/λ)^λ(Y/(1-λ))^{1-λ}) with (λ=9/40). The resulting product splits into two exterior/middle pairs. If (F(v,w)) is
```
4^λ 6^(1−λ) / [4 λ^λ (1−λ)^(1−λ)]
  · C(v,w)^λ · S(v)^[2(1−λ)/3] · e(w)^[(1−λ)/3],
```
this proves (m≥\sqrt{F(v₀,w₀)F(v₂,w₂)}), hence (m≥\inf_{v,w>0}F(v,w)). Comparison raises expressions to the 120th power, giving rational powers (C^{27} S^{62} e^{31}). When evaluating (S=A\sqrt{B}/v³), its even exponent 62 makes the comparisons entirely rational.

The certificate for (F>4.4569465) covers all v,w:
- (v≤0.9): D792's q-derivative numerator has minimum (v²(7-4v-4v²)/8>0) on the real q-line. Thus (S) is smallest at q=0 and is bounded below by its q=0 value at v=.9, because (v+1/v) decreases on (0,1]. It exceeds 2.82.
- (0.9≤v≤0.93): split (v,q) into 30,000 exact rational rectangles. Lower-bound (A) and (B) by their separate endpoint norms and the squared distance of the interval [q_lo−v_hi²,q_hi−v_lo²] from zero. The squared comparison with (2.82² v_{hi}^6) succeeds everywhere.
- (v≥.93): the q-derivative numerator P is a convex quadratic in q and its value at q=1/4 equals ((1+2v+4v²-8v³)/8<0), decreasing for (v≥.93). It cannot change from negative to positive before that right endpoint. Thus the min is one of two endpoints q=0 or q=1/4. The former gives (S≥2√2>2.82). Wherever (S≥2.82), the exact comparison (C≥1, e≥1.5396007178) suffices.
- It remains q=1/4 and (v≥.93), where (S_v=(v+1/2)²(v²+1/4)/v³). For (v≥2), monotonicity of this function after the D792 cubic root gives (S_v≥S_2>2.82). For (w≤1/2) or (w≥2), use (e≥2) (for high w it is increasing from (e(2)>2)) and (S≥2.80663) from the D792 root enclosure; again direct rational comparison suffices.
- On the remaining rectangle (v∈[.93,2],w∈[.5,2]), (log F) with the explicit (S_v) is convex in ((\log v,\log w)). The terms \(\log C=\log\cosh(\log v-\log w)\), \(\log(v+.5),\log(v²+.25),\log(w²+.25)\) are all convex there, and the denominator terms are linear in the log coordinates. At rational center (v=1.0206921701, w=0.9208976482) compute its exact rational log-gradient. Each log coordinate varies by <2 over the rectangle, and twice the sum of absolute derivatives is (δ<7·10^{-11}). The convex tangent bound gives (F≥F_{ref}e^{-δ}≥F_{ref}(1-δ)). The last comparison with 4.4569465 succeeds with exact rational powers via (F_{ref}^{120}); no numerical convex minimization is relied on.

For the recursion, average over output words: every node's local averaged weights sum to more than the claimed base, and the child means meet the induction independently of their gauges. Therefore the root mean and then the max exceed the corresponding base to depth L. This is the same positive tape quantity upper-bounded by the D791 exact rational schedules.

Replay `verify_D793_hyperbolic_mixed_pressure_gap.py` SHA `3e32a2a274ae98ff302ad8fa9617ee5d0302f8b8676f56fe325e2c12d7b607eb`; JSON `0e7ed9d2565848e5002a579aa36e76185a140061c7383b19167d32b9bcb1f9ee`. Inputs are D786 incidence and the D792 mixed-triangle normalization; no numerical sampling assumptions. The comparison to D791 is mathematical coefficient-proxy only.
