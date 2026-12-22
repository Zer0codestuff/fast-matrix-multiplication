# D792 — Global fixed-rank recursive Frobenius pressure lower 4.44628869; deterministic exponent construction

**New lower.** Every real recursive ordinary matrix multiplication tree which uses a seven-product 2×2 seed at every node, even changing those seeds or their gauges arbitrarily and nonstationarily, has expanded Frobenius-input maximum-output coefficient growth at least `ρ^L`. Here
```
v* = unique positive root of 8v³−4v²−2v−3=0,
S* = ((v*+1/2)^2(v*²+1/4))/v*³,
ρ = 1+√3 (S*)^(2/3),   4.44628869 < ρ < 4.44628870.
```
Thus the full recursive class now lies within **0.54%** of the upper-base certificate 4.470367 of D791, relative to that upper. This is a fixed-rank expanded-positive-coefficient statement, not a lower bound on observed floating-point errors, total arithmetic complexity, or nonrecursive larger base schemes. The two endpoints are not claimed equal.

## 1. Exact mixed triangle minimum

For independent (x,y∈R²), put (d=|\det(x,y)|). Define the mixed triangle product
```
T = ∏_(z∈{x,y,x−y}) (||z||₁ ||z||₂)^(1/2) / d^(3/2).
```
Its exact minimum is (sqrt{S*}). To see this, for any fixed triangle shape, minimize over common Euclidean rotations first. The Euclidean factor and determinant are unchanged. On a rotation interval with all coordinate signs fixed, each positive l¹ length is a linear sinusoid f, with ((\log f)''= -1-(f'/f)^2<0). Thus the log of their product is strictly concave between the breakpoints, so a min is at a breakpoint where a side is horizontal or vertical. By rotating by π/2, scaling and relabeling the three sides, take (x=(1,0)), (y=(u,v)), (v>0). Projection outside (0≤u≤1) cannot be optimal: clamping u to that interval decreases both other side lengths in both norms and leaves d fixed. Swapping the horizontal endpoints gives (0≤u≤1/2). Put (q=u(1-u)∈[0,1/4]). Now
```
T² = (v²+v+q) · √(v²+(q−v²)²) / v³ = A√B/v³.
```
It blows up as (v→0) or (v→∞), uniformly in q (use (A≥v,√B≥v) at zero and (A≥v²,√B≥v²−1/4) at infinity). Hence a minimum exists.

There is no interior stationary point. The q-equation (B+(q−v²)A=0) implies (w=v²−q>0) and (B=Aw). Since (A=2v²+v−w) and (B=v²+w²), it gives (2w²−(2v²+v)w+v²=0). The log-derivative in v at fixed q is
```
(2v+1)/A + (v+2vw)/B − 3/v.
```
Substituting (B=Aw) into stationarity yields (3w²−(2v²+2v)w+v²=0). Subtracting these equations gives (w(w-v)=0); the positive w is v. Then the first equation reduces to (2v²(1-v)=0), so v=1,q=0, not interior. Hence compare both boundaries. At q=0 the square of (T²) is ((v+1/v)(v+1/v+2)), minimum 8. At q=1/4, (T²=((v+1/2)^2(v²+1/4))/v³), already 45/16<2√2 at v=1. Its derivative has the sign of the cubic (8v³−4v²−2v−3) for v>0; Descartes plus opposite signs near zero and infinity gives a unique positive root. The isosceles boundary therefore gives the stated sharp (sqrt{S*}).

## 2. Multiply three triangle inequalities, then average the hierarchy

Use de Groote's physical Strassen orbit and D786's six rank-one incidence. For the six input-Frobenius/output-entrywise-l¹ atom products there are two Euclidean norm roles at the internal physical axis, giving the normalized Euclidean triangle constant (	au₂=(2/\sqrt3)^{3/2}). The two exterior physical axes each have one Euclidean and one l¹ role, giving the mixed constant (\sqrt{S*}). The rotated-dual identity (G^{-T}J=JG/\det G) and the two occurrences of every one of the three primal rays and every rotated dual give a product lower over the six atoms of ((\tau₂ S*)^4), exactly as in D789 with its weaker mixed estimate. AM–GM gives six times its sixth root. The special atom contributes ≥4 to the sum: the 2×2 Frobenius bound √2√|det| for each of the two inputs, and entrywise l¹ bound 2√|det| for C, with determinants telescoping. Divide by four output coordinates to obtain the one-seed mean lower
```
m ≥ [4+6(τ₂ S*)^(2/3)]/4 = 1+√3(S*)^(2/3).
```
This arithmetic bound is not sharp as an equality statement for a single seed. Equality in the special atom's two Frobenius bounds requires (G₀G₁^{-1}) and (G₁G₂^{-1}) scaled orthogonals, forcing the same normalized triangle shape at all three axes. The internal Euclidean optimum is equilateral, but the exterior mixed optimum is the isosceles v*>1, not equilateral v=√3/2. Strictness seed by seed is not used to claim a uniform better number. For arbitrary varying nodes, average output words by inducting: each term multiplies its local weighted entry mean by the mean of its child (≥(ho^{L-1})), then sum over terms. The root mean ≥(ho^L) gives the claimed max lower independent of the schedule.

## 3. Deterministic asymptotic construction from D791, no random run required

D791 has an efficient Las Vegas orientation-tree generator, but its theoretical exponent can also be attained deterministically without preserving its polynomial prefactor. Suppose the fixed seed weights admit certified computable rational upper tables (as with ordinary rational matrix factors and the Frobenius input norms), and use a rational upper table (\tilde b). Take a fixed β strictly above (max(\tilde m,\tilde B)), or approach the limit by choosing an interval table with error O(1/k) and β at least 1/k above its certified upper max. D791 §2 provides an all-word threshold (O(k+1)\beta^k) at macro depth k for fixed β. With the varying O(1/k) margin the same mgf proof yields a threshold (O(k²+1)\beta^k): (S=\sum \tilde b[X,t]/β) is bounded by a fixed scalar, (mathbb ES≤1-c/k), so (mathbb E e^{s(S-1)}≤1) at some explicit rational (s=\Theta(1/k)) by Taylor with a bounded second derivative. This parameter choice can be verified by elementary rational upper bounds on exp, and the threshold rounded upward.

At binary recursion depth L choose (k=\max(1,\lfloor \frac12\log_7 L\rfloor)). Enumerate the finitely many orientation trees of depth k and run the exact rational all-words certification on each; at least one must pass by D791. At most (4^{(7^k-1)/6}=\exp(O(\sqrt L))) candidates, each verifiable in (O(7^k\,\mathrm{poly}(L))) bit operations for the fixed algebraic witness (or by preserving fixed rounded coefficient precision for a fixed β). Thus this precomputation is subdominant to the (7^L) arithmetic work for the matrix product. Recursively use the one passing macro seed of dimension (2^k), and finish with any fixed exact algorithm for the residual depth <k. The stationary macro coefficient objective multiplies because leaf factors are Kronecker products, and the maximum output-entry word factors over the levels. Thus total coefficient weight is bounded above by
```
max(m,B)^L · exp(O((L/k)log(k+1) + k)) = max(m,B)^(L+o(L))
```
for the fixed seed of interest with rational factors (here max(m,B)>1). More generally use the multiplicative form (max(m,B)^L\exp(o(L))), valid without assuming that maximum >1. For a fixed finite macro k and β, only a finite table of orientations is required and its asymptotic certified base can be made arbitrarily close to max(m,B), but this note does not present a practical finite-state table better than D789. Deterministic enumeration may be huge at finite depth; the D791 randomized certification remains the practical specification from these notes.

## Replay and attribution

`verify_D792_exact_mixed_triangle.py` (SHA `bf8109a04c6324c188e38a5d3a122b5d82feb6a29a281d7f433476a9be0d2494`) independently computes the stationary resultant, verifies the boundary derivative, and compares rational sixth powers after exact bisection. JSON SHA `825458e6e06921da1bb4fc71f6f67ce704a733424450e3736ddf2ee679288b36`. No floating-point number is used to certify the interval. The axial-side strategy is related to [Numaro's entrywise-l¹ triangle method](https://numaro.tech/research/strassen-stability-2026/), but the objective here is mixed (Euclidean and l¹ each on two endpoint roles), with a distinct positive cubic optimum. The rank-seven physical reduction is de Groote. D791 random orientation argument and D789 coefficient recurrence are dependencies of §3, not of the new algebraic lower.
