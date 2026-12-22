# F668. Boolean-incidence comparison at the current full rectangular MM oracle

F665–F667's two-mode prior is Alman–Li arXiv:2509.14489 Appendix B, with Sergeev arXiv:2212.01776's known two-mode disjointness layer tilings. Here we reprice the three-mode physical box construction using the newer arbitrary-dimension dense exponent, not the weaker square-only price. The quoted benchmarks do not assert superiority to arbitrary algorithms on Boolean incidence or to ordinary unmasked MM. The statements are exact algebraic/arithmetic, not implementation timings.

## 1. Sources and transfer from their dense exponent

Amanov–van den Berg–Zuiddam [arXiv:2610.30054](https://arxiv.org/abs/2610.30054) give the characteristic-independent upper exponent G(x) for logs x=(a,b,c), ordered a≥b≥c:
  G=a+b when c(a+b)≤ab, else G=(ab+ac+bc)^2/(4abc).
The arithmetic upper is enough for the positive statements. V. Vassilevska Williams [The exponents for rectangular matrix multiplication are also tight](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf), Theorem 1 and §4.1, claims a matching lower and equality of the asymptotic exact-rank exponent over every field. The oracle-matched lower numbers below invoke that theorem, not an independent proof of its hard geometric ingredients.

Characterize the dual of the displayed G (F665 §2 convention) by
  Q_G={u∈[0,1]^3 : u_I+u_K+u_J+2√(u_Iu_Ku_J)≥1}.             (★)
Here is an elementary conversion check. For u positive on the componentwise lower boundary set t=(1−Σu)/2=√(Πu)>0 and r_i=u_i+t. Expanding `Πr_i−t Σ_{i<j}r_i r_j` gives `Πu_i−t²(Σu+2t)=0`; thus h=(Σ1/r)^(−1)=t and D=Σr−h=1. The normalized price of dimension axis i in the three-arm formula is (`Σr−r_i`)/D=1−u_i, precisely. At u with a zero coordinate on this boundary, Σu=1 so it is a convex combination of the flattening directions e_j. Any u satisfying (★) dominates such a boundary value on its ray. Conversely any strictly positive boundary u is exposed on x>0: set a_i proportional to (1−h/r_i)^−1. Then if S=Σ_{i<j}a_i a_j and P=Πa_i, we have (S−2P/a_i)/S=h/r_i; this is exactly the equality case r_i proportional to 1/(S−2P/a_i) in the Cauchy–Schwarz proof of G. Hence any point strictly short of u on its ray violates the dual inequality for this x. On a zero-coordinate ray with u strictly short of Σu=1, use a=(1,1,k) with the long coordinate in a zero-u slot; saving Σa−G approaches one as k→∞. This also excludes zero and establishes (★).
Therefore true dual Q⊆Q_G already from upper g≤G; equality requires the cited matching rectangular lower. A primal derivation: the formula G is the supremum of the normalized 3-arm wire prices plus boundary flattenings (the source gives the extremizer). It is thus a convex homogeneous exponent price admitting the uniform dense-leaf packing argument of F665 even without assuming exact optimality.

## 2. Fair padded one-bit competitor

A local action may use ghost boxes: intersect each box with the live chain language, partition only these live triples, and allow arbitrary overlap in the invalid triples. On each leaf the original A/B comparability zeros and C projection remove every invalid triple, even if repeated between leaves. Tensoring across the physical bit blocks is compatible with the joint comparability mask. For lower-bound control each leaf is nevertheless paid as one unrestricted matrix product on its FULL padded dimensions, the same oracle as all earlier comparisons.

The minimax lower (and upper if wanted) works directly with unnormalized moments (F667 §1), since the recursion is a sum of products of width prices; no probability normalization depending on sum of padded volumes is needed. There are exactly eight possible sorted width profiles for 1-bit ghost partitions, after removing per-box dimension dominance. Use Q_G direction (0.185,0.397,0.185), satisfying (★) by exact squaring. The minimum weighted action moment there exceeds 3.518; the rounded value from the certified interval is 3.51859630368974. Hence **any adaptive one-physical-bit-at-once plan with these padded independent dense products** costs ≥3.518^m on side 2^m, if the dense oracle equality holds. A full-only one-bit plan (so also valid in the ghost model) costs ≤ O((3.520+ε)^m). This lower is not against cancellation-driven adaptive single-bit local stencils with arbitrary linear rank-one combinations accumulated into larger non-dense objects, nor against multi-bit masks/packing.

## 3. Certified same-backend constructions

F668_certify_incidence_true_rectangular_oracle.py exact output:
- 2-bit menu P0/P1 and the seven physical boxes of F665 and their mirror: per-bit base ≤3.513 (533 simplex nodes).
- variable slab width menu with blocks ≤11, of F667 and their mirrors: base ≤3.505 (413 simplex nodes), side exponent <1.81 (with some fixed slack).
- strongest independent padded 1-bit competitor lower ≥3.518 as above, so the gap does not originate from restricting padding or the dense rectangular backend. Do not compare the 3.505 to the square-only 3.60836 as if all gain were the stencil.

For the exact certificate subdivide simplex p with Σp=1 and parameterize the lower boundary as u=λp, λ+2λ^(3/2)√(Πp)=1. Over each triangle replace Πp by the product of piecewise coordinate maxima at corners. Bisection with rational squaring gives a common radial lower L. For any p in the triangle, all moment functions are decreasing in each u_i, and comparison at u=Lp upper bounds the true rate. For fixed L each individual action moment is convex in p, so its vertex max upper bounds the triangle. The powers at vertices are rounded outward via integer interval arithmetic inherited from F667. F668 JSON SHA 827a034aff353f727fadb61e0b1347880ede3284f458ef2a7193111254fddff5.
