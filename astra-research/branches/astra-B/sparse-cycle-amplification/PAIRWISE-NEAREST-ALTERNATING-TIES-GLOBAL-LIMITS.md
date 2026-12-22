# All fixed-precision pairwise-average laws converge: point masses or one uniform triple

Fix any finite strictly ordered real grid. Choose one alternating parity class as preferred, and round each exact midpoint between adjacent grid points to its preferred endpoint. Binary floating-point ties-even and ties-odd on any finite ordinary binade range are examples; neighboring formats have alternating parity even where the spacing changes. Let the input leaves be iid from **any** probability distribution on this grid. At each step round the arithmetic average of two children to the nearest grid point using that tie rule, and repeat on a balanced tree. Then, as depth grows, the law always converges. Its possible limits are exactly:
- a point mass at a preferred point;
- the initial point mass itself if the input is deterministic at a nonpreferred point; or
- the uniform law on three consecutive points, with preferred extremes and nonpreferred middle.

Thus there are no other limiting laws, nor oscillatory or chaotic probability-law attractors. This is a fixed finite grid, iid-leaf, synchronous balanced-tree statement. The limit need not be the correctly rounded underlying mean, as certified for actual dot-product leaves in 1cd4feac…. A mixed limiting law is real, not a finite-length artifact. Convergence in total variation is superpolynomial in the dyadic width for every nonconstant case, with constants dependent on the input law and grid. The theorem does not determine the selected attractor from the initial probabilities, claim uniform basin sizes, or treat sequential, message-passing or correlated averaging.

## 1. Two dynamical lemmas with no equally spaced grid assumption

Write T(a,b) for the rounded average, and Φ for the probability-law map when its two arguments are independent draws from the same law. It is polynomial in the probabilities (hence continuous), monotone in each input value, and T(a,b) lies between the arguments.

**Nonpreferred point masses cannot be approached by another orbit.** Fix a nonpreferred location x. Whenever y≠x, T(x,y)≠x: if x,y are adjacent the tie chooses y, and if not the midpoint lies at least past x's own nearest boundary, strictly if the neighboring point lies before y. If s is the off-x probability, one-off pairs all remain off x, and off-x pairs at the same point also remain off x. For a grid of d≥2 points,

    s′ ≥ 2s(1−s) + s²/(d−1).

For 0<s≤1/4 this is at least 3s/2, and for s≥1/4 it is at least 1/[16(d−1)]. Hence every nondeterministic-at-x initial condition has a strictly positive lower bound on s along its entire orbit.

**Intervals with preferred endpoints have attracting exterior.** Take a closed grid interval I=[a,b] with both endpoints preferred, allowing a=b. The interval is preserved. If y is inside and x is outside, the distance of T(x,y) to I is at most an a priori factor γ<1 times the distance of x to I. For x above b monotonicity reduces to y=b; if x is immediately adjacent to b it ties inward, and if x is farther it cannot round to x since the midpoint is strictly before x's first nearest boundary from below. The lower side is identical. Finite grid gives one γ<1. For two outsiders any resulting distance is at most the maximum of their distances.

Raise distance to a fixed high enough integer power α so that 2γ^α<1. With W the expected distance-to-I to that power and s the exterior mass, the one/two-off split gives
 
    W′ ≤ 2[(1−s)γ^α+s] W.

The positive minimum exterior distance bounds s by a constant times W. Thus a sufficiently small neighborhood of the entire simplex supported on I lies in an invariant exterior-contraction basin: W and s geometrically vanish without assumptions about the internal probability law. Moreover once the exterior probability is small enough, it vanishes superpolynomially in width. Indeed choose t so that t repeated one-outsider contractions must enter I on this finite grid. A t-depth tree with at most one exterior leaf then produces an interior value; all other subtrees stay in I. Consequently s_(k+t)≤binom(2^t,2)s_k² from independent leaves. Iteration gives s_k≤C exp(−c A^k) for some A>1 once the orbit enters the basin, with an intermediate-depth factor at most 2^t by a union bound. This includes convergence to a preferred singleton whenever that singleton is an accumulation point.

## 2. Boundary forcing and a complete global convergence proof

On a contiguous support interval containing at least four grid positions, denote the lower and upper extreme probabilities by u and v; use the full initial hull and retain zero endpoints if needed. Returning the lower endpoint requires either two copies of it, or one copy and its immediate successor with the tie won inward. Similarly for the upper endpoint. Thus u′=u A and v′=v B with

    A+B ≤ u+v+2(1−u−v) = 2−u−v,

since the four endpoint/adjacent positions are all distinct. Hence u′v′≤uv(1−(u+v)/2)². If uv had a strictly positive limit, u+v≥2√(uv) would force strict contraction forever; so uv→0. Every limit point belongs to one of the two proper faces lowering the hull length.

Use induction on the initial hull length. One point is deterministic. On two adjacent points the nonpreferred probability squares at every step. On three points with both extremes nonpreferred their respective probabilities square, so the middle attracts except deterministic extremes. On a triple with preferred extremes, let (u,v,w) be its lower, middle and upper masses. The average of the two extremes rounds to the middle regardless of spacing: if the average lies on its right, it is strictly before the middle/right midpoint since the left gap is positive, and analogously on its left. Consequently
 
    u′=u²+2uv,     w′=w²+2wv,     v′=v²+2uw.

If u−w is nonzero it is multiplied by 1+v at each step. Its magnitude stays bounded away from zero and increases, thus v→0 by summing its increments; then uw→0 from the third equation, so the heavier extreme wins. If u=w=z>0 then z′=2z−3z² enters (0,1/3] and converges upward to 1/3; if z=0 the middle point mass is deterministic. This proves these base cases.

For a longer hull, the nonempty compact omega-limit set Ω is invariant both forward and onto under Φ: continuity gives forward invariance, and convergent subsequences of the preceding iterates give onto. Every z in Ω lies in a proper endpoint face by boundary forcing. Apply induction to the forward orbit of such a z, which remains in Ω, to conclude that Ω contains one of the stated fixed laws. If it contains a preferred point mass, the attracting-exterior lemma for its singleton forces the entire original orbit to converge to it. Nonpreferred point masses were excluded unless initially deterministic. If it contains a uniform triple, the attracting-exterior lemma for that triple interval makes the original orbit approach the triple simplex, so **all** of Ω is inside that interval.

It remains to show that Ω inside this triple is a singleton if it has no preferred point masses. The direct triple equations show that any asymmetric law in Ω would converge to a preferred extreme, which would then also be in Ω. Thus every law in Ω is symmetric, and its common extreme mass z is positive by the nonpreferred repeller. Onto invariance and f(z)=2z−3z²≤1/3 imply all such z≤1/3. If the compact set had minimum z_min<1/3, its preimage z≥z_min would satisfy f(z)>z_min (for z∈[z_min,1/3], f is increasing and f(z_min)>z_min). Contradiction. Thus Ω is exactly the uniform triple. This closes the induction and proves global convergence, not just classification of fixed points.

## 3. Rate at a mixed limit and prior scope

When convergence is to a triple, its exterior probability s_k has the stretched-exponential-in-width rate of §1. Write d=u−w, z=(u+w)/2 for its two extreme probabilities along the real orbit, which may have tiny outside mass. The pairs falling within the triple contribute exactly the same polynomials as above; all other contributions to any coordinate are O(s). Thus

    d_(k+1) = (1−s_k+v_k) d_k + O(s_k),      1−s_k+v_k→4/3,
    e_(k+1) = −3 e_k² + d_k²/4 + O(s_k),    e_k=z_k−1/3.

Because d_k→0 and the homogeneous coefficient is eventually bounded below by a fixed >1, solve the first recurrence backward from infinity: |d_k|≤C Σ_{j≥k} c₀^(−(j−k+1))s_j for some c₀>1. This is bounded by the same superfast envelope as s_k. The second recurrence then has |e_(k+1)|≤3e_k²+C exp(−c A^k). After e becomes small, induction with a slightly smaller base A′∈(1,min(2,A)) gives |e_k|≤C′exp(−c′ (A′)^k); choose a sufficiently late start and use the surplus in squaring relative to A′. Thus total variation to the mixed limit is exp(−Ω(w^δ)) for some δ>0, as also true for preferred point masses. For a reflection-symmetric distribution on a reflection-symmetric grid around a nonpreferred central point (reflection preserves the parity class), the uniform central triple is forced if the initial law is not that point mass: symmetry persists and no other permissible attractor is symmetric around the same point. This supplies examples with wide initial supports.

[Quantized consensus of Kashyap–Başar–Srikant](https://doi.org/10.1016/j.automatica.2007.01.002) is neighboring primary prior but treats randomized interacting agents with conservation of their sum; here the probability law evolves synchronously on an iid balanced tree and deterministic rounding can shift the mean. [Connolly–Higham–Mary](https://doi.org/10.1137/20M1334796) concerns stochastic rounding and traditional sequential stagnation. Neither result is used as a substitute for the global-limit argument. No claim is made for ties directed uniformly left/right, nonalternating preference, infinite grids, or finite populations with dependent messages.

## 4. Replay

Run python3 verify_pairwise_nearest_alternating_ties_global_limits.py. It checks all interval endpoint and one-defect inequalities on unequal grids for both parity classes, enumerates exact triple distributions, and replays wide symmetric laws whose mixed limit is forced by the proof. The exact compressed p-grid certificates and product-specific basins remain in the companion 1cd4feac….
