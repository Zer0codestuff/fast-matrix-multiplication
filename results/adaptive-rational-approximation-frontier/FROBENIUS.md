# Adaptive algebraic computation trees inherit exact matrix multiplication lower bounds

24 December 2026.  The exact-work and cache-transfer reduction below is unconditional. Numerical exponents are conditional on the expressly named recent unrefereed exact spectral theorems. This removes the fixed-path assumption of the earlier singular-rational approximation reduction, not merely a bounded-branch-count approximation to it.

Consider a randomized algebraic computation over exact real words: operations +,-,×, rational division; comparisons between already computed scalar words (including constants); and word transfers. For each fixed seed, the computation has a finite tree of possible execution paths at the given input dimensions. Tests can choose input addresses, future computations, memory transfers and output order, with all actions and addresses fixed once a path is specified. We allow arbitrarily large finite trees: no bound in terms of the number of paths is imposed on the theorem. A tie can be a third branch. A zero denominator is failure. A full numerical product-shaped output must be returned regularly for success. For every sufficiently small input pair with AB≠0, require

    Pr[ ||F(A,B)−AB||_F ≤ ε ||AB||_F ] ≥ p,

where 0≤ε<1 and p>0 are fixed. Seeds may choose arbitrary real constants and trees; measurability is required. The success guarantee includes arbitrarily severe cancellation. The worst-case arithmetic budget is W, raw/cache transfer budget Q, and fast word capacity M≥1. Even if comparisons are not charged to W, their number must be bounded by a finite tree for each fixed seed and input size; no unbounded refinement or primitive floor/round operation is allowed. As usual, arithmetic includes operations on computed words, while simply copying/scaling by fixed constants during the formal tensor extraction may be treated as linear.

For m×k by k×l with inner k at least a constant multiple of min(m,l), crop the smaller exterior by a fixed factor if needed; transpose and swap so m≥l and k≥2l. Write D=ml for the cropped output dimension and k'=k−l. The theorem preserves the aspect exponents. The formal target of the transfer is the exact active ordinary MM tensor <m,k',l>. It admits a coefficientwise rational limit of tensor covers with:

* O_ε(log(2D)) times the original total arithmetic-rank budget W in an unrestricted single epoch, even with arbitrarily many free comparisons on each finite path;
* O_ε(log(2D)) times the original number of cache epochs, each local three-mode size O(M), with total local ordinary rank O_ε((W+D)log(2D)). The unrestricted rank bound implies D=O_ε(W log(2D)), giving total rank O_ε(W log²(2D)) in either accounting.

Thus, up to logarithmic overhead, the numerical exact work/traffic/joint Pareto exponent lower bounds transfer to the adaptive model. In particular at square size n,

    W ≥ Ω_ε(n^(9/4)/log(2n)),
    Q ≥ Ω_ε(n² + n^(9/4)/(M^(1/8) log(2n))).

These numeric consequences use the recent [November 24 exact exponent theorem](https://github.com/openai/math/tree/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026), [rectangular contact tripod theorem](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf), and the [exact joint epoch-price inequalities](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/9de4388b4e143edf340c5334c56f55200302812f/results/dense-matmul-communication/joint). They are assumptions here, not independently reproven. Ordinary exact algorithms attain the corresponding joint exponents with their usual slow scratch. No peak write-only workspace claim, no finite-bit lower, and no new ordinary exponent or hardware measurement is asserted.

## 1. Conditional rank lemma, with no union penalty for branch count

The following observation applies to any finite collection of rational-output pieces. Fix standard Gaussian Z∈R^D. Let a piece have an output G(Z) in an ambient Euclidean space containing the active Z coordinates, and a vector H(Z)=(G(Z),g_1(Z),…,g_b(Z)) containing all its rational test values. Its domain R is specified by signs of the g_j (and may exclude an algebraic null set). The test functions can have arbitrary degrees. For a generic constant output dual λ form

    Ψ(Z)=(H(Z), DH(Z)^T λ),     e=generic rank d_ZΨ.

At almost every point the Ψ-fiber is, outside algebraic exceptions, a whole affine plane of dimension D−e. Here is the full geometric argument. Apply the envelope calculation to f(λ,Z)=λ·H(Z). The gradient in its full variables equals (H,DH^T λ). On a generic constant-rank chart express this gradient as w(u) in independent local coordinates u; on a connected local fiber f(z)−w(u)·z is a constant j(u). Differentiate to obtain z·∂_i w=−∂_i j. The independent normals cut out a plane of the same dimension as the fiber. Its open subset is the original local fiber. Intersect with the fixed generic λ-slice. The sliced fiber has dimension D−e on its generic rank-open set. Rationality extends Ψ’s constant value from a relatively open subset to the entire resulting plane where defined. Its rank and regularity exceptions are algebraic null sets inside it, since the plane contains a regular point.

For the conditional Gaussian law, cover the rank-open set by countably many charts of affine planes q(u)+N(u)v, with q perpendicular to the plane and N orthonormal columns. Distinct planes cannot meet at regular points, because there their directions must both equal the differential kernel. A plane determines its constant Ψ value and thus its selected independent coordinates u. Assign each plane to its first chart. These parameter restrictions are Borel via the injective chart map into the affine Grassmannian and the Lusin–Souslin theorem. Extend each chart to the whole planes off null exceptional sets. The change-of-variables determinant is the absolute determinant of the e normal components of ∂_u q+(∂_u N)v, hence the absolute value of a nonzero polynomial P_u(v) of degree at most e. It is nonzero at some regular point in the original chart. As ||q+Nv||²=||q||²+||v||², the conditional Gaussian is the ordinary (D−e)-dimensional Gaussian tilted by |P_u(v)|. Change of variables on bounded sets then exhaustion justifies the disintegration. This is the affine-gradient-fiber calculation from the [fixed-tape approximation result](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/92856b558018a9c44e465f871dd38ea35e5644cf/results/cancellation-approximation-frontier), now applied to the vector of all tests, not just the output.

**Crucial new point:** since each g_j is constant on a whole regular Ψ-fiber, the sign-specified region R contains each such fiber in its entirety, or none of it. Conditioning on the branch R does not truncate its tangential Gaussian distribution. This would be false if we used G alone. No count of the possible sign patterns or pieces is needed.

Put β=1−ε² and a=(1+β/4)D. On ||Z||²≤a and successful recovery, the tangential coordinate v must lie in a Euclidean ball of radius ε sqrt(a), centered at the appropriate projection of the fixed G on the fiber. The ordinary Gaussian probability is largest for the centered ball. Gaussian hypercontractivity for degree e, interpolation between L¹ and L⁴, and Cauchy–Schwarz bound the tilted success probability on the entire fiber (with the stated radius cutoff) by

    (||P_u||₂/||P_u||₁) Pr[χ²_(D−e)≤ε² a]^(1/2)
    ≤ 3^e Pr[χ²_(D−e)≤ε² a]^(1/2).

If e≤β²D/512, then D−e−ε²a≥βD/2, so the elementary chi-square lower tail gives a bound exp(−β²D/256) for this displayed expression. The unconditional chi-square upper tail Pr[||Z||²>a] is also ≤exp(−β²D/256). These conservative constants follow from the standard Gaussian exponential moment inequalities (and [Gross hypercontractivity](https://doi.org/10.2307/2373688)). Therefore

    Pr[ Z∈R, ||Z||²≤a and success ] ≤ exp(−β²D/256) Pr[Z∈R].       (1)

For disjoint sign-defined regions of different rational pieces, sum (1) with their actual Gaussian probabilities. The upper-radius tail is added only once. If every reachable piece has small e, success is at most 2exp(−β²D/256), INDEPENDENT OF THE NUMBER OF BRANCHES. Conversely positive constant success for large D implies a positive-measure piece with e>β²D/512. Since d_ZΨ stacks DH with Hess_Z(λ·H), on that piece one of these two maps has rank ≥δD, δ=β²/1024. The generic rank-open set meets the positive-measure piece. No global continuity or a common Taylor expansion across pieces is assumed.

## 2. At arbitrarily small product, all comparisons stabilize along a fixed seed

Crop to the active one-sided chart as above. Write B₀ with full column rank l and a nonsingular pivot block of l rows; let S be its left inverse supported on the pivot rows. The coordinates (B,U=A_tail,C=AB) are birational: solve A_pivot by the pivot inverse. Probe

    (B,U,C)=(B₀,t U₀,t² Z),     t>0 →0,

with B₀,U₀ drawn from absolutely continuous bounded open chart bases small enough for the accuracy guarantee and Z standard Gaussian. Use a countable positive sequence t→0. For every fixed (B₀,U₀,Z≠0), infinitely many successes along that sequence have seed probability at least p, by continuity of probability for decreasing unions. Apply Fubini.

For a fixed seed every path is a finite rational tape. Examine every prefix expression on the chart (including the operands of comparisons). A nonidentically-zero rational comparison difference h_j has a generic integer Laurent order ν_j and nonzero rational leading coefficient g_j(B,U,Z):

    h_j(B,tU,t²Z) = t^ν_j (g_j(B,U,Z)+O(t)).

An identically zero comparison is a fixed tie. Paths generically undefined because of an identically zero denominator cannot succeed. All nontrivial exceptional coefficient and denominator zeros are algebraic null sets, taking a finite union for this seed. At all remaining chart points the comparison outcomes and therefore the entire execution path stabilize for sufficiently small positive t. Its eventual path region is exactly the conjunction of the signs of its own g_j for the visited comparisons (with the identically zero branches fixed). These regions partition the regular chart, including failure leaves. The output path slopes t^−2 F_π(B,tU,t²Z) either have a finite rational limit G_π or a negative leading order in some coordinate; the latter cannot give infinitely many successes. Hence overall infinitely-often success yields, almost surely in chart coordinates where it occurs, a stabilized path with finite G_π and ||G_π−Z||_F≤ε||Z||_F. The path's ordinary resource caps hold at those chart points.

For fixed generic B₀,U₀, apply Section 1 to all the eventual finite-output path pieces with H_π=(G_π,g_1,…,g_b). Their regions are saturated by their respective full affine fibers. If every positive-probability path had low rank e, the integrated success bound would contradict p for sufficiently large D. Thus some fixed seed, reachable path π, generic B₀,U₀,Z₀ and λ satisfy the rank conclusion. If a candidate path has rank high only at exceptional points, its generic rank is already at least as high; positive probability ensures a regular rank-open point in the actual region. Choose ν_j for each test along this one fixed path. Output components use the scale t^−2. The selected path is from an actual execution, not a fictional high-rank branch never reached.

This argument tolerates an exponential number of paths and adaptive signs, divisions, address choices, and output order. It only needs a finite tree for each fixed seed, so stabilization is valid. In a bounded-time algebraic computation model this is automatic.

## 3. Affine raw probes: exact mixed jets of all test leading values

Let X₀ annihilate B₀ with tail U₀. Let X' also annihilate B₀ with unrestricted tail and let Y' have zero pivot rows. Work with nilpotents x²=y²=w²=0 (a finite formal coefficient calculation). For output direction W' arbitrary set

    X=x X', Y=y Y', D₀=Z₀+wW',
    A=t(X₀+X)+t²(D₀−X₀Y)S,  B=B₀+tY.

The original raw input words are affine in the direction banks at fixed real t (no xy term in them). Direct multiplication gives

    AB=t²(Z₀+wW'+xy X'_tail Y'_tail),
    A_tail=t(U₀+x X'_tail).

At fixed regular t freeze the selected path and ignore comparisons as branch controls (but retain their numerical differences as linear readouts). After scaling output entries by t^−2 and test differences by their respective t^−ν_j, the combined limit is

    H_π(B₀,U₀+x X'_tail,Z₀+wW'+xy X'_tail Y'_tail).

The shift B₀+tY does not enter the leading term. A common regular leading denominator after canceling any Laurent powers allows extraction of bounded nilpotent jets to commute with the leading limit. This holds for every test even if its order is positive, zero or negative, and for output coordinates of higher order whose limits vanish. The chart shift in U cannot contribute to xy or xyw, because the only y increment in the limiting chart is xy. Thus the vector xy jet is exactly DH_Z(X'_tail Y'_tail). If Hess_Z(λ·H_π) has high rank instead, the xyw jet of the fixed scalar linear combination is exactly its Hessian pairing on (X'_tail Y'_tail,W').

For the work-only reduction, the DH case yields many readout coordinates including test events, but each readout of a comparison difference is linear and only the W arithmetic operations introduce fresh mixed rank-one terms (a division produces at most three). The Hessian case needs one scalar weighted sum of all scaled path readouts, then reverse differentiation with respect to the raw A words. Its w direction is a fixed linear pairing on A_pivot. The scalar sum has only linear added operations; reverse propagation through linear gates is linear, and classical reverse differentiation introduces only O(W) nonlinear gates. Extract xy as a vector to obtain precisely the Hessian-filtered MM tensor. This does not require that the leading comparison values themselves fit into memory simultaneously. Even free comparisons of two resident words create no nonlinear term.

The result in either case is a rank-δD linear filter L of the active product, realized as a coefficientwise rational-parameter limit of bilinear maps of ordinary rank O(W). In particular arbitrarily many finite free comparisons do not evade the arithmetic-only bound.

## 4. Scalarize distributed tests without enlarging epoch ports

The DH vector jet above may have too many local readouts per memory epoch. Treating every test as an independent outgoing fast-memory port would be invalid. Instead choose at most D component indices j whose DH rows span its generic rank at Z₀. At regular t, during the same fixed path, evaluate the scalar

    Φ_t = (1/2) Σ_(selected j) (H_{π,t,j} − H_π(B₀,U₀,Z₀)_j)^2,

where H_{π,t,j} means the scaled test difference or scaled final output above. Each summand is evaluated when its corresponding test is made or its output value is available for writing. Keep one running scalar and O(1) temporary real words. Scaling factors in t and the center values are formal constants for this fixed regular t; no actual numerical algorithm is being asserted. None of the added work requires retaining earlier test values or rereading emitted outputs. It adds at most D nonlinear squares in total and no external transfers after enlarging fast space by an absolute constant. Its limiting Hessian in Z at Z₀ is exactly

    Hess_Z Φ = (DH_selected)^T DH_selected,

of rank at least δD over R. The center is fixed independently of the direction variables; the terms (H_j−center_j) Hess H_j vanish at the base. This reduces the first rank alternative to a scalar Hessian of the same rank fraction. When the original Hessian alternative holds use simply the scalar λ·H_{π,t}, likewise accumulated at test and output events with O(1) extra temporary words and only linear added work.

Now partition the frozen original path after every M word transfers. Allow the auxiliary scalar register and scratch inside each epoch; incoming/outgoing primal port counts are still O(M). Form the abstract forward epoch maps and reverse cotangent epoch maps of this scalar objective over the real coefficient field at regular t. A reverse epoch receives its forward incoming primal ports and the aggregated adjoint on its outgoing primal ports. Recompute its local primal steps and apply standard reverse differentiation of its own map; ports remain O(M), nonlinear arithmetic is O(w_j+s_j), where w_j is original local nonlinear arithmetic and s_j the number of selected squares in that epoch (zero in the Hessian-only alternative). Linear adjoint fanout and aggregation is outside the epochs. There are at most twice as many epochs, up to constants. This is an abstract tensor cover, NOT a claim about a physically legal reverse schedule with O(M) live words.

Take xy mixed coefficients of this abstract reverse network and finally pair the output A gradient with the w input-direction map t² W'S. Each epoch's fresh mixed terms factor through O(M)-dimensional incoming x/y first-form banks, outgoing mixed dimension O(M), and have rank O(w_j+s_j). Derivative computation at regular nonzero t is ordinary rational circuit differentiation. The limiting filtered MM is Hess_Z Φ·(X'_tail Y'_tail) or Hess_Z(λ·H_π)·(X'_tail Y'_tail), as appropriate. Total local rank O(W+D); no port bound grows with the number of comparisons. This is the new memory-safe scalarization.

## 5. Recover exact tensors and numerical consequences

For any such fixed L of rank ≥δD, conjugate its kernel by independent signed row and column permutations of the active product coordinates. The average orthogonal kernel projection after these conjugations is exactly (dim ker L)/D times the identity: signs remove off-diagonals and permutations uniformize the diagonal. Some conjugation shrinks the dimension of any current common kernel by factor at most 1−δ (intersection dimension is bounded by the trace of the product of orthogonal projections). O_ε(log(2D)) rotations kill the common kernel. Stack the filtered MM tensors with corresponding input permutations, and apply a fixed linear left inverse. No rotation is computed by the original algorithm. The stack has coefficientwise rational t→0 limit exactly the active ordinary MM tensor. All rank and epoch budgets multiply by only O_ε(log(2D)).

For completeness the exact spectral transfer never assumes Euclidean continuity of a spectral functional: clear common rational t denominators, cancel leading powers, normalize the remaining polynomial family's constant coefficient to the exact target. Tensor-power the polynomial family h times. Its constant coefficient is the h-th tensor power of the exact target, a linear combination of O(h) regular evaluations by polynomial interpolation for this fixed-size family. Each regular evaluation has a cover by the h-th power of the same direct-sum local sources, with identical declared mode/rank caps. All identities and rank witnesses use finitely many real scalars satisfying polynomial equations. Generate a finite-type integer subring including the finitely required inverse constants, and reduce these literal tensor identities at a maximal ideal with finite residue field. The target is integral; nothing reduces the real branching tests or original approximate values. Apply the exact all-finite-field contact-price bounds, then take h-th roots to remove the polynomial interpolation factor. This is the exact mechanism in the earlier formal joint proof linked above. Algebraic rank and the numerical lower statements are separated.

The single-epoch transfer yields exact-work rank budget O_ε(W log(2D)), so output flattening alone implies D=O_ε(W log(2D)). In the cache transfer the additional D squares therefore cost only a logarithmic factor in the original arithmetic budget. The equal-arm contact price of a source of side O(M) is O(M^(9/8)). Stack O_ε(log n)(Q/M+1) epochs for square, obtaining the stated Q lower up to subtractive O(M). The compulsory input read floor absorbs that term when needed: even before stacking, rank-δD output filter gives at least δm k' left-input flattening rank. Indeed the kernel consists of X whose columns lie in the common subspace {u: L(uvᵀ)=0 for all v}; rank L≤l(m−dim common subspace). The raw x direction depends only on original A coordinates, and reverse differentiation and branches on the fixed path cannot invent unread coordinates. This flattening rank lower survives coefficient limits. The selected path thus read Ω_ε(mk') original entries; m≥l and k≥2l make this the largest pair exponent, covering compulsory traffic. For rectangles the exact phase-profile inequalities apply to the same mode/rank/epoch budgets, and logarithmic factors disappear from exponents.

The MSE formulation with uniform relative mean-squared error <1 implies fixed positive success at a slightly larger relative tolerance by Markov. If arithmetic, comparisons, and transfers are charged in worst-case expected costs uniformly over inputs, truncate at fixed constant multiples of their caps and retain constant success by a Markov union bound; the resulting finite paths have the claimed caps. If comparisons are free but unbounded in input-dependent number, truncation requires a separate finite-tree hypothesis. Arbitrarily unbounded loops refining scale can escape stabilization and are NOT covered.

## 6. Prior gate, distinction and exact controls

The prior fixed straight-line rational test is credited in §1. The direct equal-scope relative-output approximation primary [Uffenheimer–Weinstein, arXiv:2602.04386v1](https://arxiv.org/abs/2602.04386v1) gives a bias/variance/work curve, while [Dumitriu et al., arXiv:2610.13905v2, revised Dec21](https://arxiv.org/abs/2610.13905v2) concerns arbitrary-precision approximate bilinear algorithms and exactification. Neither establishes the adaptive all-cancellation lower above. [Ullrich, arXiv:2610.33781v1](https://arxiv.org/abs/2610.33781v1) proves the logarithmic adaptive continuous-measurement Borsuk–Ulam threshold; it is a useful warning that simple dimension counting of adaptive scalar values is false. Here the extra gradient coordinates give entire affine fibers and branch saturation, rather than a topological assertion about arbitrary continuous measurements. Fresh Dec24 searches of arXiv, GitHub, and 2025–26 preprints on algebraic computation trees, comparative arithmetic complexity, and output-relative MM found no matched adaptive transfer theorem.

Bounded cancellation is deliberately NOT assumed. For a bounded cancellation promise, deterministic comparisons can do finite-grid packing in an unrestricted exact-real word; the previous rational randomized bounded-cancellation construction also remains possible. Neither would contradict the present theorem, which relies on fidelity arbitrarily close to singular zero product. This is not a finite-word practical lower.

The new replay checks exact sign-path stabilization of differently ordered test functions on genuine affine raw probes, exact mixed x/y/w coefficients of their limits, centered-square scalarization, and literal full-affine-plane invariance of all test values and gradients. It does not empirically test the Gaussian or asymptotic spectral theorems. 
