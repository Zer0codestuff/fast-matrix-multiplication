# Minimum tensor catalyst size for seven fixed formats

Private mathematical review, 19 December 2026. Target [proof](../../astra-research/branches/ultra-five-divisor-packing/CATALYST-EXPONENTIAL.md), SHA-256 `4ab591251f954b1346a86df1031ce08670a513a4da66b729157a61bb29816cf9`. See also the [source comparison](astra-five-literature.md). The later [polynomial generalization](../../astra-research/branches/ultra-five-divisor-packing/CATALYST-POLYNOMIAL.md) is outside the verdict.

**Verdict.** I found no fatal gap in the stated leading constant. The proof below isolates the required restriction lemma, derives the lower bound without the flag or algebra lifting results, and improves the finite estimate. The improvement is a separate deduction in this review. Neither priority nor peer review is established.

## Scope of the claim

Use independent direct sums, ordinary three-way tensor product with corresponding legs grouped, arbitrary linear maps on the three legs, a nonzero finite catalyst returned as exactly the same tensor, and no free permutation of legs. For the strongest obstruction take Zariski closure of restrictions over an algebraic closure, including in positive characteristic. This covers formal degenerations and ordinary limits when meaningful. Approximate return, a changing catalyst along a limit, correlated output and unrestricted circuits are outside the claim.

Write U,V for the dimensions of the two concise outside spaces of the catalyst. Put θ = arccos(1−1/(2m)), L = ceil(π/θ)−1. For the seven formats and multiplicities in the source, this review obtains

    2^(L−2) + 2 ≤ max(U,V) ≤ largest mode of that catalyst.

The upper construction supplies a possibly different catalyst of largest mode at most (D+1)(4096m²+1)2^D with D = π√m + O(1). The asymptotic squeeze applies separately to the exact and border minima, for either size convention. It gives the same leading term, without asserting equality of the four finite minima.

## 1. Can an arbitrary tensor evade the profile obstruction?

Trim unused outside variables. The original tensor and its concise version restrict to one another by inclusion and projection, so composing these maps on the two ends of a degeneration preserves feasibility. Trimming cannot increase the dimension. A zero catalyst would invalidate the result and must be excluded.

Regard the middle slices as arrows E from a U-dimensional space to a V-dimensional space, after dualizing the first leg. For t>0 put

    F(t) = max_X (t dim X − dim E(X)),

where E(X) is the span of all images. The finite upper envelope starts at zero with slope zero (no common kernel) and ends at Ut−V (full image span). At each genuine corner the maximizing line changes from (a,b) to (a+u,b+v). Then u,v are positive integers and the corner is v/u. Consequently

    F(t) = Σ_h v_h (t r_h − 1)_+,   r_h = u_h/v_h,
    Σ_h u_h = U,    Σ_h v_h = V.

This argument only uses changes of slopes and intercepts. No semisimplicity, simultaneous diagonalization, or splitting of the catalyst tensor is required.

For a packet MM(1,b,c) times this tensor, the arrows are all c by b blocks of independent E arrows. For any input subspace take X to be the span of all its b coordinate projections. Its dimension before projection is at most b dim X. Its image span is exactly c copies of E(X), by independent block choices. The bound is attained by b copies of X. The profile therefore equals c F(tb/c). Likewise for a direct sum, project a candidate subspace to the summands. The dimension is at most the sum of projection dimensions and the images split independently. Direct sums of the separate maximizers attain equality. This rules out a gain from entangled input subspaces in the profile calculation.

For fixed dimensions x,y the condition that some subspaces of dimensions x,y satisfy E(X) ⊆ Y is closed. The incidence condition is closed and the two Grassmannians are projective. Invertible outside maps transport such a pair and middle compression only removes constraints. Outside saturation makes the outside maps square. Invertible choices are dense over the algebraic closure, so the closed condition persists through singular maps and the whole border closure. Thus F_target ≥ F_source for each t. This also fixes the direction of the inequality. No assumption of density of rational points over a finite field is needed.

## 2. Signs, offsets and support

The two outside totals are 400m and 100m. The middle totals are 6400m and 1280m−64. Define the signed hinge directly from the seven rows, taking target minus source,

    h(z) = Σ_rows signed_count · (b − z c)_+.

Saturation kills both tails. At z=4^k the only nonzero values are

    h(1)=24m,   h(4)=−48(2m−1),   h(16)=96m.

In particular the uncatalyzed obstruction at 4 works even when m=1 and a crude span estimate is vacuous. Dividing the profile inequality by t and setting z=1/t gives

    Ψ(z) = Σ_h v_h r_h h(z/r_h) ≥ 0   for every z>0.

Here the h on the right is the base hinge, with the subscript indexing catalyst atoms. For a common rescaling of all ratios by a>0, the new function is a Ψ(z/a). This observation is about a necessary inequality only. The rescaled measure need not encode a tensor.

**Finite improvement.** Take a=1/min r_h. The rescaled ratios now range from 1 to R=max r_h/min r_h. At any grid threshold z=4^k, a single contribution as a function of its rescaled ratio s is a sum of pieces (b s−c z)_+. All kinks are grid points. Linear interpolation onto the bracketing powers of four therefore preserves every grid test, with no negative weights. Keep an atom on the grid intact. The rounded masses c_j are supported in [0,J] for J=ceil(log₄ R), and c_0>0.

With K(x)=Σ c_j 4^j x^j, the grid tests are precisely the coefficients of 24 G_m(2x) K(x). The factor 4^j is essential. Substitute x=y/2. For w_j=2^j c_j the coefficient at j+1 gives

    w_(j−1) + w_(j+1) ≥ (2−1/m) w_j.

On a maximal positive run of length s the two missing neighbors are zero. Taking the scalar product with the positive path eigenvector gives 2 cos(π/(s+1)) ≥ 2−1/m, hence s≥L. Gaps cannot help. Equivalently a nonzero polynomial with nonnegative coefficients vanishing at exp(iθ) must have degree at least ceil(π/θ), by the open semicircle test. This second check gives J+2≥ceil(π/θ) directly.

Thus J≥L−1 and **R>4^(L−2)**, including when log₄ R is an integer. Since L≥2 there are at least two distinct atoms. The atom giving the largest ratio uses at most U−1 units of numerator and the atom giving the smallest ratio at most V−1 units of denominator. Each opposite coordinate is at least one. Hence

    (max(U,V)−1)² ≥ (U−1)(V−1) ≥ R > 4^(L−2).

Integrality gives the claimed +2. At m=100, L=31 gives 536,870,914, versus 268,435,456 in the original estimate. At m=1 the outside minimum is exactly 3, attained by the two packets of widths (1,2) and (2,1). Their middle dimension is 4. This does not settle the all-mode minimum by itself.

## 3. Can the upper construction implement independent outputs?

Use a fresh symbol P for the integer multiplier, distinct from the rounded measure above. Let X=G_m P. The inequalities 0≤X≤AP follow from positivity of G_m P and A−G_m coefficientwise. At each combined index q, split X_q blocks and retain the rest. The slot inventory is

    5(AP−X) + 2(x⁻¹+x)X = BP.

For 0≤q≤D+2, b=8·2^q and c=8·2^(D−q) are even, including the endpoints. Each split uses two (b/2,2c) and two (2b,c/2) blocks with total outside widths 5b,5c. Retained blocks take five (b,c) slots. Bijections of slots to separately labelled target and catalyst packet copies exist by the inventory. On the outside legs relabel the disjoint coordinate intervals. On the middle leg retain only rectangles pairing intervals of the same slot and map every other coordinate to zero. Every desired monomial occurs once, and no mixed monomial remains. These maps use only 0 and 1 and require no division over the coefficient field. The positive integer counts are multiplicities, never field scalars.

For clarity choose N=2 ceil((π√m+4)/2) in the existence proof. Then N≤16√m outright. The executable instead uses an upper approximation below 22/7 and ceil(√m), also sufficient. Merely specifying an asymptotic approximation error without a small-m constant would not by itself imply the stated numerical cap. The eigenvalue gap is at least 4/(mN) and the minimum sine at least 2/N. Scaling by 4096m² gives slack at least 128. Rounding each entry with error ≤1 loses less than 4 in the normalized recurrence. The two exterior coefficients are positive separately. With D=N−2 the middle dimension is 2^D Σ P_j, which dominates both outside dimensions. As θ=1/√m+O(m^(−3/2)), the two bounds imply the advertised logarithmic error. In m this is stretched exponential, superpolynomial and subexponential.

## 4. Checks and limits of evidence

From the [source directory](../../astra-research/branches/ultra-five-divisor-packing/), `python3 -B run_exponential.py` reproduced all 35 certificates and `shasum -a 256 -c EXPONENTIAL-CHECKPOINT.sha256` matched all 162 entries. The script explicitly labels tensor monomials for m=1,2. Larger runs use compressed counts. Its JSON reports outside dimensions only. For an all-mode comparison also compute the middle formula above.

Independent arithmetic checks used the seven raw rows, direct hinge evaluation at k=−2 through 5, and the integer recurrence a₀=1, a₁=2m−1, a_j=(2m−1)a_(j−1)−m²a_(j−2). The first nonpositive index is L. It matched all ten recorded values from 1 to 10,000. For each of those m, I checked every ordered pair of distinct increasing ratios with numerator and denominator in 1 through 8 against the new endpoint implication, 19,680 checks in total.

As an additional falsification test, enumerate sequences of positive integer pairs (u,v) with strictly increasing u/v and both coordinate sums at most the cap. Equal ratios combine by adding pairs. At each product breakpoint z=b u/(c v) evaluate the signed sum of (b u−z c v)_+ across all rows and pairs. Between breakpoints it is affine. Of 12 candidate profiles for (m,cap)=(1,3), only ((1,2),(2,1)) passed. None of 876 for (2,8) or 3,958 for (3,10) passed. This checks a necessary condition. It cannot certify a construction for a surviving profile.

**Editorial priorities.** State the fixed-catalyst convention, include the short incidence proof and the uncatalyzed negative hinge, distinguish the two multipliers, and report the middle dimension. The finite strengthening can be checked separately. No dependency on the general catalyst replacement theorem or the newer polynomial family is necessary.
