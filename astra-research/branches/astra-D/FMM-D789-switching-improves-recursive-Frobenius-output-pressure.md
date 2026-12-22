# D789 — A recursive seven-product scheme with Frobenius-weighted output pressure below 4.475750 per level

**Result.** There is an explicit nonstationary recursive ordinary matrix multiplication scheme for sizes 2ᴸ, over rational scalar coefficients, using exactly 7ᴸ scalar products. Its expanded-tape Frobenius-weighted output growth is ≤`4 μ^L`, where **μ<4.475750**. Every node has the same physical rank-seven seed up to row/column permutations; only the child orientation varies. In the same coefficient proxy the historical type of Strassen switching has optimal exponent base `2+2√2≈4.82843` if its seed is kept fixed. Within the five printed DPS 2025 seeds with no additional real rotations, the best certified base from this *column-norm switching rule* is `4.647542485937…`, not 5.96; D789 improves that by >3.69%. The base μ is a certified **upper bound** on the long-depth pressure for the exhibited recursion, not a global optimum, computational exponent, or arithmetic speedup.

Define `Γ₂(D)=max_q Σ_t ||A_t||_F ||B_t||_F |C_t[q]|`, for expanded bilinear formulas, with C in cyclic order. This is the same scalar coefficient objective as D787 at a single level, and the same output-to-Frobenius input growth component as [DPS arXiv:2506.19405v1, Table 1 `(p,q)=(∞,2)`](https://arxiv.org/html/2506.19405v1). Our result concerns high depth. The better switching example is actually worse than D787 at depth one; the tradeoff is genuine, not contradictory.

## 1. Four-state transfer proof

Index quadrants by x∈F₂², with high bit the row of cyclic C (ordinary output column), low bit its column (ordinary output row). Let a base formula have nonnegative array `b[x,t]=||A_t||_F||B_t||_F |C_t[x]|`. In state g∈F₂² use the physically permuted base formula that shifts the output quadrants by g; the corresponding input A row and B column permutations preserve the tensor and leave input norms unchanged. At its term t, recurse in state `g+h_t`, where h_t∈F₂² is assigned once per product. At depth zero use the exact scalar multiplication. Every node therefore computes a plain ordinary matrix product on its two operand blocks, independent of the chosen state.

For an output word `x₁ … x_L`, the total expanded coefficient weight, from starting state g, is exactly the g-th coordinate of
```
M_{x₁} … M_{x_L} 1,
  M_x[g,g'] = Σ_{t:g'=g+h_t} b[x+g,t].
```
To justify the equality, each scalar leaf belongs to a unique term-index path and its left, right and output coefficient tensors are Kronecker products of the chosen matrices on that path (row and column bits in their physical order). Frobenius norms are multiplicative and entry absolute values multiply, so its contribution is the product of those b's. Summing over all leaves yields the transfer; no canceling coefficients or random errors are assumed.

For every x and column g', the column sum of M_x is `Σ_t b[x+g'+h_t,t]`. Thus all M_x have the same maximum column sum μ, obtained by independently shifting the term columns of b by h_t and then maximizing once. For nonnegative matrices the induced ℓ₁ norm is exactly this maximum column sum; the product is at most μᴸ. A single row sum is at most the sum of all four column sums of that product, giving `Γ₂≤4μ^L`. This is why the relevant max is the **shifted column-sum maximum**, not the stationary output maximum, nor a change that would independently permute a seed's physical output coefficients and generally break the tensor.

## 2. Explicit rational seed, exact certificate, controls

On the standard Strassen factor table in the replay, put
```
H(y) = [[1,1/2],[0,y]],
(G₀,G₁,G₂)=(H(y),H(z),H(y)),
A↦G₀ A G₁⁻¹, B↦G₁ B G₂⁻¹, C↦G₂ C G₀⁻¹;
(h₀,…,h₆)=(0,2,3,1,0,1,2), via XOR on cyclic quadrant labels.
```
The simple `(y,z)=(10/9,13/14)` gives μ<4.476064. The sharper `(887/798,89/96)` gives all four shifted sums approximately `[4.4757470411794,4.4757493789517,4.4757493789517,4.4757470411794]`, certified strictly below 4.475750 using rational endpoints for each square root. In the simple case I fully regenerated the product trees for all four states at both depths one and two, checking all 16,640 Brent coefficients, and checked all output words through depth six against the norm bound. The sharper case verifies the four depth-one maps and exact shift bounds; the same proven recurrence applies.

For raw Strassen, with the same Frobenius input weights, each original diagonal output mass is 4+2√2, the others 2√2. The mean is 2+2√2, and the classic type of nonstationary switching balances it exactly: in the printed cyclic ordering `(0,0,1,1,0,1,1)` gives that exact column norm. This rate cannot be improved without changing the rank-seven seed if only applying row/column permutations, since the total alphabet mean is always 2+2√2, then inductively the same mean power lower-bounds the max. For the five printed 2506 DPS seeds (98,101–104), incl. all three choices of output, I evaluated all 4⁶ normalized child-shift profiles for each, fixing h₀=0 without loss by a global translation. All 61,440 scores are checked by rational interval sums, with best `μ≈4.6475424859374`, Eq. (101). This does **not** minimize the joint spectral radius for those arbitrary switches; the score is the same easy-to-certify column norm used for D789. It also does not optimize general continuous regauging of the seed.

Prior distinctions: [D'Alberto 2014](https://doi.org/10.4236/alamt.2014.41002) already introduces nonuniform Strassen schedules to improve accuracy, and [Numaro 2026](https://numaro.tech/research/strassen-stability-2026/) analyzes the classical entrywise l¹ weighted switching rule, with best asymptotic base 8 for that **different** objective. D789 does not claim that switching or nonstationary recursion is new, nor that 4.475750 beats an l¹ value 8; it is an explicit rational Frobenius-input coefficient certificate and a matched improvement in that proxy. As the input/leaf model differs, this is also not a claim about Xie et al.'s expected-error Φ. No lower arithmetic count is claimed; swapping orientations need not consume a scalar multiply, but the seed's nonunit scales cost work.

## 3. Class-wide lower on the recursive Frobenius proxy, independent of switching

For any real ordinary rank-seven base seed, define its mean output mass `m(D)=Σ_t ||A_t||_F||B_t||_F||C_t||_{ent,1}/4`. Using the de Groote six-rank-one incidence in D786, prove `m(D)≥1+2^(5/3)≈4.1748`, as follows. In a triangle of vectors x,y,x−y normalized by absolute determinant, the product of the three Euclidean norms is ≥τ₂=(2/√3)^(3/2), by D786. The product of entrywise l¹ vector norms is ≥τ₁=2 (the related [Numaro l¹ proof](https://numaro.tech/research/strassen-stability-2026/)): slide one vertex parallel to a fixed side; on each piece the two varying factors either both move in the same direction, so the positive product is monotone, or move in opposite directions, so it is concave. The minimum over the slide is achieved at a breakpoint where a side is horizontal or vertical (include flat pieces; the product grows at infinity). With the fixed/now axial side (a,0), other vertex (u,v), the product is ≥`|a v| (|a|+|v|)≥2|a v|^(3/2)`.

The full-rank atom contributes at least 4 to the numerator (two Frobenius norms give √2 factors, output-entry l¹ gives 2, and determinants telescope). The latter matrix norm bound follows from `|det M|≤|ad|+|bc|≤((|a|+|b|+|c|+|d|)/2)^2`. For the six rank-one atoms, each physical axis has its three primal vectors twice and the rotated duals twice, as in D786. The internal physical axis has two Euclidean norm roles, giving triangle constant τ₂; each of the other axes has one Euclidean and one l¹ role, giving at least `√(τ₁τ₂)` by multiplication. J preserves both norms. The product of the six atom contributions is thus at least `[τ₂² τ₁]^4`; AM–GM gives six times its sixth root. The expression `(4+6[τ₂²τ₁]^(2/3))/4` simplifies to `1+2^(5/3)`.

Every depth L complete recursive tree of real rank-seven seeds satisfies `Γ₂≥(1+2^(5/3))^L` in the same positive tape-mass proxy. Induct on the mean over the 4ᴸ output words, by averaging the positive leaf sum and bounding the mean of every child separately, before multiplying by its nonnegative parent output weight. This does not claim a lower on actual floating-point error, or on arbitrary full 2ᴸ algorithms that are not such a recursion, or a tight lower on this recursion class.

## 4. Direct-rounding reading, with explicit model scope

Under the usual relative rounding model, no underflow/overflow, use direct weighted sums of at most four operands for each input form and of at most seven products for each output form. Coefficients may be precomputed with one relative rounding per local coefficient. Because block structure gives each raw input-coordinate to a fixed scalar leaf at most one path, and each leaf to a fixed final output coordinate at most one path, expanding the executed direct program with the actual per-operation errors multiplies each path coefficient by products of factors `1+δ`: at most `24L+1` factors per scalar leaf contribution (input path adds/scales on each side, one scalar product, and output path; 24 is conservative counting storage rounding). Thus the absolute forward error in max entry is bounded by
```
[(1+u)^(24L+1)−1] Γ₂(expanded) ||A||_F ||B||_F
 < 4[(1+u)^(24L+1)−1] μ^L ||A||_F ||B||_F .
```
Termwise use Cauchy–Schwarz on the coefficient magnitudes. This claim does not apply to a different factor-sharing schedule with cancellations of multiple paths for one leaf coefficient. It is an upper bound under the stated model, not an observed-error comparison or guaranteed advantage at small depths.

Local replays: `verify_D789_switched_frobenius_pressure.py` SHA `1c364637a3697747b73177f5fadcb408461151a34c45e64845fc9df85c6d4837`, JSON `7e26e465b9eb99b0314726a3653a2774d4131b4fb1cb8e3201c59a83db8129ac`; `verify_D789_switched_sharp_and_matched_priors.py` SHA `3b381087cc8f4c0bb67cf19d6c23614bc0ddd5b1d506694f7956cd64f92f7cbe`, JSON `f74f4b3ddbc059b4c24f558951fc349e25a6aa69514d78a7deca0f361310dca7`.
