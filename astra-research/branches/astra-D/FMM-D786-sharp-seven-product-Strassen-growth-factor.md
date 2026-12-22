# D786 — Exact global Frobenius growth factor of all seven-product 2×2 algorithms

**Theorem.** For any exact seven-product algorithm `T₂=Σᵢ Aᵢ⊗Bᵢ⊗Cᵢ`, using physical 2×2 coefficient matrices in cyclic trace order over R or C, define
```
Λ_p = Σᵢ ||Aᵢ||_{S_p} ||Bᵢ||_{S_p} ||Cᵢ||_{S_p},   1 ≤ p ≤ ∞.
```
The exact global minimum is **`2^(3/p)+16/√3`** (use 2^(3/∞)=1). In particular `Λ₂ = γ₂,₁` of Dumas–Pernet–Sedoglavic: the best possible Frobenius growth factor with seven scalar multiplications is **`2√2+16/√3 ≈ 12.06603143`**, not just the value on the common-gauge suborbit. A single formula over Q(√3) minimizes all of these norms. Over a real subfield K, the infimum is the same and is attained iff √3 belongs to K. Over dyadic factors it is an unattained infimum; over integer factors the exact minimum instead is **`2^(3/p)+12`**.

## 1. Scope and precise comparison to primary prior art

[De Groote, TCS 1978, DOI 10.1016/0304-3975(78)90045-2](https://www.sciencedirect.com/science/article/pii/0304397578900452): a seven-term tensor decomposition of 2×2 matrix multiplication consists, after term permutation and rescaling each factor with total scalar one, of a simultaneous physical isotropy of Strassen's formula. In cyclic trace notation the gauges are
```
A ↦ G₀ A G₁⁻¹,  B ↦ G₁ B G₂⁻¹,  C ↦ G₂ C G₀⁻¹,
```
plus possible mode permutations with transposes; these and within-term scalings preserve our objective. See also [Dumas–Pernet–Sedoglavic, arXiv:2402.05630v2](https://arxiv.org/html/2402.05630v2), Lemma 6, Theorem 7. We use de Groote over R/C, not a rational-orbit descent theorem.

In Dumas–Pernet–Sedoglavic §4, Eq. (31) uses the Euclidean norms of each reshaped factor's vectorization, hence equals `Λ₂`. Section 4 explicitly distinguishes its restricted common-gauge optimum from a full six-coordinate gauge optimization; their upper witness is Eq. (36). Section 5, Corollary 18 reports a lower bound of approximately 11.755 (the proof below does not depend on it). The novelty claimed here relative to that primary paper is the short global lower bound **over the entire ordinary rank-seven orbit**, not the construction attaining the value. Their separate matrix-level Frobenius product of the three whole factor tables and their final output-coordinate growth factor `γ₂,₁,∞` are different; this note does not claim optimality for either that output-specific bound or observed floating-point errors, nor fewer multiplications. Initial searches for the exact global `γ₂,₁` optimum found their restricted proof and upper/lower gap, no later primary proof; broader priority is not asserted.

## 2. Strassen's physical rank-one incidence

In standard cyclic trace convention the full-rank atom is `I⊗I⊗I`. The other six have rank-one matrices in all three modes. Write their physical matrices as u vᵀ with integer vectors of entries 0, ±1. The incoming v and outgoing u at each of the three physical axes (not the whole 4D tensor legs) have this multiset incidence, up to sign:
```
outgoing vectors u: e₁, e₂, e₁−e₂, each exactly twice;
incoming vectors v: J e₁, J e₂, J(e₁−e₂), each twice,
J = [[0,−1],[1,0]].
```
For a reproducible extraction, the factor rows are in the standalone replay `audit_D786_strassen_sharp_schatten.py`, with W transposed into cyclic trace order. Signed rank-one splits there are literal and do not involve scale factors other than ±1. Another convention for Strassen can replace the triple by an isomorphic one; it is enough to use this one representative.

For a real or complex 2×2 invertible G, algebraically `G^(-T)J = JG/det G`, even when factor vectors are complex. Ordinary transpose here is required for the bilinear factorization. The norm calculation uses the Hermitian norm in the complex case; J is unitary. If `q₁,…,q₆` denote their six products of physical factor norms after gauges, rank one gives the same numbers for every Schatten p. By grouping the 36 vector norms by physical axis,
```
∏_{i=1}^6 qᵢ = ∏_{j=0}^2
 ( ||Gⱼe₁|| ||Gⱼe₂|| ||Gⱼ(e₁−e₂)|| )⁴ / |det Gⱼ|⁶.
```
Each of the three outgoing vectors occurs twice and each rotated dual once per occurrence, giving exactly exponent 4; there are six dual vectors per axis, giving exponent 6 in the denominator.

## 3. Global geometric bound; attainment and equality

Put x=Ge₁,y=Ge₂. In the underlying real Euclidean plane spanned by x,y (even for complex vectors), the triangle 0,x,y has sides a=||x||, b=||y||, c=||x−y|| and area `D=(||x||²||y||²−Re(x*y)²)^(1/2)/2 ≥ |det G|/2`. In C the difference is Im(x*y)² inside the squared area determinant; in R it is equality. For any ordinary triangle of area D and circumradius R,
```
abc = 4 D R,    D = 2 R² sin A sin B sin C ≤ (3√3/4)R².
```
The second inequality follows by strict concavity of log sin on (0,π) and A+B+C=π. Hence `abc ≥ (2/√3)^(3/2)|det G|^(3/2)`, with equality exactly for an equilateral triangle in a Hermitian-real plane (for complex G, x*y real). Substitution into the product identity, then AM–GM on *only the six* rank-one atoms, gives `Σqᵢ ≥ 6(2/√3)^3 =16/√3`. In particular AM–GM is not applied mixing the special atom with the six.

For the special atom, the physical matrices, up to within-atom scalings, are `G₀G₁⁻¹,G₁G₂⁻¹,G₂G₀⁻¹`. For singular values s₁,s₂ of any 2×2 matrix, `||M||_{S_p}≥2^(1/p)√|det M|` by AM–GM, also for p=∞. The determinants telescope, giving at least `2^(3/p)`. This plus the six-atom bound is global; no hypothesis that any two of the three gauges coincide was used.

Take all three gauges equal to
```
P = [[1,1/2],[0,√3/2]].
```
Then ||Pe₁||=||Pe₂||=||P(e₁−e₂)||=1; each dual vector norm is 2/√3, so all six qᵢ attain `(2/√3)^3`. The special atom remains identity. Equality in the bound implies each of the three transformed triangles equilateral and (in C) the corresponding inner product real; conversely this condition implies `Gⱼ*Gⱼ=sⱼ² [[1,1/2],[1/2,1]]` so all special factors are scalar times unitary and all six qᵢ equal. This describes the equality chart up to the stated trivial orbit actions. No degeneration or restriction to local minima is needed.

## 4. Subfield attainment and integer discrepancy

In any real field K, equality forces a pair of column rays in the actual rank-one physical coefficient matrices to meet at an acute angle of 60 degrees projectively. Choosing actual nonzero K-vectors u,v in these two rays gives `|det(u,v)/(u·v)|=√3`. Thus √3∈K, regardless of whether the orbit gauges themselves descend to K. The displayed witness proves the converse. Rational coefficients are dense by approximating P and inverting rationally; alternatively the determinant-one normalization of P is a product of elementary upper/lower shears (and can be approximated by a sequence with each shear coefficient dyadic). Dyadic shear inverses are dyadic and preserve the exact tensor, so this gives the same infimum in the dyadic ring. It cannot reach equality because √3 is not rational.

For integer matrices, each nonzero rank-one integer matrix is an integer nonzero scalar times the outer product of its two primitive integer vectors: the product of those vectors is primitive by the gcd property, so the scalar must be integral. At each physical axis the three outgoing primitive integer directions and the three incoming dual directions are literal J-rotations of one another projectively, by the isotropy equation; J preserves primitivity. Among three distinct primitive directions in Z² at least one has norm ≥√2 (there are only two axial unit directions), and all three have norm ≥1. Grouping the 36 vector norms again, the product of the six qᵢ is therefore ≥`(√2)^(4·3)=64`. It follows that `Σqᵢ≥12`. The upper is the original integer Strassen formula with all six qᵢ=2 and the identity atom. This argument concerns *displayed integer matrix factors*; no claim about integer arithmetic circuits using exact divisions.

## Replay and falsification guards

Python exact arithmetic in Q(√3), not an optimization guess: 448 complete coefficient checks across the original witness, the equilateral witness, a deliberately asymmetric gauge, and four successively finer dyadic gauges. Each of the 18 physical factor Grams in the six rank-one atoms of the equilateral formula has squared Frobenius norm 4/3; the identity atom is handled separately, not conflated with rank one. The script re-extracts all three vector histograms including J-duality. SHA-256 script `608f206d61023865066f4041ec4c97011de3bcfd213d1684ab2bc871f4ae2d7c`; JSON `18348d8ac3c1680e958cb34275436ad95d96f5da40bb1849dfd80f805147bc1a`. The analytic lower proof applies to all seven-term tapes; tests confirm the incidence and witness only. This is a sharp stability-proxy theorem at fixed rank, not a lower bound on algorithmic rank or observed rounding error. It does not apply to eight or more products (the conventional eight atoms have Frobenius growth 8).
