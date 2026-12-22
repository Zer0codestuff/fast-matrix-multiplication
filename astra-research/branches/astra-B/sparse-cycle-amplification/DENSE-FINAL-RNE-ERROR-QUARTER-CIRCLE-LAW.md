# A quarter-circle law and sharp spectral edge for deterministic final rounding errors

Local B result from actual stored-data lattice phases. For homogeneous positive dense products, the matrix of **actual deterministic p-bit final RNE errors** has a quarter-circle singular-value law and the same sharp spectral edge as independent uniform ulp noise, in a stated pre-crossover regime. The entries are not assumed independent; adjacent outputs share inputs. The proof uses dimension-free small Fourier bias plus only O(log n)-order trace moments, not full-dimensional joint phase uniformity (which would contradict support-size limitations in some regimes). Exact accumulation is assumed; this is not a bound for internally rounded FMM algorithms, a new rank, or hardware timing.

## 1. Statement

Use an n×w by w×n positive dot product with (X_{i,l},Y_{l,j}) iid integer uniforms in [H,2H), H=2^(p−1), common binary product scale fixed to H^−2. Let
```
   Wᵢⱼ=Σ_l Xᵢl Y_lⱼ,      Z=W/H²,
   μ = w E[XY]/H²,         j=floor(log₂μ),
   Δ=2^j/H,                D=H² Δ=H2^j,
   R=(RN_p(Z)−Z)/Δ,         σ_D²=(D²+2)/(12D²).
```
Assume H→∞, the mean has distance ≥γw from both its binade boundaries for fixed γ>0, and, for (L=log(2+n)+loglog(4+D)),
```
            Ψ := min(w,H²/w)  ≫  L² .
```
This holds for conventional w=n on any mean-interior subsequence with (H≫√n,log n), e.g. n powers of two and appropriate p=Θ(log n). Then as n→∞:
```
   empirical singular values of R/(σ_D√n) → quarter-circle on [0,2] in probability,
   ||RN_p(Z)−Z||₂ / (Δ√n) → 1/√3 in probability.
```
Quarter-circle density is (sqrt{4-x²}/π) on [0,2]. Binary common rescaling changes Δ and the error together, not normalized conclusions. No assertion for binade crossings with nonvanishing probability, powers of w in the crossover, or arbitrary exponent layouts.

## 2. Dimension-free small bias of the exact integer residue field

Consider the **fixed-binade surrogate** (widetilde R_{ij}=q_D(W_{ij})), where q_D rounds the integer numerator to nearest multiple of D, ties-even on the grid, and reports normalized residual. Uniform modulo 2D reference phases induce a symmetric variable U_D with mean zero, bound |U_D|≤1/2, and variance σ_D²≥1/12 (exact table in 508f9eea… §2). Its periodic Fourier coefficients have ℓ¹ norm ≤C ln(2D), by discrete summation by parts using bounded cyclic total variation. The full phase group is ( (mathbb Z/(2D))^{n²}), but we need only character bias.

For any nonzero group character, pick a single nonzero frequency (θ= k/(2D)) at output (i,j), lifted to [−1/2,1/2]. In one lane, condition on every mantissa except X_i,Y_j. The character is then exactly e(θXY+αX+βY+γ), where X,Y are independent uniforms [H,2H), e(t)=exp(2πit), and α,β,γ are fixed arbitrary. The following **one-coordinate** bound has an absolute c, independent of how many other outputs appear:
```
   | E e(θXY+αX+βY+γ) | ≤ exp[−c min(1,H⁴|θ|²)].
```
To prove it, average over Y and use the normalized Dirichlet sum at distance d(x)=dist(β+θx,Z). Its modulus is ≤(1-c_0min(1,H²d(x)^2)): for d≥1/H the geometric estimate gives at most 1/2, and for d≤1/H square the modulus and retain pairs of y,z separated between H/4 and H/2 for the quadratic cosine gap. When |θ|≥1/(8H), at least a constant fraction of x give d(x)≥c_1/H, because two consecutive near-integral x would imply θ smaller modulo 1 than the stated threshold. For 0<|θ|<1/(8H), the x progression spans <1/8, and at most one small arc d(x)<c_2 H|θ| is intersected; it contains at most 1+2c_2 H words. Thus on a constant fraction of x, d(x)≥c_2 H|θ|. Average the modulus over x in each case. This works even when all other frequencies are large or numerous; they only alter the conditioned linear terms.

Independence of lanes and |θ|≥1/(2D), D=Θ(Hw), therefore give every nontrivial character bias at most
```
            δ = exp(−c Ψ).
```
No total variation over the n²-dimensional group has been inferred. Off-bin actual versus surrogate: bounded-variable Hoeffding, mean-bin interior margin and union bound give they are identical **as matrices** with probability ≥1−C n² exp(−c_γ w). Thus it suffices to study the surrogate.

## 3. Transfer of O(log n) trace moments

If a monomial is a product of q surrogate entries, repetitions allowed, its Fourier ℓ¹ norm on the phase group is ≤(C ln(2D))^q because ℓ¹ is submultiplicative under products. Hence its expected value differs from the corresponding monomial in iid (A_{ij}sim U_D) by at most `δ (C ln(2D))^q`, found by expanding products and bounding only nonzero Fourier characters; the constant mode gives the exact independent reference expectation. Let L(R) be the symmetric dilation with upper-right block R, lower-left transpose, and two zero diagonal blocks. A length-2k closed-walk trace of this dilation is a sum of at most `2n n^(2k)` monomials. Therefore
```
 | E tr L(𝑅̃)^(2k) − E tr L(A)^(2k) |
       ≤ 2n δ [C n ln(2D)]^(2k).
```
For any (k=O(log n)), after dividing by ((σ_D√n)^{2k}) this goes to zero faster than any power of n under Ψ≫L². The same calculation gives vanishing error for first and second moments of every fixed normalized trace moment, by expanding two traces into monomials of length 4k. This is the entire use of the dependent phase generator; no actual large matrix of independent errors is sampled.

## 4. Sharp upper edge via an entrywise moment comparison with iid Gaussian

The law U_D is symmetric. For any integer r≥1 its even moments obey
```
     E U_D^(2r) ≤ (1/4)^(r−1) σ_D² ≤ (2r−1)!! σ_D^(2r).
```
For the last inequality use (1/(4σ_D²)≤3) and ((2r−1)!!≥3^{r−1}). The comparator is exact for r=1. Each trace word in iid A has a product of independent entry moments; if any multiplicity is odd, both references have zero contribution. Otherwise every factor is nonnegative, so (E tr L(A)^{2k}≤E tr L(B)^{2k}) for iid real Gaussian B with variance σ_D².

Standard Gaussian comparison and concentration give
```
   [E ||B||₂^(2k)]^(1/(2k)) ≤ σ_D(2√n + C√k).
```
For example compare (uᵀ B v) on two unit spheres to (σ_D(g·u+h·v)) by the Sudakov–Fernique increment condition ((1-u·u′)(1-v·v′)≥0), yielding mean ≤2σ_D√n. The spectral norm is σ_D-Lipschitz in the generating standard Gaussians, so its Gaussian tail gives the stated L^{2k} bound. These Gaussian comparison/tail tools and rectangular spectral scale are classical (see [Bandeira–van Handel](https://arxiv.org/abs/1408.6185)); no Gaussian model is assumed for the actual residue matrix.

Use tr L(B)^{2k}≤2n||B||^{2k}, transfer the moment to (widetilde R), and apply Markov with k=ceil(C_ε ln n). For any fixed ε>0 the probability ‖R̃‖/(σ_D√n)>2+ε tends to zero, since term `2n[(2+O(√(k/n)))/(2+ε)]^(2k)` tends to zero and the transferred error does too.

## 5. Lower edge and the empirical law

For each fixed k, the normalized iid trace
```
       [1/(2n)] tr [L(A)/(σ_D√n)]^(2k)
```
has mean tending to Catalan C_k and variance tending to zero. A direct moment count suffices and is uniform in D: a nonzero closed walk must traverse each distinct edge at least twice, with even multiplicity by symmetry. Its visited graph is connected, so there are at most k+1 vertices. The leading order walks have k+1 vertices, k distinct edges and are trees, each edge traversed exactly twice; their standardized weight is 1. Ordered rooted bipartite plane tree walks give C_k after dividing label counts by n^(k+1), with the two possible sides of the root canceling the 2 in normalization. Lower-vertex patterns are O_k(1/n) due uniformly bounded standardized moments. For the variance, edge-disjoint pairs of walks are independent. If the two walks share an edge and give a nonzero joint contribution (including nonzero product of means), their union is connected with ≤2k distinct edges (each appearing at least twice in total) and ≤2k+1 vertices; normalization n^(2k+2) again kills their contribution. This is the familiar square sample-covariance moment count, not a novelty claim about independent random matrices.

By §3 every fixed trace moment and its variance transfer to the true dependent surrogate. Hence (|widetilde R|/(σ_D√n)≥[tr(L(widetilde R)/(σ_D√n))^{2k}/(2n)]^{1/(2k)}) gives liminf ≥C_k^{1/(2k)} in probability for each fixed k. This tends to 2 with k→∞. Together with the upper, and convergence in probability of all fixed even singular-value moments (compact support tightness from the norm upper bounds), the empirical positive singular-values converge to the unique compactly supported law with those moments, namely the quarter-circle. Off-bin equality with high probability transfers both claims to R. Since σ_D→1/√12, the absolute normalized operator norm is 2/√12=1/√3. This is a result on exactly one terminal RNE per dot; no stability claim for summing the products with intermediate RNE or for an algebraic factorization.

## 6. Reproduction

Run `OPENBLAS_NUM_THREADS=1 python3 verify_dense_final_rne_quarter_circle.py`. It includes 65,536 exhaustively enumerated small stored-input tuples for an exact finite fourth-trace check (not claiming the small dependent matrix already has the iid trace), and 174,080 exact integer stored products with deterministic ties-even final rounding on larger dense fixtures. The numerical singular values are diagnostics only. At n=w=128 and p=11, all 131,072 final residuals equaled the fixed-binade surrogate; across those fixtures the normalized squared singular moments were 0.99780, 1.99592, 4.99577 (against Catalans 1,2,5) and the largest normalized singular value averaged 1.956. No timing is reported. The asymptotic exact limit uses the small-bias and trace-moment proofs, not empirical extrapolation.
