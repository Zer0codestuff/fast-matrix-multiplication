# Ordinary-RNE regrouping plus a projective mask attains the optimal spectral constant

For the uniform full-binade positive operands, let both output dimensions be n, width w dyadic, and H=2^(p−1). Assume n→∞, H→∞ and nH²/w→0. Set Δ=2w/H. Use **only ordinary nearest-even** arithmetic at the original precision, with one of two addition trees per output: the usual balanced tree, or the one-extra-depth 3+1 regrouping of b63ba51e…. Both use exactly w products and w−1 additions. We exhibit a deterministic choice of tree by location for which

    ||E||₂/(Δ√n) → √3/4,

and the empirical singular-value law of E/(Δ√n) converges to a **point mass at √3/4**, not a quarter-circle. The normalized entrywise global mean tends to zero. This is the lowest possible constant at that normalization for **any globally debiased one-precision-word output**, regardless of its arithmetic schedule. The fully explicit mask below uses dimension n=(4^d−1)/3 and n/H²→0; a finite-density correction removes the latter condition without altering the limit. It does not claim that every entry is correctly rounded: the aim is global bias removal and the smallest coherent spectral fluctuation. No product-count or wall-clock improvement is asserted.

## 1. Reduce the actual matrix problem to choosing a deterministic sign mask

The two physical tree laws give normalized error +3/4 or −1/4 plus the same exact stored-dot fluctuation and the same finite-H mean correction. Specifically choosing usual balanced on M_ij=1 and 3+1 regrouping on M_ij=0 gives

    E/Δ = M − t_H J − Z_exact,      t_H=1/4+1/(8H),

on the event all selected trees reach their corresponding attracting words. J is the all-one matrix, and Z_exact is the exact stored-product count matrix centered at its finite-H mean in units Δ. Derive the sign: the actual baseline 9w/4 has count 0, the correctly rounded neighbor has count −1, so the selected count matrix is M−J; the exact raw mean count relative to baseline is −3/4+1/(8H). The finite correction cannot be silently ignored when n/H² is not small.

The one-entry defect upper bounds from 7961b66d… and b63ba51e… are ≤C exp(−c(w/H²)^log₂φ), uniformly for the respective selected tree. Since w/H²≫n, the probability of even one matrix word defect tends to zero by the union bound, without any independence across outputs. Independently of that event,

    E ||Z_exact/√n||_F² = n σ_H² H²/(4w) → 0.

Hence we can replace the **entire physical error matrix** at normalized operator scale by the deterministic matrix (M−t_H J)/√n. This uses the same stored operands for the two behaviors, not manufactured numerical noise. The arithmetic work per entry is unchanged; there may be implementation/data-routing differences expressing the per-entry tree choice, not counted as scalar rounding gates.

## 2. Projective geometry flattens the singular spectrum

Let n=(4^d−1)/3, d≥2, and index rows by points of projective F4^(d) and columns by nonzero linear forms up to scale, i.e. hyperplanes. Let M_0 be their 0/1 incidence matrix, choosing the **ordinary wrong-ulp balanced tree on incidents**, correct 3+1 on nonincidents. Every row and column has k=(4^(d−1)−1)/3 incidences. Distinct rows have λ0=(4^(d−2)−1)/3 common incidences, by imposing two independent linear equations on the dual form. Thus

    M_0 M_0ᵀ=(k−λ0)I+λ0 J.

The all-one direction carries singular value k, whereas M_0−(k/n)J has zero there and each of its n−1 remaining singular values equal to √(k−λ0)=√(4^(d−2)). Dividing by √n gives √3/4+o(1) exactly. If n/H²→0, the constant-direction residual √n(k/n−t_H)→0 since k/n−1/4=O(1/n). This proves the claimed operator norm and empirical law for a fully explicit mask in the salient wide-matrix regime. Indexing and testing incidence can be done by normalizing each projective vector's leading nonzero coordinate and taking a d-coordinate dot over F4; no numerical float values enter this scheduling rule. Classical projective incidence geometry is not the novelty; its use here realizes a spectral extremum for an actual two-tree rounded product family.

### Optional density correction for general H→∞, with a preselected mask

For the remaining n without n/H²→0 put a=(t_H−k/n)/(1−k/n)>0 (for sufficiently large H this is in [0,1]). Fill nonincidences of M_0 with an independent Bernoulli-a design A **offline**; choose and keep a single realization of this output schedule before any operands are read. Then

    M_0+A−t_H J = (1−a)(M_0−(k/n)J) + [A−a(J−M_0)].

Here a=O(1/H+1/n)→0. The independent bounded rectangular variance-profile bound of [Bandeira–van Handel](https://arxiv.org/abs/1408.6185) gives E||A−a(J−M_0)||/√n=O(√a+√(log n/n))→0. Thus one may select deterministically at least one such completion for each n,H (for example test a reproducible sequence of candidate masks against a threshold tending to zero), or accept a sampled offline mask with probability tending to one. This is not a claim of an explicit efficient deterministic density-completion algorithm in every H growth regime. Once fixed, the mask's execution and all rounding are deterministic and ordinary IEEE arithmetic. The same norm and empirical law follow by operator perturbation. An output dimension outside the projective sequence needs a separate design or padding estimate; no dimension-uniform claim is made here.

## 3. A deterministic precision lower bound for all globally debiased outputs

Consider any algorithm which at these n,H,w reports a single precision-p word per entry. Normalize its reported count relative to 9w/4 and the ordinary upper Δ; let K_ij be that count. No precision-p word has K between −1 and 0, because those endpoints are adjacent valid representables in the same binade. Thus pointwise K (K+1)≥0, even for reports in remote binades. Suppose the empirical signed exact-dot error in these units tends to zero in probability, which means n^−2Σ K→−3/4: the mean of the exact count tends to −3/4 and the centered raw matrix has per-entry mean-square O(H²/w)→0. The deterministic inequality gives

    n^−2 Σ (K+3/4)² ≥ (1/2)n^−2Σ K + 9/16 → 3/16.

Dividing Frobenius by n and replacing the exact count by −3/4 changes it by o_P(1), from the scalar concentration just stated (triangle inequality; no assumption on candidate error size). Finally spectral norm divided by √n is at least Frobenius divided by n. The liminf constant for any such globally debiased algorithm is therefore √3/4 in probability. This is an ensemble-level bias requirement, not unconditional entrywise exactness. Offsets or correlations between outputs cannot evade it while preserving one reported p-word per entry and vanishing global signed bias. The two-tree mask meets this bound; an iid debiased two-word Bernoulli matrix instead has coefficient √3/2 at its spectral edge even though its per-entry variance is the same. The improvement here comes from deterministic geometric arrangement, not weakening the error metric or silently compensating the products.

The theorem requires the actual 3+1 subgroup basin b63ba51e…. Without that matched arithmetic law, designing an incidence mask for hypothetical signs would not solve the physical problem. No accuracy/timing claim is made for monotone low-precision accumulation or arbitrary reduction kernels.

Replay verify_dense_rne_only_projective_mask_optimal_spectral_debiasing.py checks incidence Gram matrices exactly through d=5 (n341). Two literal integer-stage fixtures at n5, H32 and widths 262,144 and 1,048,576 compute both trees for all 25 outputs. All 25 ordinary trees chose count 0 and all 25 regrouped trees chose count −1 in each fixture; the mixed mask's four large singular values at the latter width were .44837,.44718,.44598,.44561, versus exact mask .44721 at n5. The common raw operand inventory is 32,768,000 distinct output-lane products across the two fixtures, each rerun through both arithmetic trees. These are matched finite diagnostics, not the proof of the asymptotic norm. For prior comparisons see a7d58609… (rounding), the standard [Singer projective design construction](https://doi.org/10.1090/S0002-9947-1938-1501951-4) (mask alone), and the elementary precision lower bound above (which does not assume Singer structure).
