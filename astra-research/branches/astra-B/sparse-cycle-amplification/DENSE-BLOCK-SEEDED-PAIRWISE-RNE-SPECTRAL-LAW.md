# A sharp spectral edge for dense block-seeded pairwise RNE errors

Local B synthesis of seeded tree parity law 2362c35f… and dimension-free output-character/trace transfer 74328428…. In the same homogeneous positive dense stored matrix product, the matrix of true final errors of a **balanced pairwise RNE tree after exact seed blocks** has a quarter-circle singular-value law and a sharp spectral edge, but with a larger constant than exact accumulation plus one terminal RNE. This is actual deterministic p-bit rounding with shared matrix inputs. It does not claim that pure pairwise summation from individually rounded products, or an arbitrary algebraic FMM circuit, has the same limit.

## 1. Statement

Let an n×w by w×n matrix product have all positive independent uniform stored mantissas in a common binade (normalize each product to X_ilY_lj/H², H=2^(p−1)). Use w=b·2^L, b dyadic. For each output independently follow the aligned operation tree: compute each of N=2^L base block dots exactly, round that block once to p bits, then sum by a balanced depth-L p-bit RNE addition tree. “Independently follow” means the algorithm's paths, **not** statistical independence of entries sharing factors. Write `Δ_root=2^L 2^j₀/H`, with j₀ the binade of the mean exact b-lane block. Let R be the resulting error matrix in root ulps. Assume n,L→∞, H≫L, `(L+1)^4 log n · log(n(L+1))=o(n)`, and
```
      Ψ_b=min(b,bH²/w²) ≫ log n · log(n+H+w).
```
For example w=n over appropriate dyadic sizes, b about log³ n (rounded to a power of two), and H≥cw suffice. Then
```
    empirical singular values of R/√(n V_*) → quarter-circle on [0,2],
    ||actual error||₂/(Δ_root√n) → 2√V_* = √(2(√2−1)),
    V_*=(√2−1)/2.
```
Equivalently R/√n has the quarter-circle scaled by √V_*. The size condition on L is automatic for polynomial w. In the same dense regime, exact accumulation followed by one RNE on the **whole** dot has coefficient 1/√3 in identical ulp units (its mean binade is j₀+L). The difference is real actual tree parity error; it is not the independent per-node uniform-noise value. All limits are in probability.

## 2. Transfer only short lists of output errors, not global independence

Let `M=2^(L+2)D_0`, `D₀=H2^j₀`, so `M=Θ(Hw)`. One seed block supplies its exact integer numerator to each output. For any chosen list of d distinct edges, any nontrivial character of their joint residues mod `M` has at least one coordinate frequency ≥1/M. The **dimension-free** one-edge conditional Dirichlet argument from 74328428… §2 gives character bias `δ_b≤exp[−c min(b,bH⁴/M²)]=exp[−c′ Ψ_b]` for the b independent lanes. Thus the residues over those d edges in a single block have TV distance ≤`M^d δ_b` from independent uniforms (finite Fourier inversion). Blocks are independent, so for all N seed blocks the distance costs at most N times this, for that same list of edges. For any d≤C log n this probability is smaller than every inverse polynomial in n+H+w under the displayed assumption (with C fixed). **No coupling for all n² entries at once** is asserted.

The good-binade seeding/upper-tree event in 2362c35f… holds for every output simultaneously with failure ≤n²N exp(−c b), by leaf concentration and positivity. On that event the actual error for any edge depends only on its leaf residues mod `M`: they determine each exact leaf residual and rounded count mod (2^{L+2}), and repeated halving with even tie parity consumes only L bits. Away from the event one may still define a purely residue-based fixed-grid surrogate for each output; true and surrogate matrices agree with high probability. Both are bounded by O(L+1) in root ulps, since total error per level after summing nodes is at most a constant root ulp (the real tree remains O(w) in total scale even off the nominal bins, by positivity and H≫L). Hence any monomial with q≤C log n factors is within
```
      O( [C(L+1)]^q N M^q exp(−c Ψ_b) )
```
in expectation between the surrogate errors and the iid reference error law induced by independent uniform seed residues for each edge. q may count repeated entries; use at most q distinct coordinates. This error is negligible after expansion of trace moments with (q=O(log n)) and normalization by powers of n; it also transfers two fixed normalized moments for variance.

The iid reference root error U_L includes leaf residuals, is exactly symmetric by negating every integer seed residue (all fixed-grid RN maps are odd on the relevant quotient), is bounded by O(L+1), and has variance ν_L→V_* by the seeded analysis in 2362c35f…. That proof supplies uniform fixed moments and no need for Gaussian entry law. In particular, even though its limiting scalar distribution is not Gaussian (kurtosis ≈2.605), the matrix spectral edge is driven by its variance.

## 3. Sharp high moments of the independent reference, with controlled entry sizes

Let A be the n×n iid matrix of U_L and S its symmetric dilation dimension 2n. We need (E tr S^{2k}) for k=ceil(C_ε ln n). It is important not to compare all entry moments to a Gaussian of variance ν_L without proof; use this conditional argument instead.

By symmetry construct each reference entry as an independent fair sign times its independent nonnegative magnitude (a_{ij}), with equal joint law. By Hoeffding, with failure ≤4n exp(−c_ε n/(L+1)^4), all row and column sums of (a_{ij}²) are ≤(n(ν_L+ε)). On this event condition on magnitudes. Independent sign even moments are termwise bounded by the even moments after replacing signs by independent standard normals with the same magnitudes, and odd moments are zero in both. Therefore the conditional trace moment of S is bounded by the Gaussian comparison trace. For its rectangular Gaussian variance profile, [Bandeira–van Handel, Thm. 3.1](https://arxiv.org/abs/1408.6185) bounds expected norm by
```
    (1+o_ε(1)) [ max_i sqrt(Σ_j aᵢⱼ²) + max_j sqrt(Σ_i aᵢⱼ²) ]
       + C_ε max_ij aᵢⱼ √(ln n),
```
where for any fixed desired multiplicative factor >1 the additive constant is fixed. Gaussian Lipschitz concentration adds (C max a_{ij}√k) to the L^{2k} norm. Under the displayed size condition on L these additive terms are o(√n). To discard the bad row/column variance event via the trivial bound (|A|≤C n (L+1)), require `n/(L+1)^4 ≫ log n·log(n(L+1))`, which is exactly the displayed global size condition (automatic for polynomial w). Consequently, in the intended (and stated strengthened) parameter range,
```
     E tr S^(2k) ≤ 2n[(2√(ν_L+ε)+O(ε)+o(1))√n]^(2k)+negligible.
```
Transfer by §2 and apply Markov at any fixed threshold larger than `2√V_*`, using C_ε large enough. This gives the sharp upper without assuming independence in the true tree.

## 4. Lower edge and matched variance-scale law

For each fixed k, the normalized trace moment of the independent reference is (C_k+o(1)) after scaling by `ν_L n`, by the Catalan tree count in 74328428… §5. Its variance tends to zero by the same connected-walk-pair counting. The reference's bounded fixed moments uniformly in L (proved via its ideal martingale) justify this even though its distribution changes with L. Transfer both statements via §2 (list length ≤4k suffices). Thus all empirical squared singular moments have the Catalan limits, and the previous upper bounds make the positive spectrum tight; empirical singular values of R/√(n V_*) converge to the quarter-circle. Each fixed trace yields liminf top edge ≥(C_k^{1/(2k)}), tending to 2 with k→∞. Together with the upper this proves sharp norm and matched spectral comparison in §1. Off-bin agreement holds with probability tending to one; no claim that real errors have an iid distribution as a whole.

The ingredients are established independent-matrix trace methods and the seed parity mechanism; the new part is their transfer to a high-dimensional **exact RNE tree with deterministic tie-even and shared operands**, at only short-list residue independence. Report this as a stored-input error law, not a practical BLAS benchmark or a generic fast-matrix stability theorem.

## 5. Reproduction

Run `OPENBLAS_NUM_THREADS=1 python3 verify_dense_block_seeded_pairwise_spectral_law.py`. Finite exact integer products/seed/tree rounding, with numerical singular-value diagnostics only. Across the three seeded matrix fixtures 242,745,344 underlying stored products are represented, with zero observed binade/grid anomalies. On n=64,w=8192,b=128,p=17 the mean normalized spectral edge was 0.89510 seeded tree vs 0.54667 terminal; asymptotic predictions are 0.91018 and 0.57735. The finite squared singular moments after tree-variance normalization were 0.98488,1.95343,4.86972 vs the Catalans 1,2,5. These are diagnostic examples, not evidence by simulation alone for a spectral limit. That same script independently checks the exact ideal maximum-by-parity recursion for the double-exponential tail note through depth 13.
