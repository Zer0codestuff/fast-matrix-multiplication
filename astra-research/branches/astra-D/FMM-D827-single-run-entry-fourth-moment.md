# D827 — Dimension-free single-run fourth moment for DPS48/RandABC

Use the exact signed-permutation wrapper and same 284-linear-operation, 48-product DPS macro of D825, on N=4^k (padding allowed). In addition to D825's conditional mean-zero and variance ≤u²|z|², now assume |ε|≤2u|z| for a primitive round of the exact pre-round z, and independent arithmetic random streams for the left/right input stages and disjoint recursive children. The latter is stronger than the orthogonality-only hypothesis of D825. Linear operations of a block stage can be executed in gate barriers. Within a vector gate arbitrary dependence of coordinate innovations is allowed if the stated conditional moments hold. No overflow or underflow; exact signs/dyadic scales as before. Ideal normal-range independent adjacent-neighbor binary stochastic rounding meets the added magnitude assumption, not RNE or practical mixed FP8 by implication.

For arbitrary deterministic inputs with S=‖A‖F‖B‖F, the exact verification gives, for every fixed output entry in a **single run**,

```
  E |Ĉ_ij − (AB)_ij|⁴ ≤ (C u S)^4,
     C=2818    for 0≤u≤2^−10,
     C=3580    for 0≤u≤2^−9,
     C=21203   for 0≤u≤2^−8.
```

In particular the fixed-entry tail is at most `(C u S / t)^4` for t>0, instead of a quadratic Markov tail. This is a conservative higher-moment guarantee, not a numerically tighter RMS bound in D825's regime. A single-run union bound gives max-entry threshold `C u S · (N²/δ)^(1/4)` with confidence 1−δ; a dimension-free threshold for **all** entries via repetition is D826, not D827. Exact rank/exponent are unchanged; randomization/arithmetical rounding model and error measure are essential. The output inverse signed permutation is exact. Zero inputs/zero u have zero error by D825.

## 1. Leading fourth-order term: 392 explicit exact twirl blocks

For one fixed original output location, write x for its local output block and U_t,V_t,W_t for the respective exact term maps. Let the input block Grams P_A,P_B be PSD of trace 1 after normalization by S. The leading quantity is

    E_orientation sum_t W_t[x]^4 · (U_tᵀ P_A U_t)^2 · (V_tᵀ P_B V_t)^2,

with the U and V coefficient vectors transported to the original physical coordinates. It is separately convex in each input Gram; separately decompose into convex combinations of rank-one trace-one matrices. It therefore suffices to bound the expression for P_A=aaᵀ, P_B=bbᵀ, unit a,b in R^16. In the normalized basis of Sym²(R^16)⊗Sym²(R^16), it is a quadratic form in a⊗a⊗b⊗b of norm 1. The square-root multiplicities are sqrt(1+1_{i≠j}) for a symmetric index pair and for a B pair separately. The PSD coefficient is the sum of transported outer products of U_t⊗U_t⊗V_t⊗V_t, weighted by W_t[x]^4. **Use physical output (A row,B col), not the transposed cyclic CA storage in the tensor loader.** The verifier matches this orientation directly with the public P.sms and its physical SLP.

Average over all twelve signs in R,S,T. An entry vanishes unless left-index, shared-middle-index, and right-index parity masks agree for the two basis labels. This exactly yields 392 blocks on 18,496 labels, largest block 352. Fix original output coordinates to (0,0) by invariance. Average first over all sixteen swaps sending the two output labels to p,q, **weighting the outer products by W_t[p,q]^4 at that step**, then average under S3 × S4 × S3 fixing outer labels 0 and allowing all middle permutations. Averaging over nested symmetric groups uses permutation cosets represented by transpositions involving the new label. The integer matrix denominators factor into 16·864·4⁸. The shared signs must not be averaged as if A and B have independent middle axes.

For each parity block with diagonal symmetric multiplicity D and unnormalized numerator G, certify

    (165/256) D⁻¹ − G/(16·864·4⁸) ≻ 0.

The floating Cholesky candidate is only used to propose a fixed-point integer factor. The replay verifies strict diagonal dominance of the EXACT integer residual of this congruence after subtracting that factor times its transpose; bounded intermediate integers prohibit overflow. Eigh is not a trusted step. All 392 certificates pass. Literal 24³ physical permutation loops reproduce 18 selected entries with nontrivial matched weight and parity. Thus the leading coefficient is **≤165/256**, not just a numerical estimate.

## 2. Finite-u fourth-moment recursion

For real Hilbert-valued martingale differences, `‖Σe_i‖_{L4}² ≤ 3 Σ‖e_i‖_{L4}²`. For completeness, differentiate twice `t↦(E‖X+tY‖⁴)^(1/2)` in a single increment; the derivative at 0 vanishes by conditional centering and the second derivative is at most `6‖Y‖_{L4}²` by Cauchy–Schwarz. This also follows by continuity at points with zero norm. The primitive innovation bound `‖ε‖_{L4(H)}≤√2 u‖z‖_{L4(H)}` follows from conditional E ε_i^4≤4u^4|z_i|^4 and conditional Cauchy–Schwarz across coordinates. A pinned SLP parsed as an inert polynomial gives each gate's signed exact coefficient and influence coefficients of past innovations. Induction with the martingale bound gives endpoint caps for all L/R input-map error norms. D823 supplies supplementary second moment caps, using its variance Gram trace to bound the error vector's Hilbert norm.

For a fixed orientation, write A_t for the exact input form and e_t for the adjacent stochastic map perturbation. Since e_t is conditionally centered,

    E‖A_t+e_t‖⁴ ≤ ‖A_t‖⁴ + 6‖A_t‖² E‖e_t‖²
                               + 4‖A_t‖ E‖e_t‖³ + E‖e_t‖⁴.

Use Cauchy–Schwarz on the third moment and upper bound the deterministic ‖A_t‖ by the exact linear map coefficient norm times ‖A‖F. Do this for both input maps, multiply their moment bounds using left/right independence, and combine the corrections with the **joint** twirl of §1 on the leading term. All square- and fourth-roots needed for the resulting caps are rounded outward by exact integer arithmetic. Call c its fourth-root cap; at u≤2⁻⁸, c<0.939. For an exact-output-weighted sum S_child of independent centered child errors, the fourth moment is exactly the sum of individual fourth terms plus `6 Σ_{i<j} w_i² w_j² Var E_i Var E_j` conditional on actual maps and orientation. For the cross term use D825's uniform L² bound 17u and Cauchy–Schwarz over at most r=20 nonzero weights per row. An upper bound for the normalized cross term is `z u⁴`, with `z=3r(17c)^4`. The resulting `‖S_child‖_4/S` is at most `(c⁴ x⁴+z u⁴)^(1/4)` when the child fourth prefactor is x.

Add the centered input-map perturbation P (exact child products, as opposed to their computed values), with cap `p u S` from exact reconstruction of the map perturbations. The signed child error is centered conditional on actual maps, so the scalar quartic `‖P+S_child‖⁴` has no term of order P³ times S_child. For the last reconstruction-stage rounding perturbation D, the SLP gate innovation calculus gives `‖D‖₄/S ≤ d u + a x`. For the signed ideal form at any reconstruction pre-gate, exact child products contribute at most the sum of absolute coefficients times the bounded L⁴ input-norm products. The centered child errors contribute at most `3^(1/4) x` times the Euclidean norm of those weighted coefficient caps, by independence and the scalar fourth-moment expansion, followed by Minkowski in L² on the sum of squares. That statement bounds the ideal gate form even though its actual child inputs are random. Actual pre-gates add the earlier reconstruction innovations, whose signed influence coefficients are known. Because D is centered conditional on the child outputs and maps, the final quartic has no term linear in D. These are the two distinct centering applications; treating the entire computation as a sum of independent per-gate innovations would be wrong.

For x=C u define `s=(c⁴ C⁴+z)^(1/4)`, `X=(s⁴+4p s³+6p²s²+p⁴)^(1/4)`, and `Y=a C+d`. Then `X⁴+6X²Y²+4X Y³+Y⁴ ≤ C⁴` is a sufficient invariant, with base scalar error ≤2uS. All recursions use sequential genuine innovation filtrations. A single endpoint certificate at u0 is uniform below u0: linear gate innovation bounds at u scale by at most u/u0 via induction; input variance bounds similarly scale by at most (u/u0)² by positivity of D823's variance polynomial. Thus each d and p coefficient normalized by u may be replaced by its upper endpoint certificate and c,a similarly are bounded by endpoint values. No uniformity claim rests on the numerical rounding behavior of the cap script as u→0.

Replay `verify_D827_DPS48_exact_fourth_twirl.py` and `verify_D827_DPS48_finite_precision_fourth_moment.py`, with their adjacent exact JSON outputs. The variance prerequisite is D825. Targeted adversarial questions are the physical output transpose, coset/stabilizer averaging, no assumption of independent innovations inside a stage, and retaining the two distinct vanished quartic terms in their proper order.

## Prior boundary

The exact signed-permutation wrapper is prior [Malik–Becker RandABC](https://arxiv.org/abs/1905.07439). The martingale L⁴ inequality and conditional innovation framework are standard; a proof of the specific inequality is given above. The new ingredient claimed here is the explicit finite DPS48 conditional fourth-moment propagation certificate under this particular wrapper and model, not classical martingale theory or a new exact matrix multiplication formula. No comparative claim about practical random rounding accuracy or prior art across other error models is made.
