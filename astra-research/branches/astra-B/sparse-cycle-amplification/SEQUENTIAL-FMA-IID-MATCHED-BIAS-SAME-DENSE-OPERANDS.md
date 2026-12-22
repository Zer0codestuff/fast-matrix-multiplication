# The same iid dense operands also defeat ordinary sequential FMA

For the fully iid positive single-binade dense matrix factors of ecb11c9d…, at w=4D and H=2D² the usual **sequential** dot has expected and high-probability error of order at least μ=Ω(p)=Ω(log w) in root ulps, in the same negative direction. This covers a p-bit FMA at every sequential step, separate rounded products and additions, or any data-dependent mixture, with arbitrary choices between the two neighbors at exact ties. With probability 1−O(1/μ) all these sequential implementations on the same scalar inputs are below the exact dot by at least μ/4 ulps. The dense error again has leading coherent norm n μ in root ulps; its relative rank-one approximation holds uniformly over those sequential choices. It does not claim sequential worst-case order (its usual deterministic depth is w, not log w), nor apply to compensated summation, extra precision, reassociation chosen using data, or algorithms skipping the unit accumulator model.

This is not the usual stagnation where a growing accumulator stops adding the whole positive input: every step here still increases the accumulator by 1+O(D/H). The unit part is captured, while increasingly rare low bits carry an unbounded total mean in root ulps and mostly disappear. Pure balanced nearest, exact-seeded balanced, and sequential fused arithmetic on these same families now have separate proofs; the sequential claim does not follow from the balanced-trap recursion.

## 1. A pathwise bound, including arbitrary ties and a fused step

Use the H-unit coordinates of ecb11c9d…: the actual factor inputs are 1+X/H and 1+Y/H, 0≤X,Y≤D/2, H≥2D². Write P_i^*=1+U_i/H for the unrounded addend to the sequential accumulator. In the fused step U_i=X_i+Y_i+X_iY_i/H. In a separated step U_i=X_i+Y_i, exactly after product rounding; the cross term is strictly below half an ulp on the product's binade. In either case 0≤U_i≤Z_i:=X_i+Y_i+1/8. Start S_0=0 and set S_i to a nearest p-bit rounding of S_(i−1)+P_i^*, with any tie resolution. Set A_i=H(S_i−i), the stored excess over the captured unit contribution.

At our sizes all integers through w are exactly representable, so S_i≥i by induction: its real pre-round value is ≥i, and no nearest output can round below representable i. A conventional positivity/unit-roundoff bound gives
 
    S_i ≤ (1+(D+1/8)/H) i (1+1/(2H))^i ≤ 2i

for all i≤w and large D, and the same upper bound 2i for the pre-round value (the extra final relative factor is not needed). Its H-unit rounding grid g_i is a power of two satisfying i/2≤g_i≤2i, and divides H since 2w≪H. Pre-round values are strictly increasing: S_i−S_(i−1)≥1−w/H, while two successive actual addends differ by at most (D+1/8)/H. Thus grid increases occur at distinct powers of two, costing Σ g_i at those transitions at most 4w (include the first step).

If the pre-round grid stays the same, then H(S_(i−1)+1) already lies on that grid, including a previous rounded-up binade endpoint. If U_i<g_i/2, nearest rounding leaves A_i=A_(i−1). If U_i≥g_i/2, its increment is at most U_i+g_i/2≤2U_i. On a grid increase, the same large-addend bound holds when U_i≥g_i/2; otherwise the increment is at most g_i. Use U_i≤Z_i and g_i≥i/2 to obtain the following deterministic, **simultaneous** bound for every allowed sequence of fused/separated steps and tie choices:

    0 ≤ A_w/w ≤ 4 + (2/w) Σ_{i=1}^w Z_i 1_{Z_i≥ i/4} =: V.

There is no requirement that the policy be independent of the data or of previous partial sums. The expression V depends only on the operands and the chosen order, not on the implementation's local tie words. A fixed prior permutation of the iid lanes is equivalent in law, not a simultaneous statement about all permutations chosen after observing operands.

## 2. Rare-tail moments and scalar/dense consequences

Each factor offset grows by the rare-tail bridges with tail probabilities 1/(64D_k) at value D_k/2, where the D_k form a geometric sequence of ratio 2^261. Hence its **second moment** is at most its starting second moment plus Σ D_k/256=O(D), even though μ=2 E X≥j/128 grows without bound across bridges. In particular E Z²≤C D with absolute constant C. Since Z_i are iid for a selected dot and w=4D,

    E[(1/w) Σ Z_i 1_{Z_i≥ i/4}] ≤ (4/w) E Z² = O(1),
    Var((1/w) Σ Z_i 1_{Z_i≥ i/4}) ≤ (1/w) E Z² = O(1).

The first inequality counts at most 4Z possible active indices in the sum; the second uses independent lanes and bounded second moments. Thus E V² is uniformly bounded. The exact target's captured-excess average in root ulps is w⁻¹ Σ(X_i+Y_i+X_iY_i/H). Its mean differs from μ by at most 1/8 and its deviation from μ has squared expectation at most C″ (even the weaker O(μ+1) bound suffices), since the width is 4D and E(X+Y)²=O(D). Therefore the whole sequential class has output excess O_P(1), exact excess μ+O_P(1), and error −μ+O_P(1), all uniformly via the common envelope. In particular applying Markov to V and Chebyshev to the exact excess gives the probability statement above (the constants in O(1/μ) are absolute); the same conclusion with leading factor 1 holds in mean and RMS. Rounding the exact sum to its p-grid target can change this comparison by only at most half a root ulp.

For dense n×n output, take the elementwise envelope just proved. Uniformly for any allowed sequential implementation at each entry, E[(error_ij+μ)²]≤C. Thus E||error+μ J_n||_F²≤C n² despite shared row/column operands. In fact the Frobenius bound can be applied to the common operand-only supremum over implementations, giving ||error+μ J_n||₂/(nμ)→0 in probability and ||error||₂/(nμ)→1. Here J_n is all ones and units are **root ulps** w/H; no timing claim, all operands and output scales are ordinary normal values in the ideal exponent model.

## 3. Prior and replay

[Connolly–Higham–Mary](https://doi.org/10.1137/20M1334796) is primary prior on deterministic stagnation when the entire small addend is lost to a large sum. In this example the macroscopic unit part is preserved at every step and p≈2 log₂ w, far from the classic "increment 1 ceases to register" threshold; it is the rare mantissa component that a sequential path rejects. The exact-data law and optimal-order balanced result are in ecb11c9d…. A benchmark comparison, adaptive magnitude sorting, and compensated/FMA error-free transformations are outside this bound.

Run python3 verify_sequential_fma_iid_matched_bias_same_dense_operands.py. It checks all trajectories with integer arithmetic in a common fine numerator, including arbitrary tie modes and high product/rounding-grid changes, against a single operand-only envelope. A deliberately broken omission of transition terms is separately tested. The asymptotic matched iid family is symbolic as in the companion note; the finite replay checks the gate law and deterministic envelope.
