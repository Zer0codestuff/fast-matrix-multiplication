# D842 — Retaining the joint signed covariance drastically lowers DPS48 stochastic error caps

For the identical public DPS48 284-linear-operation program and exact recursive RandABC signed-permutation wrapper of D825, the variance-only hypothesis suffices: every primitive innovation is conditionally centered with variance at most (u²|z|²\) at the exact pre-round z, dyadic scales/signs are exact, and there is no underflow or overflow. Independent arithmetic streams, symmetric innovations, a bounded innovation magnitude and random inputs are **not** required. With N=4^k, (S=\|A\|_F\|B\|_F\), and arbitrary fixed inputs, D842 gives

| conditional u cap | RMS fixed entry, in uS | Frobenius RMS in uS | variance profile norm, in (u²S²\) |
|---|---:|---:|---:|
| 2⁻⁸ | 5 | (4(1.318)^{2k}\) | (9²\) |
| 1/16 | 5 | (4(1.332)^{2k}\) | (10²\) |

The variance profile is (v=(\mathbb E|\widehat C_{ij}-(AB)_{ij}|²)\) and the displayed profile norm is its deterministic ℓ₂ norm. Previously D825 used RMS 17 or 18 on a single entry, Frobenius prefactor 13, and D828 profile prefactors (56²\) or (64²\). D828's median construction now uses threshold **10uS** on the entire matrix with dimension-independent (O(\log(1/\delta))\) runs, or median of three tail ≤(3(9uS/t)^4\) (10 in place of 9 for u≤1/16). This is the same arithmetic and the same error model as the earlier weaker bounds, not a rank/exponent improvement or hardware claim. The proof covers ideal normal-range adjacent SR in the qualifying precisions but does not equate that to Mixed FP8 hardware or RNE. The estimates are uniform bounds, not measured accuracies.

## Joint covariance of the two rounded input transforms

For scalar input coordinate vectors a and b (16 input blocks evaluated at a selected intra-block position), let (U(a),V(b)\) be exact signed 48-vectors. Let (R_s\) be the fixed **signed influence vector** of left gate innovation s on the 48 output forms, and let (M_s\) be the conditional variance envelope for that innovation, computed in the exact inert SLP. The following PSD matrix caps the full second moment of the computed left vector in Loewner order:

    C_A(a) = U(a)U(a)^T + Σ_s (a^T M_s a) R_s R_s^T.

This is the same per-gate martingale innovation argument as D823, now keeping the off-diagonal entries between output forms. Each innovation is orthogonal to earlier ones; each block-coordinate scalar position has the same influence/envelope recipe. The right covariance cap (C_B(b)\) is analogous and holds even conditional on the earlier entire left history. For fixed real diagonal X (from the actual left results), `X C_B X` is still a Loewner cap, with no sign restriction on X. On averaging left arithmetic, the product covariance is bounded by the Hadamard product (C_A\odot C_B\); the Schur product theorem preserves the required order. Subtract the exact deterministic dyad (U U^T\odot VV^T\) to get the joint covariance cap of the error on scalar-block product coordinates.

For matrices of blocks, at output intra-position (r,c) the left/right error decomposition 

    Â_t B̂_t − A_t B_t = ΔA_t B_t + Â_t ΔB_t

has centered orthogonal summands by conditioning on the left history. The left-only term's covariances between different internal k coordinates vanish: these use disjoint scalar position innovations for ΔA, and all such innovations are conditionally centered in sequential arithmetic order. In the right term, after conditioning on left history the B-side innovations from differing internal k positions are similarly orthogonal. Apply the right joint covariance cap at each fixed k, then average the earlier left arithmetic using the left joint cap and the PSD Schur order. This obtains, in Loewner order, the sum over internal k of (C_A(a)\odot C_B(b)-UU^T\odot VV^T\) with (a_\alpha=A_\alpha(r,k), b_\gamma=B_\gamma(k,c)\). It preserves signs in exactly the locations where different term errors are coupled; it does not assume independence of rounding across primitive gates or entries.

## Two different Gram tests, never identify them

Let w_x be the exact reconstruction row and L_x its output-variance PSD envelope. The explicit local forcing separates as:

- **Exact product part:** (L_x\) tests the rank-one vector of the true products in the original child terms. The quadratic pair operator built from signed (U_t\otimes V_t\) is evaluated against the Gram of **matrix products** (A_\alpha B_\gamma\), including all cross-inner-coordinate products. Its trace is at most (S²\) by Frobenius submultiplicativity termwise.
- **Perturbation part:** (L_x+w_x w_x^T\) tests the joint covariance from the last section. The quadratic pair operator is evaluated against the **diagonal-coordinate Gram**, a sum over r,k,c of the rank-one scalar pairs (a\otimes b\) at the same internal k; its trace is also at most S². The absence of cross k in this part was proved from innovation centering, not from an unjustified contraction of multiplication from tensor products to matrices.

The two Grams are **different** above scalar block size. For example, `[1,1]·[1,1]^T` contributes square 4 in the first test, versus 2 in the second. It would be invalid to combine both operators before taking a single eigenvalue upper bound. D842 computes and twirls the two operators separately, then sums their separate spectral caps, in each physical block class. Both operators have PSD coefficients as polynomials in u². For the input-perturbation operator, this follows by expanding the two influence sums and signed exact contributions: the one-side perturbation is a sum of Kronecker products of an innovation PSD with a PSD weighted signed exact map on the other side; the two-side perturbation is a sum of Kronecker products of innovations with nonnegative weights. The exact-product operator is PSD by congruence using L_x. Each forcing starts at order u², so the normalized endpoint caps dominate for smaller u. Before applying twirl, the traces of the two Gram tests in a fixed external input row/column class are separately bounded by the product of those row/column Frobenius energy fractions as in D828.

## Exact replay and recurrence

Sign parity leaves the same two middle blocks as in D825: four equal diagonal pairs, and six indistinguishable pairs of distinct ordered coordinates and their reverses. For a general paired covariance operator the common swap coefficient d need **not** equal the diagonal-pair cross coefficient b. The replay computes all four scalars independently and uses eigenvalues (a+3b,a-b,c+d,c-d\). Conditional external averaging uses the true original marked output move as in F321/D825. Exact covariance pair entries are evaluated in arbitrary precision integer arithmetic after clearing common dyadic denominators, via matrix multiplication of the signed/unsigned coefficient grids. No floating eigenvalue of a candidate forcing operator is used. Sparse local Gram denominators and gate influences are derived from the same signed published SLP.

`verify_D842_DPS48_signed_covariance_forcing.py` and its result JSON retain separate exact Frobenius/fixed-output eigenclasses. At u=2⁻⁸ the fixed-output forcing cap divided by u² is <11.540, compared to the prior D825 <140.623; at 1/16 it is <11.642. The variance amplification f is unchanged, and the same additive-forcing recurrence and D828 profile result give the displayed constants. D841's k-wise orientation compression for the variance envelope remains applicable, since every local forcing contribution here too depends solely on local input maps and orientation (the Gram refinements do not import a dependency on descendant orientations).

The underlying signed-permutation randomization is prior [Malik–Becker RandABC](https://arxiv.org/abs/1905.07439). Standard martingale variance analysis and the Schur product theorem are not novelty claims. The improvement is a retained signed, joint covariance certificate with correct two-Gram lifting in the block recursion, and the exact tight reductions for this one unchanged rank48 algorithm and error model.
