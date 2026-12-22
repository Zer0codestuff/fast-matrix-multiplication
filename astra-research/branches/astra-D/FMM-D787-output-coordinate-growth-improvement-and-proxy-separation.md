# D787 — Rational output-coordinate growth 5.107935 and separation of the two stability proxies

Let `T₂=Σ Aᵢ⊗Bᵢ⊗Cᵢ` be an exact ordinary seven-product 2×2 matrix multiplication formula, with C in cyclic order (so the ordinary output coefficient is Cᵀ). [Dumas–Pernet–Sedoglavic, arXiv:2402.05630v2 Eq. (32)](https://arxiv.org/html/2402.05630v2) define the output-coordinate proxy
```
Γ = γ₂,₁,∞ = max_(a,b) Σᵢ ||Aᵢ||_F ||Bᵢ||_F |Cᵢ[a,b]|.
```
**Exact rational upper bound: Γ<5.107935.** This is over 14.37% below the value `31√3/9 ≈5.9659528` of their displayed Eq. (36) on the same proxy, verified coefficient-by-coefficient from its published matrices. **Moreover every real rank-seven minimizer of their relaxed proxy `γ₂,₁` has `Γ>5.17625`**. Thus optimizing the relaxed scalar proxy first loses strictly even when followed by *any* orthogonal resparsification and output orientation. This is a distinction between the two optimization problems, not merely a different reported rotation of a Frobenius minimizer.

## 1. Simple rational construction

Use the Strassen representative in `verify_D787_output_coordinate_witness.py`. Let
```
H(y) = [[1,1/2],[0,y]],   J₊ = [[1,−1],[1,1]].
G₀ = H(33/38),   G₁ = H(66/79),   G₂ = J₊ H(43/57).
```
The three gauges produce `G₀ A G₁⁻¹, G₁ B G₂⁻¹, G₂ C G₀⁻¹`. These are exact over Q and remain seven nonzero products. Overall scalar multiples of any G do not affect either proxy. By exact fraction arithmetic and integer square-root bounding, the four Γ coordinates, in cyclic C table order, are paired at approximately `5.107934650916` and `5.107933807185`, with rigorous upper bound 5.107935 on the maximum. A smaller-coefficient illustration uses `(13/15,14/17,3/4)` for the three y values, giving Γ<5.1085 by the same certificate.

For the comparison, each of the six rank-one products in published Eq. (36) has input weight 4/3; its non-rank-one product has weight 2. Thus evaluating the four weighted sums using that equation's matrix gives `(31√3/9, 13/3, 13/3, 23√3/9)`; transposition only permutes them. This comparison does not imply 14.37% improvement in end-to-end FP error. This β-specific proxy uses Frobenius input norms, not entrywise l¹, raw exponent, empirical error, or a full numerical-error theorem with sparsity constants. Pernet's [December 2025 primary presentation](https://www.ens-lyon.fr/LIP/Pascaline/slides/20251218-Pernet.pdf) also reports a rational approximation with `Γ≈6.000043`; this is not used as the stronger control. A targeted search did not identify a better previous certificate for this exact proxy; no absolute priority from that search alone.

## 2. Complete obstruction to obtaining that output bound by rotating a Frobenius minimizer

By the D786 equality case, every real `γ₂,₁` minimizer is the equilateral P-gauge formula, up to left orthogonals on the three physical axes, individual nonzero scalar gauges, within-atom factor scalings, term permutations, and mode permutations/transposes. The last leave Γ unchanged up to considering each of the three physical matrices as its output. Under the orthogonal gauges the two input Frobenius norms do not change; the output is multiplied on each side by one orthogonal matrix. Real reflections and changes of an angle by a multiple of π/2 amount to row/column signed permutations of output, which leave Γ invariant. Therefore independent angles θ,φ in [0,π/2] and all three output choices cover the *entire* Frobenius-minimal set for purposes of Γ.

For a fixed output coordinate, change θ or φ. Differentiating the rotated physical matrix or using difference of unit vectors gives an absolute Lipschitz bound in either angle by the sum `Σ input_weight·||C||_op = 2+16/√3 <12`: for the single non-rank-one matrix this is 2, for rank one op=Frobenius. Applying entrywise absolute values or taking the maximum preserves the bound. Parameterize rotations rationally by t=tan(θ/2)∈[0,1] and u likewise, with derivative magnitude ≤2. Every (t,u) is within 1/(2·256) per coordinate of a point on the grid i/256,j/256. At each of the 66,049 grid nodes in each of the three output choices (198,147 total), exact integer inequalities prove the maximum >527/100. Thus Γ>(527/100)−24/256=4141/800=5.17625 everywhere on the two-dimensional rotation orbit, for each output choice.

The grid verifier independently reconstructs P-conjugated output matrices in Q(√3), and computes signed rational rotations exactly (not angle floating values). For an entry proportional to `A+B√3`, it lower-bounds the absolute value by `|1000000 A+1732050 B|/1000000−|B|/1000000`, justified by exact squared bounds on √3. Divisors are positive, so comparing the maximum weighted numerator times 100 with 527 times the shared denominator implements the asserted strict bound. A negative lower estimate on a particular small entry is still a valid lower estimate. Independent mode enumeration avoids assuming a cyclic symmetry of the printed formula.

## 3. Artifacts, confidence and open next step

- `verify_D787_output_coordinate_witness.py`, SHA `4d9d74b684bc29bc36d9d37f73a4db297c201d9a74ccccaf184e6ee3ac0bab86`: two witnesses each reproduce all 64 Brent identities, and bound each square root by exact rational endpoints. JSON `bb3c103f9a87c3dcf517d82a9c9eca600720d43d21f4f0e7d9b32c8c29762f8b` stores both full factorizations/intervals.
- `verify_D787_frobenius_optimal_rotation_barrier.py`, SHA `aa97b3e02a177dd1fd5a9e2a016048bf9ff6e42b658a6cdf531d585c4d442aed`: independent integer certificate above, conditional only on the D786 equality classification. JSON `23172f7560d24aed91d17c8c1901897fde9b041221587b3c7756d1ceacde80e4`.
- The numerical scout suggests ~5.10793171, **not** claimed as the exact global minimum. General gauges away from the equilateral Frobenius-minimizers are not covered by the lower certificate. The exact winners are upper bounds for ordinary real and rational rank seven, while the separation lower bound is over **real Frobenius-minimizers**, not complex unitary rotations or all rank-seven schemes.
