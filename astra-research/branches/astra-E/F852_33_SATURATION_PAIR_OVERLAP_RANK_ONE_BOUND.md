# F852. Rank-two width overlap is forbidden in a saturated full 33 arc

Private exact witness and consequent quantitative rank condition. In a hypothetical saturated length-5t border arc for full ⟨3,3,t⟩ (any characteristic), the limiting width contraction of a long B factor and a DIFFERENT term's long C factor has physical 3×3 rank at most one. More quantitatively, for primitive moving factors in such a full-width arc with error order m, if e₁≤e₂ are the first two finite Smith exponents of their expanded 3×3 width contraction, then 2e₂−e₁≥m. This does not exclude rank-one overlaps, does not identify a single long-leg cutoff with a width-only deletion, and does not prove P≥2m for this 33 family.

## 1. Exact paired cut and linking block

For the unmasked native width-one projected wedge use q=5,p=2, with K₁ between 30-dimensional spaces and per-term capacity δ=6. Take a projection π:A→k^5 with K₁ invertible. At width t the native K is width-diagonal with K₁ copies. Delete one moving B term vector and one different moving C term vector: the quotient special tensor has border≤5t−2 since each deletion kills its own original term over the fraction field, and both actual Grassmann limits specialize flatly. Each cut removes d=10 Koszul source or target dimensions.

For the special cut pair let P_B be the source restriction onto the deleted B coordinate (a map onto Λ²Q of dimension 10), and I_C the inclusion into the deleted output C coordinate of Λ³Q (dimension 10). Their tensor-level physical width overlap S is the 3×3 coefficient contraction over the width. Let J=P_B K⁻¹ I_C. Then the post-cut Koszul rank is

    30t − 2·10 + rank J:

its kernel in ker P_B is the inverse by K of im I_C intersected with ker P_B, of dimension 10−rank J. Since K is width-diagonal, J is the linear combination of the nine 10×10 blocks of K₁⁻¹ with coefficients precisely S. Independent physical GL₃ row/column changes preserve the native tensor after compensating the short leg; thus if S has rank ρ we may normalize S to diag(I_ρ,0). It suffices to find ONE projection for which the sum of the first ρ diagonal inverse blocks has rank≥9. That gives >30t−12=6(5t−2) and contradiction.

## 2. Small characteristic-free certificate

For ρ=2 and odd characteristic take the convolution projection π(e_ij)=z_(i+j) for zero-based physical indices. With lexicographic wedge bases its K₁ det is +1 over Z. The sum of the first two inverse diagonal blocks has a 9×9 minor −2, hence rank≥9 after reduction in all odd characteristics. For ρ=3 the same convolution has a minor +1, all characteristics.

For ρ=2 over F₂ use the projection with vectors arranged by (i,j):

    (11001,10010,10100),
    (11000,10101,00100),
    (01001,11010,11101).

K₁ again has determinant 1 over F₂ and the linked matrix has a 9×9 unit minor. The fully deterministic verifier `fmm_F852_pair_overlap_33_exact_certs.py` reports the explicit row/column lists, exact inversion, and minors over Q and F₂; no modular lower is being lifted to an upper in characteristic zero. In contrast ρ=1 has convolution linking rank 6; we neither assume nor have a rank≥9 projection for that class.

## 3. Valuative rank filtration

Use integral physical row/column changes to Smith-normalize the expanded moving overlap. Then scale physical B row 2 by ε^(e₁−e₂), compensating the short leg by the native stabilizer. This changes every tensor error valuation by at most e₂−e₁, and matches the first two nonzero overlap diagonal orders at e₁. The B vector's new primitive normalizing exponent β is between e₁−e₂ and 0, C remains primitive. Hence the normalized overlap has first valuation s'=e₁−β≤e₂ and leading rank≥2.

Apply the width-gauge exposure of F826 §2 verbatim in physical dimension 3: use the Smith form of the primitive B over width and physical coordinates, so the nonzero minimal-width column directions are independent and there can be no cancellation of the first physical overlap coefficient. A width diagonal gauge of range at most s'+δ (arbitrary positive δ) realizes that coefficient as the overlap of the two new primitive heads. The stipulated overlap retains its rank (not merely nonzeroness) since the common minimizing columns contribute exactly its leading matrix. If 2e₂−e₁<m, then e₂−e₁+s'<m, allowing such a gauge with positive remaining approximation order. It contradicts the exact two-cut result above. Thus 2e₂−e₁≥m. Rank less than two over the Laurent field means e₂=+∞ and does not supply a restriction. No claim is made for overlaps of a factor with the opposite factor of the SAME term.

The same computed method for s=4,5 shows larger overlap ranks often trigger under generic projections, but rank-one everywhere still not covered. The s=3 certificate is a scoped positive advance independent of whether the arithmetic conditions on t have already ruled out saturation in a given example.
