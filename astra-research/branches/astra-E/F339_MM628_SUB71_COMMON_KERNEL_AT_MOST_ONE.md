# A stronger scoped obstruction: rank ≤71 forces common quotient kernel ≤1

This extends independent F338 past the published/Lean general lower 68 but **only conditionally**. It does not by itself prove global rank≥72 or ≥69. Characteristic zero; extend to the algebraic closure. Prior: [Justus42/matmul-rank-n2m](https://github.com/Justus42/matmul-rank-n2m) already proves the global 68 here. No priority claim.

Take any hypothetical exact 6×2×8 decomposition in R≤71 terms and any strongly normalized first-column chart. Keep notation D (dim6, diagonal ratio family including I), J (dim8 bottom input), W (output map). D J vanishes under W. Let N be the common kernel of the quotient maps F_i:U→ker W/J, identifying U with J. Suppose dim N≥2 and choose a 2-space N0⊂N. Then J0=D N0⊂J has dimension h=7 or 8 by the strong normalization growth lemma. Multiplication D×N0→J0 has no zero divisors.

## Exact binary pencil normal form

On P(N0)≅P¹ the multiplication gives a fibrewise injective map O(-1)^6→O^h, with quotient vector bundle E of rank b=h−6 (1 or 2), degree6, globally generated. By Birkhoff–Grothendieck, E splits as ⊕ O(a_l). Here all a_l≥1: a trivial quotient would give by composition a nonzero constant functional on J0 annihilating the image for every input direction, contrary to J0=D N0. Also Σ a_l=6. Global sections identify J0 with H^0(E); the kernel of this evaluation for each positive summand O(a_l) is O(-1)^a_l. Thus, by the natural minimal evaluation presentation, the multiplication pencil is (simultaneously in D, N0, J0 coordinates) the direct sum of the standard homogeneous binary polynomial multiplication H^0(O(a_l−1))×H^0(O(1))→H^0(O(a_l)) for each l, with the same linear factor in all summands.

Let S=supp J0=supp N0 (D contains I). For every coordinate r∈S the induced dual factor is a decomposable pair evaluation on D and N0. In each positive summand, its coefficients are proportional to evaluations at the *same* point t_r∈P¹, since the N0 evaluation at r determines that point in every summand; zero blocks allowed. Choose one affine chart with all t_r finite. Then the D column/operator basis in block l is the diagonal weight c_l times 1,T,…,T^(a_l−1), and the J0 input form basis in block l is c_l times 1,T,…,T^a_l, with T=diag(t_r). The fixed diagonal relating ratios to physical first-column forms can be absorbed in W or in the T-weighted input definitions; the same block amplitude is kept in both sides. One can verify the shared amplitude directly from the binary multiplication tensor in this minimal evaluation presentation.

The W map on S sees at least 6h independent output vectors (all 6 rows times the h independent bottom inputs J0, using second-column operators). Its kernel on S contains DJ0, of dimension k≥h+5 by strong normalization. Hence s≥7h+5. Let O be the output span of W columns outside S, with dim O≤R−s. Let Wbar be the W map on S followed by output quotient by O; Kbar=ker Wbar has dimension ≤R−48 since W is onto and dim O≤R−s.

## Shift-disagreement lower and matched upper

For every row block l, output/input block q, 0≤i<a_l and 0≤j≤a_q, the following two preimages have the same Wbar image e_(l,i)⊗u_(q,j):
- T^j X_(l,i,q), using the second-column operator for physical row (l,i) applied to the bottom-input form u_(q,0);
- T^i Y_(l,q,j), using the top-input form u_(q,j) multiplied by the fixed common first-column diagonal and block amplitude c_l.

Their differences lie in Kbar; thus the  [e_(l,i)⊗u_(q,j+1) − e_(l,i+1)⊗u_(q,j)] for i<a_l−1, j<a_q lie in Wbar T Kbar. Before quotient these are independent path edges along separate antidiagonals in separate blocks. Their number is (6−b)·6. Therefore
  dim Wbar T Kbar ≥ 6(6−b) − (R−(7h+5)) .

On the other hand DJ0 is spanned by the pair-block weighted polynomial spaces c_l c_q · polynomials of degree ≤ a_l+a_q−1. For unordered pairs (l,q) the product spaces are identical up to the shared fixed diagonal. Applying T enlarges each polynomial space by at most one dimension. As DJ0⊂Kbar, this gives
  dim Wbar T Kbar ≤ (R−48) − (h+5) + b(b+1)/2 .

For h=7,b=1 these are 84−R and R−59. For h=8,b=2 these are 85−R and R−58. Both force R≥72. Thus for any decomposition with R≤71, this common quotient kernel has dimension at most one under every strongly normalized first-column chart.

The remaining global gap is to exclude the common-kernel dimensions 0 and 1 at R=68 (or better); this proof gives no restriction on those two cases.
