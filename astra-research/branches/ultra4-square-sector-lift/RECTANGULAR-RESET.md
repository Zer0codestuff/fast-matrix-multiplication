# Independently checked shrinking cores; no square restoration yet

The primary public Perminov registry snapshot names 7×8×8/306 Q and 3×4×4/38 Z. The local copies below are the primary coefficient files, read as data only, not executed:

- [7×8×8 tensor data](https://raw.githubusercontent.com/dronperminov/FastMatrixMultiplication/master/schemes/known/tensor/7x8x8_tensor.mpl), SHA-256 `df2af805774aef4cb091e0370c78a4d5270b0465db6cd589da03be09c67e371e`.
- [3×4×4 coefficient data](https://raw.githubusercontent.com/dronperminov/FastMatrixMultiplication/master/schemes/known/alpha_tensor/3x4x4_m38_Z.json), SHA-256 `5e69422794f69c6fc1911ecda021a909fd8391a7939e131b5c6a360dfb1870e8`.

Every Brent coefficient passes for both inputs (200,704 and 2,304 respectively). The Maple input is restricted by a numeric coefficient parser. The JSON third factor is already in trace order, as verified independently of any text formulas.

In the product-aligned 8³ chart, coarse leaves 1, 3 and 5 see the 3×4×4 fine row cut; the other four retain the 4³/48 kernels. Replacing just leaf 1's 41-term fine cut by the verified 38 produces a 7×8×8/318 Q corner. Replacing all three produces `4·48+3·38=306`. All 200,704 coefficients per new corner were checked exactly on each of the two source families. These are native-core variants of a known rectangular count, not a new rectangle or square record.

The 318 corners have fixed-palette visible cross kernel dimensions (6,6), while the two 306 cases and the published primary 306 have dimensions (0,0), certified over Q by their full native paired ranks mod 65521. If all repairs are doubly invisible, they do not help the cross equations. The old visible restored factors then lie in spatial subspaces of dimensions at most those nullities. Their map on the middle space has rank at most 36 or zero, respectively, and the desired restored 8×8 corner has rank 64 as a middle contraction map. Thus at least 28 doubly invisible repairs are needed at 318, or 64 at 306, rather than the budgets 17 and 29. One-arm terms or visible changes are required.

Numerical complete 335-term starts were formed by exactly identifying the missing residual of each corner, fitting its compact span to 17 or 29 products, then freeing all factors in the entire square calculation. The independently evaluated squared errors after 1,000 whole-matrix iterations were approximately 7.057, 7.076, 19.244 and 19.500. There is no near-exact or exact square formula from these attempts. The source rectangle facts in this note are primary-source facts; the exact radius and lifting conclusions are from the local certificates.
