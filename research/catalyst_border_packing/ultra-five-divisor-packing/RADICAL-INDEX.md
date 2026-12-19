# Quantitative obstructions to arbitrary tensor catalysts

This checkpoint goes beyond aspect spectra and beyond matrix-product-sum catalysts. The proofs concern fixed matrix multiplication tensor resources, not unrestricted scalar rank, elapsed time, or the matrix multiplication exponent.

1. [Universal absence despite strict spectra](CATALYST-RIGIDITY.md). Four square products versus four packets perturbing their two widths by ±1 have identical variable dimensions. All strict aspect-moment tests favor the target in all orientations, but **no arbitrary border catalyst works**. The commutant must specialize with no dimension gain in one orientation, forcing reverse exact transport and hence packet equality, a contradiction.
2. [Unbounded catalyst size](CATALYST-RADICAL.md), sharpened by [the cross-commuting theorem](CATALYST-COMMUTING.md). For six n-square products versus six packets perturbing each of the three dimensions by ±1, every arbitrary border catalyst, if one exists, must have **all three concise dimensions at least 2n**. The base dimensions and spectral tests still pass. The independent small example MM(4,4,4) versus the cyclic three packets of shape (2,2,3) requires each catalyst mode to have dimension at least six. No existence claim.
3. [Sharp cross-commuting matrix-space bound](CATALYST-COMMUTING.md). Any two elementwise cross-commuting linear subspaces of Mat_d have smaller dimension at most floor(d²/4)+1, without assuming internal commutativity. An elementary torus limit and incidence counting prove the sharp bound over every field.
4. [Centroid dimensions and sharp radical examples](CATALYST-CENTROID.md). The common three-mode centroid is at most the square root of the product of mode dimensions. Explicit cyclic tensors of dimensions r²+r have square-zero centroid radicals of dimension r³ and attain the bound asymptotically. For catalysts whose pair commutants all equal the centroid, the lower bound on the largest mode strengthens to n^(4/3).
5. [No coordinate-monomial advantage from a pair-connected catalyst](CATALYST-RIGIDITY.md). Any such catalyst cancels from monomial border restrictions between matrix-product sums. This uses all allowed coordinate injections and Laurent valuations, not a prescribed laser partition.

The new radical-budget and cross-commuting proofs were independently reviewed. Replay all 31 standard-library certificates and check the new manifest:

    python3 -B run_radical.py
    shasum -a 256 -c RADICAL-CHECKPOINT.sha256

The [mixed-aspect checkpoint](ASPECT-INDEX.md) and its replay are preserved.
