# Scalar annihilator screen excludes all archived B-tail 30→32 repairs

For an exact decomposition on a B-input hyperplane `b_* = 0`, write
A_i,W_i for the two fixed opposing legs and M for the missing B-slice.
Allow arbitrary B coefficients on the same n terms and up to k=32−n
new products, whose B factors are multiples of the eliminated
coordinate. This repair exists iff
    M + Σ_i x_i A_i W_i^T
has matrix rank at most k for some binary x. In fact rank at most k
allows a dyadic expansion of exactly that residual. We never infer
anything about repairs changing A/W of existing terms.

A necessary condition for a rank≤k completion is the existence of an
(8−k)-dimensional subspace of A-test directions u on which every
scalar condition
    u^T M ∈ span{ W_i : u^T A_i = 1 }
holds. Indeed any subspace contained in the left kernel of the
hypothetical residual works; the scalar screen permits a different x
for each u, so can safely be weaker than simultaneous solvability.
For case n=30 (k=2), there are 10,795 two-dimensional annihilator
choices on the A-factor coefficient side. Canonical generators
(0<a<b<a⊕b) enumerate each exactly once. Store for each the 63
nonzero directions in its orthogonal complement and intersect with
the complete scalar-failure set. Any survivors can be solved by
taking a basis of that six-dimensional orthogonal complement and
testing one simultaneous linear coefficient system. No solver
timeouts or data-dependent heuristic scores occur.

Across all 125,983 exact rank-33 source occurrences (D151/D166), the
rank-one physical one-color cuts of D207 generated 137,682 distinct
partial tapes of at most 31 slots. The 51,687 charts of 30 slots
were all checked: 39,899 from the original on-disk prefix and 11,788
from a full reproducible regeneration of the same stream. **Not
one** survived the scalar screen; in particular this excludes
arbitrary new A/W directions, not just D211's two extra dyads in
the ancestral span. Every tested partial is independently checked
to equal the target slice deletion by appending the four ordinary
missing terms and verifying the complete tensor.

Principal files: binary425_D231_scalar_screened_two_extra.cpp,
binary425-D231-scalar-screened-two-extra-{full,remainder}.log,
binary425_D207_low_rank_one_color_physical_projections.cpp and
binary425-D151-one-plus-two-restriction-final.log. The full code
also replays any would-be lift as 1,600 exact tensor coefficients.
This is binary matrix multiplications only; no absolute rank lower
bound, isolated historic priority, or public filing is asserted.
