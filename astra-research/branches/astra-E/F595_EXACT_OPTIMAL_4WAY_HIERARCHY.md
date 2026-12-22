# F595. F593 is optimum in the entire permuted two-level rank7/classical hierarchy

For the F589/F590 natural mask, consider 4×4 block packets obtained by (i) independently permuting the four physical prefix index labels on the three axes, (ii) an exact full rank7 or classical top dyadic stanza, (iii) independently choosing any full rank7 or classical inner dyadic stanza for each surviving top term. Project the two-digit physical masks throughout and pay each surviving suffix product. This is a hierarchical subfamily of arbitrary exact 4×4 coefficients; not claimed equal to them. **Exact optimal exponent in this subfamily:** (1/2) log2(rho) where rho=(45+sqrt(1345))/2, attained by F593.

The 1,196 full rank-seven support multisets from F589 are exhaustive via de Groote; add one classical. Labeled inner coefficients may vary with outer term and support state. Their symbolic zero patterns suffice for the physical support propagation after two digits, since each factor coefficient at a given block pair is the product of those two local coefficients and original forbidden blocks are removed. A nonzero projected combined form again has exact union suffix support; positional independence is as in F590. Index permutations are arbitrary S4 independently on all axes (all 24³ choices), and the code optimizes all 1,197 inner patterns independently per top product. This handles ordinary per-subproduct swaps as part of the full support atlas; it does not permit arbitrary post-packet recompression or alternative nonhierarchical decompositions.

In field Q(sqrt(1345)), take positive phase weights by count of previous markers, multiplied by 3060:

    weight       desired rho*weight
    3060         68850 + 1530 sqrt(1345)
    -595+85√1345 43775 + 1615 sqrt(1345)
    -950+74√1345 28390 + 1190 sqrt(1345)
    750+6√1345   20910 + 510 sqrt(1345)

These are the Perron weights of the actual F593 eight-state transition matrix (reachability from root is four states; the other rows feed those). F595_exact_stride2_hierarchical_bound.cpp is an exact integer-pair arithmetic exhaustive evaluator: signs of a+b√1345 are decided by signs and squared integers; no float. Each phase performs 24³*1,197=16,547,328 outer/permutation evaluations, with exact optimal inner cost on each outer term via memoized support transition labels. All 132,378,624 total cases give minimum equal to the displayed desired value on each q, proven against the actual expanded stencil recipes that attain it. The optimizations split independently in each term, so no policy missed by inner-witness tie choices. Logs F595_STRIDE2_EXACT_ALL_REPRESENTATIVES.txt and F595_STRIDE2_EXACT_REMAINING_PHASES.txt report *zero* choices below the relevant row target for every phase.

These per-row bounds give a repeated-packet lower by direct monotonic induction in the number of two-level packets, even if each packet policy varies with phase/size/history. The final scalar or one-bit tail only changes a constant (every live phase has positive cost). Thus F593 optimum is exact for this widened matched 4×4 class. This theorem alone does not permit a mixture of arbitrary dyadic (length 1) and arbitrary two-level choices under these same weights; F602 separately verifies a larger mixed-architecture target with different weights explicitly.
