# Verified four-template profile addendum

Adding two physical four-path partitions and their mirrors to the
type-conditioned atlas gives exact outward pressure certificates
2.7550735 for rational30 F91, 2.7551331 for monic-seven30 and
2.75517095 for monic-seven32. The joint division-free rate can
therefore be quoted as O(n^2.755171) after coefficient overhead.
The greatest sufficient macro depth in these certificates is still
2^29, far from implementation feasibility. The three-layer
monic atlas instead gives explicit macro tests 2.7551409 and
2.7551782, with no numerical optimization in the verifier.

The exact dual checker only needs the vertices of each region where a
specific action is minimal. On the three verified profiles there are
37 distinct feasible vertices. This is equivalent to testing every
vertex of the full hyperplane arrangement, but avoids redundant
interval evaluations. No assertion about all-path tiling optimality
or a global matrix multiplication record follows.

Replay from integral-lita:

    python3 -B p4-directional-cross/certify_spectral_four.py
    python3 -B p4-directional-cross/certify_macro_policy.py p4-directional-cross/monic{30-k3-2.7551409,32-k3-2.7551782}.json

The construction uses the same fixed-shape singleton clustering
across polynomial lift positions as the two-layer proof. The
intended publication destination, if approved by the coordinating
parent, is Zer0codestuff/fast-matrix-multiplication. No publication
or push was performed.
