# Release review

Conservative importance: **9/10, theoretical combinatorial complexity**.

This solves the exact restricted approximation question in Section 6 of
Adamson–Mertzios–Spirakis, SIROCCO 2026
(https://arxiv.org/abs/2511.20338, direct v1 PDF p. 12), not the preceding
path-snapshot lower bound in their Theorem 1. Their own construction
requires a full long path in an early snapshot, unlike the new
three-matching construction. The new proof gives exact value and
solution transformations, the sharp 2-vs-3 lifetime boundary,
pairwise-edge-disjoint perfect snapshots with cubic simple union, and
serialization into single activations with no repeated edge. New
positive-cost reductions cover every degree+1 palette, and three
perfect clique partitions for even palettes. Prior zero-cost hardness
for k>=3 is credited and is not the novelty. Conditional constant-factor
hardness is explicitly conditional on UGC, using the source problem
already cited in the direct primary paper.

The original source is preserved literally (source SHA256SUMS SHA
4e4bef37f01d057d7f3cd5af5ee02394f0eea7316cce954e26f044a91db31fe2).
Direct prior-art checks before and after the proof included exact
matching-snapshot/three-perfect-snapshot and degree+1 terminology,
arXiv and current public GitHub/CertXiv/Hexagon searches; no equal result
was found. The recent primary paper's general approximation and its
two-path-snapshot reduction remain the comparator. This is not a claim
of a new general approximation algorithm.

Exact verifier and a separate cold default-Python replay passed with
byte-identical evidence: 1,563,815 recorded literal controls/census
entries, 1,073 independent finite three-snapshot dynamic-programming
comparisons to both occurrence and serialized formulations, 51
exhaustive grid-optimum comparisons, 67,791 literal disjoint-row/column
certificates, 145,948 actual distinct edge activations in all-palette
clique synchronization fixtures, and the explicit perfect completion and
color-membership checks. The controls supplement the mathematical proof.

This is abstract graph coloring recourse, not a practical matching/cut
solver, GPU benchmark, LLM performance result, or hardware claim. No
alert requested for a result below 10/10.
