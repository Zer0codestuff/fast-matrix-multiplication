# Independent release review

Date: 1 January 2027 UTC

Assessment: **9/10, pure combinatorial topology.** The source resolves the minimum-independence conjecture of Chudnovsky–Nevo in the negative, with an unbounded-factor separation and a fixed-dimension asymptotic coefficient refutation. It does not settle the existence of some positive linear independence lower bound for each fixed dimension, nor does it provide a measured computational or hardware improvement.

## Scope and proof audit

- The cross-polytope boundary is a flag sphere; stellar subdivision of an edge preserves both the underlying space and flagness by the literal link formula. In the complementary graph, the subdivision adds one old pair and a new vertex adjacent exactly to the union of the two previous neighborhoods. For a triangle-free complement, failure is equivalent to an old endpoint path of length two or three.
- The support/time invariants are preserved by every step, even in an intermediate graph that has already acquired a triangle. A failing step in a girth-at-least-six support graph forces a shortest old support path of length exactly five. Equality in the support-walk length bound implies exactly two distinct internal auxiliary supports and three actual joining edges, with no repetitions. The timing condition is exactly an alternating local-maximum pattern around a six-cycle. The reverse implication follows directly by choosing the last peak; monotone complement edge additions preserve any earlier failure. Ordering by smaller endpoint excludes that pattern. The original antipodal complement edges certify independence at least two, and a flag sphere cannot have a complete graph.
- A bipartite graph with no four-cycle has girth at least six. Retaining any prescribed number of edges from a maximizing witness gives the full exact interval with independence two. The classical asymptotic for the bipartite four-cycle-free extremal cardinality is used only as a cited black box.
- The capped-prism part is a literal abstract simplex triangulation. Barycentric splitting proves coverage and shared-face compatibility; cliques project to a single face, and repeated projections at the two layers can occur only at the pivot. Caps attach only to their own boundary layers, yielding a sphere and preserving flagness. Any independent set has at most two vertices per layer; selecting a cap excludes its adjacent layer, so its total size is at most twice the layer count. Each additional stellar subdivision increases independence by at most one. Taking the number of layers to infinity at fixed dimension gives the stated coefficient, and then increasing dimension gives the factor tending to zero.

## Current primary literature

- Exact conjecture: Chudnovsky and Nevo, *Stable sets in flag spheres*, European Journal of Combinatorics 110 (2023), 103699, Conjecture 1.1, [original author PDF](https://web.math.princeton.edu/~mchudnov/flagstable.pdf), [published article](https://doi.org/10.1016/j.ejc.2023.103699).
- [Newman, arXiv:2311.08499v1](https://arxiv.org/html/2311.08499) restates this minimum conjecture and treats unbounded chromatic numbers of flag 3-spheres, a different statement.
- [Shah, arXiv:2606.16109v2](https://arxiv.org/html/2606.16109v2) explicitly disproves the same authors' Conjecture 4.1 on the opposite maximum-independence extremum. [De Loera et al., arXiv:2608.05568](https://arxiv.org/pdf/2608.05568) also studies that maximum, not the minimum here.
- [Ma and Yang, Forum of Mathematics, Sigma 13 (2025), e154](https://doi.org/10.1017/fms.2025.10100), equation (1.1), confirms the classical z(d,C4) cardinality asymptotic used in the corollary.

Targeted current direct primary searches, including exact minimum-conjecture, ordered edge-subdivision, and flag-prism counterexample terminology, did not identify an equal-scope result. This is a conservative current novelty screen, not an assurance of exhaustive literature coverage.

## Reproducibility

Authoritative immutable V3 source manifest SHA-256: `519c07973101a1e4e9e0377f70c087e3636deb5fae3f007442c8462eee682291`. All four source-file hashes independently verified. Independent Mac standard-library replay `set -o pipefail; python3 -B verify.py | cmp - verified.json` returned exit 0, byte identical. The transcript records 4,081,425 finite control visits/checks (categories need not be disjoint), including 50,706 order trials, 43,200 exhaustive annotated six-cycle orders, 290,492 subdivision steps, 1,568,550 complement triangle checks, 1,052,684 literal prism ridge incidences, and 17,408 actual all-subset flag checks. These are exact finite controls alongside, not in place of, the general proof. Earlier V1 and V2 originals remain intact.
