# Strict polynomial-time improvement for tree tensor network approximation and an SSE barrier

27 December 2026. This resolves [Simons Workshop 2026 Problem 6.1](https://arxiv.org/html/2602.05394#S6.SS1) on every nontrivial tree tensor network (including Tensor Train, Tucker, and arbitrary trees with or without unindexed internal vertices) and explains why rank-independent savings cannot beat $(m - 1)$ under the Small Set Expansion Hypothesis.

Let $p = m - 1$ be the number of edges in an $m$-node tree tensor network with prescribed integer bond capacities $r_e \ge 1$, $R = \max_e r_e$, and optimal squared Frobenius approximation error $E = \min_{Y \in S} \|A - Y\|_F^2$ for an explicit real tensor $A$.

- **Theorem 1 (Deterministic polynomial-time strict improvement for every nontrivial tree):** For every tree with $p = m - 1 \ge 2$ edges, a deterministic polynomial-time algorithm using ordinary matrix SVDs returns a feasible network tensor $X \in S$ (with no rank increase) satisfying

$$
\|A - X\|_F^2 \le \left(p - \sum_{j=1}^{\lfloor p/2 \rfloor} \frac{1}{r_{e_j} + 1}\right) E \le \left(p - \frac{\lfloor p/2 \rfloor}{R + 1}\right) E,
$$

  where $e_j$ is the first of two distinct pendant edges removed in round $j$ by testing the $r_{e_j} + 1$ leave-one-out subspaces of its top $r_{e_j} + 1$ singular vectors paired with an optimal SVD on the second leaf. For rational inputs, a deterministic polynomial-bit implementation using rational Jacobi rotations achieves at least half the displayed saving (with exact recovery when $E = 0$). Strict inequality is impossible only in the trivial cases $E = 0$ or $m \le 2$. The local $(2 - 1/(r+1))$ bound is sharp on tied Hadamard singular bases.
- **Theorem 2 (Conditional SSE barrier against rank-independent improvements):** Under the regular-graph Small Set Expansion Hypothesis (polynomially bounded degree, including simple graphs) and $\mathrm{P} \ne \mathrm{NP}$, for every fixed $p \ge 2$ and $0 < \epsilon < p - 1$, no deterministic polynomial-bit algorithm can guarantee approximation factor $p - \epsilon$ uniformly over all ranks and $p$-edge trees (already for binary tensors on indexed stars, including 3-mode Tensor Trains at $p = 2$, and via a Vandermonde-tagged construction for ordinary unindexed-core Tucker at every fixed $p \ge 5$). Under $\mathrm{NP} \not\subseteq \mathrm{BPP}$ the same excludes randomized expected guarantees.
- **Theorem 3 (Companion RE-02 HSS result for a single unknown sibling level):** In the [OpenProblemsInNLA RE-02](https://raw.githubusercontent.com/ajt60gaibb/OpenProblemsInNLA/main/randomized-and-low-rank-approximation/RE-02/README.md) black-box matvec model ($N = 2^{L+1} k$), a randomized polynomial-arithmetic algorithm using at most $421 k$ matvecs (independent of depth $L$) recovers a single unknown sibling-level rank-$k$ model plus arbitrary leaf diagonals with expected squared error at most $18216 L$ times the squared noise energy, using leaf-constant commutator tagging to annihilate arbitrary leaf diagonals.

## Reproduction

- [Complete proof of Theorems 1, 2 and 3, rational-bit SVD analysis and scope](PROOF.md)
- Exact checks: run `bash replay.sh` to verify `SHA256SUMS` and compare `python3 -IB verify.py` byte-for-byte against `verified.txt` (`3,289,433` exact scalar certificates including `60,579` strict Cauchy branch cases, `84` rotated two-cut certificates, sharp tied Hadamard examples at $t = 2, 4, 8, 16$, `14,559` indexed-star SSE union checks, `196` Vandermonde Tucker tag positions with all pairs and triples, rational rotation constants, and exact HSS commutator sketches across all three depths; refuses `-O` and `-OO`).

Scope and limits: Theorem 2 is conditional on the Small Set Expansion Hypothesis and $\mathrm{P} \ne \mathrm{NP}$ (or $\mathrm{NP} \not\subseteq \mathrm{BPP}$ for randomized algorithms) and applies to growing ranks; it does not rule out better fixed-rank or structured-tensor algorithms. Theorem 3 covers the single unknown sibling-level union and leaves OpenProblemsInNLA RE-01 and unrestricted RE-02 open.
