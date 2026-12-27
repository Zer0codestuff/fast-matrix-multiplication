# Strictly subcubic deterministic backward Schur and QZ at finite precision

27 December 2026. Unconditional deterministic backward-stable Schur decomposition for arbitrary complex contractions $A \in \mathbb{C}^{n \times n}$ and QZ decomposition for arbitrary (including singular or identically zero) complex pencils $(A, B)$ with $\Vert Q^*Q - I \Vert, \Vert A - QTQ^* \Vert \le e$ (and analogously for $U, V, S, T$ in QZ), using $\log^{O(1)}(n/e)$ working bits per real scalar including accumulators.

**Main bit-complexity bounds:**

```math
\widetilde O\!\left(n^{1 + a - x} + n^{1 + x(g + 1/2)}\right), \qquad x = \frac{a}{g + 3/2},
```

where $a$ is an admitted short-integer square matrix-multiplication exponent and $g = \omega(1, 1/2, 1)$ is an admitted half-width rectangular exponent:

- **2026 tensor bounds ([Amanov, van den Berg and Zuiddam, arXiv:2610.30054](https://arxiv.org/abs/2610.30054), $a \to 9/4$, $g \to 2$):** $\widetilde O(n^{73/28 + \eta})$ for every fixed $\eta > 0$ (e.g., $\widetilde O(n^{2.608})$).
- **Pre-2026 bounds ([Alman et al., arXiv:2404.16349v2, Table 1](https://arxiv.org/pdf/2404.16349v2), $a = 2.37134$, $g = 2.04278$):** $\widetilde O(n^{2.702})$.

This breaks the cubic bit-complexity barrier deterministically at finite polylogarithmic precision with no conditioning promise, no separation oracle, no randomization, and no unit-cost arithmetic on long integers, improving on the repository's unconditional cubic solvers ([deterministic-cubic-polylog-precision-schur-and-qz](../deterministic-cubic-polylog-precision-schur-and-qz/README.md) and [deterministic-cubic-logn-log-precision-schur-and-qz](../deterministic-cubic-logn-log-precision-schur-and-qz/README.md)).

Key ingredients:

1. **Reusable circle solver with subtree-average queries and simultaneous recovery (§3-§4):** Uses the block-tridiagonal positive Laurent Markov factorization, dyadic angular Schur elimination with Poisson trace dimension bound $\sum d = \widetilde O(m)$, and a single eigendecomposition of the node sum $G$ to either immediately certify a small near-null space $S$ or lock the determinant-potential batch search inside a $k$-dimensional compression $U$ ($\widetilde O(k^2)$ per subtree query, $\widetilde O(m^a)$ simultaneous recovery, total batch cost $\widetilde O(m^a)$).
2. **Block simultaneous transversality without quadrature (§5):** Inserts $p \approx \sqrt{h} / L^6$ disjointly supported signed columns at once via balanced recursive partitioning and decoupled predictable martingale sign selection, closes the last $L^{20}$ ranks via a deterministic 3-of-4 quadtree avoiding monotone planar rational curves, and propagates projectors over a balanced binary tree with rectangular matrix multiplication in $\widetilde O(m k^{g + 1/2})$.
3. **Exponent-1 circle repair and geometric subdivision (§6-§7):** A single low-rank repair $A' = A + \tau U Y X^{-1} S^*$ of norm below $t/100$ guarantees $\sigma_{\min}(F') \ge 2^{-b - 5 L^{40}}$ across the whole circle with linear exponent $1$ in $t = 2^{-b}$, keeping bit precision polynomial in $L = \lceil \log_2(2^{100} n / e) \rceil$ across all $O(\log(n/e))$ levels.

- [Full proof, precision ledger and amortization analysis](PROOF.md)
- Exact checks: run `bash replay.sh` to verify `SHA256SUMS` and compare `python3 -IB verify.py` byte-for-byte against `verified.txt` (`3,245` exact integer/rational and 288-bit fixed-point checks across `85` groups, including nonzero and zero singular pencils, exact saddle-matrix identities, balanced jump associativity, and whole-segment planar clearance; refuses `-O` and `-OO`).

Scope and limits: this is an asymptotic complexity theorem with large polylogarithmic working precision and impractical constants. It produces backward-stable Schur and QZ decompositions and does not resolve the stronger global shattering / eigenbasis-conditioning question of [Simons workshop v3, Problem 3.1](https://arxiv.org/html/2602.05394v3). The finite checker validates algebraic identities and small backward certificates rather than implementing or benchmarking the full asymptotic algorithm.
