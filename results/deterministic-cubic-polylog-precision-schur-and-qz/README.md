# Deterministic cubic-time Schur and QZ at polylogarithmic precision

27 December 2026. For arbitrary complex contractions $A, B \in \mathbb{C}^{n \times n}$ ($\|A\|, \|B\| \le 1$, including defective, highly nonnormal matrices and singular pencils with $\det(A - \lambda B) \equiv 0$) and tolerance $0 < e < 1/2$, we give an unconditional deterministic algorithm using:

- **$\widetilde O(n^3)$ bit work** (suppressing powers of $\log(n/e)$),
- **$O(\log^{24}(n/e))$ working bits per real component** on a fixed absolute dyadic grid,

returning dyadic $Q, T$ with $T$ literally upper triangular and $\|Q^* Q - I\|, \|A - Q T Q^*\| \le e$ (for Schur), or dyadic $U, V, S, T$ with $S, T$ literally upper triangular and $\|U^* U - I\|, \|V^* V - I\|, \|A - U S V^*\|, \|B - U T V^*\| \le e$ (for QZ). Reading and initially rounding longer inputs costs extra. No randomness, confinement promise, eigengap, regularity condition, or exact real-field / long-integer oracle is used.

The paper presents two unconditional bounds and a self-contained square multiplication derivation:

1. **Intermediate bound ($\widetilde O(n^{a + 2/a})$ for each fixed available integer square multiplication exponent $2 < a \le 3$, Sections 2 to 7):** A single-scale secant bisection radius search makes the long-path cross coupling $C_m$ compressible to numerical rank $\widetilde O(N / m)$ via a tilted Cauchy-Binet determinant bound on the path projection matrix $P = B(B^* B)^{-1} B^*$. Caching path data across $K = \lfloor N^{1 - 2/a} \rfloor$ adaptive one-column reflector deflations saves $1 - 2/a$ over the sequential $\widetilde O(n^{a+1})$ bound of [deterministic-logarithmic-precision-nonnormal-schur-and-qz](../deterministic-logarithmic-precision-nonnormal-schur-and-qz/README.md).
2. **Cubic bound ($\widetilde O(n^3)$, Section 9):** Simultaneous trimmed radius selection compresses $C_d^0$ to rank $\widetilde O(N/d)$ at every dyadic length $d \le m = \Theta(N^{0.29})$ simultaneously. Fixed base endpoint maps (`(6)`), one-shot augmented cores (`(7)`), projected continuation (`(8)`), and bottom-up all-site load condensation (`(9)`) eliminate all growing-width dense products, reducing each adaptive test to $\widetilde O(N^2)$ with $K = \lfloor N^{2/5} \rfloor$ and $a = 12/5$.
3. **Self-contained $a = 12/5$ derivation (Section 10):** Elementary deterministic derivation of fixed square integer matrix multiplication at exponent $12/5$ via the Coppersmith-Winograd $q = 6$ tensor seed and a deterministic Salem-Spencer / Behrend induced matching, avoiding any reliance on contemporary exponent records or rectangular matrix multiplication theorems.

- [Main proof, fixed-point error ledgers, cubic refinement and a = 12/5 derivation](PROOF.md)
- Exact checks: run `bash replay.sh` to verify `SHA256SUMS` and compare `python3 -IB verify.py` byte-for-byte against `verified.txt` (exact rational/integer checks of tilted projection minors, path updates, order-8 rational filter, complex twists, reflector and singular pencil repair, 160-bit rounded merges at a defective pole, cached dependent updates `(6)-(8)`, all-site loads `(9)`, trimmed simultaneous search, and every CW seed Laurent coefficient through degree zero; refuses `-O` and `-OO`).

Scope and limits: this is a normwise backward Schur and QZ theorem. It does not establish deterministic pseudospectral shattering, a conditioned eigenbasis, or resolve [Simons Problem 3.1](https://arxiv.org/abs/2602.05394v3) for shattering. The proof uses conservative polylogarithmic guard powers ($O(\log^{24}(n/e))$ bits) and gives no practical crossover; the verifier tests finite identities and regressions rather than benchmarking an end-to-end solver.
