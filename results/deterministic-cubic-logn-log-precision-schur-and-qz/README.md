# Deterministic cubic Schur and QZ at O(log(n) log(n/e)) working precision

27 December 2026. For arbitrary complex contractions $A, B \in \mathbb{C}^{n \times n}$ ($\|A\|, \|B\| \le 1$, including defective, highly nonnormal matrices and singular pencils with $\det(A - \lambda B) \equiv 0$) and tolerance $0 < e < 1/2$, we give an unconditional deterministic algorithm achieving:

- **$\widetilde O(n^3)$ bit work** (suppressing powers of $\log(n/e)$),
- **$O(\log(n)\log(n/e))$ working bits per real component** (including guard bits: strictly at most $O(\log^2(n/e))$ everywhere, and linear in $\log(1/e)$ for fixed $n$),

returning dyadic $Q, T$ with $T$ literally upper triangular and $\|Q^* Q - I\|, \|A - Q T Q^*\| \le e$ (Schur), or dyadic $U, V, S, T$ with $S, T$ literally upper triangular and $\|U^* U - I\|, \|V^* V - I\|, \|A - U S V^*\|, \|B - U T V^*\| \le e$ (QZ). No randomness, confinement promise, eigengap, regularity condition, or exact real-field / long-integer oracle is used.

This slashes the working precision from $O(\log^{24}(n/e))$ bits in the repository's [polylogarithmic-precision cubic path algorithm](../deterministic-cubic-polylog-precision-schur-and-qz/README.md) down to $O(\log(n)\log(n/e))$ bits via five structural refinements:

1. **Single conditioning loss for a tree (§3.1):** Inserts every merge residual on surviving variables before elimination, reducing all descendant errors across a length-$M$ tree to a single constant-power conditioning loss $M^{6h}$ instead of depth-exponential amplification.
2. **Base-load condensation and single cutoff inverse (§4.1-§4.2):** Carries only base loads and pairings $(L, Q)$ along short paths and performs a single small inverse $Z_c = (I + Z Q_{UU})^{-1} Z$ at the cutoff $m$ to update both endpoints and probe loads.
3. **Long paths in raw dependent coordinates (§4.3):** Avoids repeated orthogonalization by keeping raw columns $V$ and treating local core errors as quadratic forms on $y_j = V^* x_j$ with two free outer variables controlling the full core $K_l$ even on $\ker(V)$.
4. **Exact dyadic binomial filter and bottom-up two-site projector (§5-§6):** Chooses $p$ as a power of two so $t_j$, $q_i = t_j^2(1 + i/p)$, and $a_i = (-1)^{i-1} t_j^2 \binom{2p}{p}\binom{p-1}{i-1}$ are literally exact dyadic rationals computable in $\le 4p$ bits without factorials; replaces top-down midpoint projector extraction with a bottom-up $(0, 1)$ two-site Schur complement $H_{0,1} = S_1 + S_{M-1}^{\mathrm{rev}}$.
5. **Dimension-scaled resolvent inheritance (§2, §6):** Uses $t_j = H^{-20} N_0^{-20j}$ ($N_0 = 2^{\lceil\log_2(2n)\rceil}$) so each geometric bisection level costs only $O(\log n)$ bits rather than $O(\log(n/e))$ bits, combined with the self-contained $a = 12/5$ elementary square multiplication derivation (§9).

- [Main proof, O(log(n) log(n/e)) precision ledgers and a = 12/5 derivation](PROOF.md)
- Exact checks: run `bash replay.sh` to verify `SHA256SUMS` and compare `python3 -IB verify.py` byte-for-byte against `verified.txt` (exact integer/rational checks of tilted minors, base loads `(2)-(5)`, raw dependent cores `(6)-(7)` with zero/repeated columns, exact dyadic binomial filter `(8)` without factorials, bottom-up `(0, 1)` two-site projector `(9)-(10)` on a defective matrix, all-site loads, singular pencil repair, 160-bit rounded merges, trimmed simultaneous search, $O(\log(n)\log(n/e))$ scale inequalities, and CW seed Laurent coefficients through degree zero; refuses `-O` and `-OO`).

Scope and limits: this is a normwise backward Schur and QZ theorem. It does not establish deterministic pseudospectral shattering, a conditioned eigenbasis, or resolve [Simons Problem 3.1](https://arxiv.org/abs/2602.05394v3) for shattering. Working precision remains $O(\log(n)\log(n/e))$ rather than $O(\log(n/e))$, and constants are large with no practical crossover.
