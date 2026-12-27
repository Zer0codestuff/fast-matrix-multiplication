# HODLR matvec query complexity: universal nonlocal split and fourth-moment peeling (RE-03)

Self-contained proof and deterministic standard-library verifier settling the
accuracy dependence of OpenProblemsInNLA RE-03 (SODA 2025 Problem 1.1: optimal
matrix-vector query complexity of HODLR low-rank approximation) and closing the
problem up to universal constants for every $\varepsilon \le 1 / \log_2 L$.

## Main results

For $n = 2^L k$ with $L \ge 2$, $0 < \varepsilon < 1/2$, and $q_*(n, k, \varepsilon)$
the minimax number of exact matrix-vector queries ($x \mapsto Ax$, $y \mapsto A^\top y$)
required by a randomized algorithm to output a proper HODLR matrix $B \in \mathcal{H}_{n,k}$
with $\|A - B\|_F \le (1 + \varepsilon)\,\mathrm{OPT}(A)$ with probability at least $0.99$:

1. **Nonadaptive proper-HODLR upper bound (Theorem 1):**
   $$q_*(n, k, \varepsilon) \le 10^{16} \min\!\left\{n,\; k L \log_2 L + \frac{k L}{\varepsilon} + \frac{k}{\varepsilon^2}\right\}.$$
   This eliminates the $k L / \varepsilon^2$ term from our earlier package
   (`results/hodlr-matvec-query-two-sided-estimator/`) with no $\log(1/\varepsilon)$
   factor.
2. **Exact closure for $\varepsilon \le 1 / \log_2 L$ (Corollary 2):**
   Combined with Holden's cited lower bound $q_* \ge c \min\{n, k L / \varepsilon + k / \varepsilon^2\}$,
   $$q_*(n, k, \varepsilon) = \Theta\!\left(\min\!\left\{n,\; \frac{k L}{\varepsilon} + \frac{k}{\varepsilon^2}\right\}\right) \qquad \text{for all } \varepsilon \le \frac{1}{\log_2 L},$$
   with universal constants, showing adaptivity helps by at most a constant
   factor in this regime. Across all $0 < \varepsilon < 1/2$, the upper/lower
   ratio collapses to at most $C(1 + \varepsilon \log_2 L)$.
3. **Complete reduction to constant accuracy (Theorem 3):**
   For every $0 < \varepsilon \le 1/4$,
   $$q_*(n, k, \varepsilon) \le 3\, q_*(n, k, 1/4) + C\!\left(\frac{k L}{\varepsilon} + \frac{k}{\varepsilon^2}\right),$$
   yielding $q_*(n, k, \varepsilon) = \Theta(\min\{n, q_*(n, k, 1/4) + k L/\varepsilon + k/\varepsilon^2\})$
   given Holden's lower bound. The entire $\varepsilon$-dependence of RE-03 is
   settled; only the constant-accuracy factor $q_*(n, k, 1/4) \in [c\min\{n, kL\}, C\min\{n, kL\log_2 L\}]$
   remains open.

## Key proof ingredients

- **Critical-subspace localization (Section 2):** after $O(k L / \varepsilon)$
  queries via the two-sided block estimator `(P2)`, every block $b$ can only
  lose energy to noise inside known subspaces $U_b, V_b$ of dimension
  $D_b \in [2k, 4k/\varepsilon]$, with Ky Fan $(k, 2)$-norm truncation control
  (Lemmas 2.1 to 2.3).
- **Universal nonlocal minimax split (Section 3, Proposition 3.2):** using a
  capped quadratic-linear tree potential $\phi_d$ (Lemma 3.1), spectral
  layer-cake integration, and Sion's minimax theorem, constructs a single
  residual-independent nonlocal linear split $F_b(Z) + G_b(Z) = Z$ across all
  levels simultaneously whose total weighted forward/transpose noise satisfies
  $\sum_b w_b \sum_Z (\|R^\top F_b(Z)\|_F^2 + \|R G_b(Z)^\top\|_F^2) \le 9 \|R\|_F^2$
  for every $R \in \mathbb{R}^{n \times n}$, removing the factor $L$.
- **Fourth-moment doubly-exponential peeling (Sections 4 and 5, Theorem 5.1):**
  learns the row/column noise quadratic forms from $O(\log\log(1/\varepsilon))$
  independent width-$10K$ sketches (Lemma 4.3), peels heavy directions along
  the tower $y_m = 2^{2^m}$ using a fourth-moment hypercontractive bound
  (Lemmas 4.1, 4.2 and Corollary 4.4), and sums over relative-drop labels to
  eliminate both $L$ and $\log(1/\varepsilon)$ in the Ky Fan $(k, 2)$ norm.

## Scope and open status

- Constant-accuracy RE-03 ($q_*(n, k, 1/4)$ between $k L$ and $k L \log_2 L$)
  remains open; the $\log_2 L$ factor enters only through the pilot `(P1)` from
  `results/hodlr-matvec-query-two-sided-estimator/PROOF.md`.
- Corollary 2 and the lower half of Theorem 3 cite Holden's lower bound without
  reproving it.
- The verifier tests finite instances of all constants, inequalities, minimax
  splits, fourth-moment identities, and peeling partitions (43,864 assertions);
  the analytic proof rests on `PROOF.md` and the quoted statements `(P1)`, `(P2)`.

## Files

- `PROOF.md`: complete proof of Theorems 1 and 3 and Corollary 2.
- `verify.py`: deterministic Python 3 standard-library verifier (rejects `-O`
  and `-OO`).
- `replay.sh`: checks `SHA256SUMS`, confirms `-O`/`-OO` rejection, and replays
  `verify.py` byte-identically against `verified.txt`.
- `verified.txt`: captured exact output of `python3 -IB verify.py`.
- `SHA256SUMS`: SHA-256 digests of all package files.

## Verification

```sh
bash replay.sh
```
