# Sparse linear systems with spectral outliers: doubly-exponential Chebyshev and Loewner-Heinz ridge chains (KE-01 / Simons Problem 2.5)

Self-contained exact-arithmetic proofs and deterministic standard-library
verifier advancing OpenProblemsInNLA KE-01 (Simons Workshop 2026, Problem 2.5:
solving nonsingular sparse $n \times n$ linear systems with $k$ outlier singular
values and tail ratio $\sigma_{k+1}(A)/\sigma_n(A) \le \kappa$ in
$\widetilde{O}(k^{\omega_0} + N\kappa)$ operations).

## Main results

For every nonsingular sparse $A \in \mathbb{R}^{n \times n}$ with $N = \operatorname{nnz}(A)$,
$b \in \mathbb{R}^n \setminus \{0\}$, $\varepsilon \in (0, 1/2)$,
$\sigma_{k+1}(A)/\sigma_n(A) \le \kappa$, and any fixed attained matrix
multiplication exponent $\omega_0 > 2$, every algorithm below runs in exact
Real-RAM arithmetic (no square roots, transcendental functions, or Gaussian
samplers) and outputs $\hat{x}$ with $\|A\hat{x} - b\|_2 \le \varepsilon \|b\|_2$
with probability at least $0.99$ ($\widetilde{O}$ hides only a fixed power of
$1 + \log(n\kappa_2(A)/\varepsilon)$):

1. **Unconditional sub-$O(Nk)$ arbitrary-sparsity primal-dual solver (Theorem 1):**
   $$\widetilde{O}\!\left(k^{\omega_0} + \kappa\sqrt{n}\,N^{3/4} + \kappa\sqrt{n}\,k^{3/2}\right)$$
   with no row/column degree assumption, no flat-tail assumption, no $n^{o(1)}$
   overhead, arbitrary $\kappa \ge 1$, and arbitrary $\kappa_2(A)$. Breaks the
   $O(Nk)$ Krylov/Holden barrier whenever $k \gg \kappa\sqrt{n}\,N^{-1/4}$.
2. **Doubly-exponential fixed-operator Chebyshev ridge chain (Theorem 2, $p = 1$):**
   $$\widetilde{O}\!\left(k^{\omega_0} + N\kappa + \kappa\sqrt{\frac{n}{k}}\bigl(\min\{W_k(A), W_k(A^\top)\} + k^2\bigr)\right),$$
   where $W_k(A)$ is the sum of the $k$ largest row supports of $A$. Eliminates
   the $n^{o(1)}$ overhead of Liu-Nguyen-Peng-Yang (2026) via a fixed SPD
   rational Chebyshev chain along a doubly-exponential subsequence of a
   power-of-4 geometric ridge grid (depth $O(\log\log n)$, constant $C_0 = 16$,
   overhead $O(\log^4 n)$), static-index query-lazy active vectors, zero-floor
   Rademacher JL ridge-score estimation, Markov $K$-draw sampling, and
   sparser-orientation selection.
3. **Loewner-Heinz powered ridge chain with exact rational quadrature (Theorem 3, fixed $p \ge 2$):**
   $$\widetilde{O}\!\left(k^{\omega_0} + N\kappa + \kappa\left(\frac{n}{k}\right)^{\frac{1}{2p}}\bigl(W_k(A) + \min\{W_k^{(p)}(A) + \tfrac{k}{n}S^{(p)}(A),\, kN\} + k^2\bigr)\right),$$
   compressing the endpoint ridge via implicit $p$-th power leverage sampling,
   Loewner-Heinz operator monotonicity ($t \mapsto t^{1/p}$), and an exact
   rational Poisson-summation trapezoidal quadrature $R_p(x)$ for $x^{-1/p}$.
4. **Complete KE-01 closure regimes (Theorem 4 and Corollaries 4.1 to 4.3):**
   - **All bounded-degree matrices ($d = \operatorname{polylog}(n)$, $\kappa = O(1)$, arbitrary $\kappa_2(A)$):**
     attains the exact KE-01 target $\widetilde{O}(k^{\omega_0} + N)$ for every
     attained $\omega_0 > 2$.
   - **100% of the uniform-sparsity $(d, k)$ exponent plane ($d = n^x, k = n^y$, $0 \le x, y \le 1$, $\kappa = O(1)$):**
     attains the exact KE-01 target $\widetilde{O}(k^{\omega_0} + N)$ for every
     $\omega_0 \ge 2.4$ (using only $p \in \{1, 2\}$).
   - **At the current record exponent $\omega_0 = 2.371339$:** cuts the worst-case
     exponent excess over KE-01 across $[0,1]^2$ by $14.8\times$, from
     $\frac{3 - \omega_0}{2\omega_0} \approx 0.13255$ down to
     $\frac{12 - 5\omega_0}{8\omega_0 - 3} \approx 0.00897$.

## Scope and open status

- Universal KE-01 for arbitrary sparse matrices, arbitrary $\kappa \ge 1$, and
  all $\omega_0 > 2$ remains open; Section 7 isolates the exact three remaining
  obstructions (the $\omega_0 < 2.4$ medium-density sliver, $\kappa k^2$
  endpoint coupling at large $\kappa$, and simultaneously heavy-row/heavy-column
  non-uniform matrices).
- The standard-library verifier checks all ten algebraic, quadrature,
  Loewner-Heinz, $p$-hop, solver, and phase-diagram test suites; the asymptotic
  theorems rest on the proofs in `PROOF.md` and the cited external primitives
  `(P1)` to `(P3)`.

## Files

- `PROOF.md`: complete self-contained proof of Lemmas 2.1 to 5.3, Theorems 1 to
  4, Corollaries 4.1 to 4.3, and Section 7 barrier analysis.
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
