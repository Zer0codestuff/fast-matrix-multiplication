# Radau IIA spectral disk through stage 300 and all-stage factor structure (IE-27)

Self-contained proofs and deterministic pure-Python standard-library verifier
advancing OpenProblemsInNLA IE-27 (Axelsson-Dravins-Neytcheva 2024, Conjecture 1:
spectral disk for the stage-parallel Radau IIA preconditioner).

## Main results

For every stage number $q \ge 2$, let $A_q$ be the $q \times q$ Radau IIA
Butcher matrix with nodes $0 < c_1 < \dots < c_q = 1$ (roots of
$P_q(2t-1) - P_{q-1}(2t-1)$), and let $D_q = A_q^{-1} = L_q U_q$ be its Crout
LU factorization ($L_q$ lower triangular, $U_q$ unit upper triangular),
$N_q = U_q - I$, $B_q = L_q^{-1}$, $r_q = \|N_q\|_2$:

1. **Computer-assisted certification for all 299 consecutive stages $2 \le q \le 300$ (Theorem 5.3):**
   For every $2 \le q \le 300$ (with no gaps, extending Holden's 66 certified
   stages $2..64, 80, 96, 128$) and every real $\mu > 0$,
   $$\|U_q - I\|_2 < 1 \qquad \text{and} \qquad \rho\!\left((I + \mu L_q^{-1})^{-1}(U_q - I)\right) \le \|U_q - I\|_2,$$
   proving IE-27 for all SPD matrices $M, K$ of arbitrary size and all $\tau > 0$
   across every stage $2 \le q \le 300$. Uses exact integer sign-change node
   bracketing ($2^{-280}$), 288-bit fixed-point Crout LU with contractive
   recovery (Lemma 6.1), rigorous a priori IEEE-754 binary64 error bounds
   (Higham Theorem 10.3 Cholesky + positive-vector Schur test), and shift-free
   overlap between the small-shift bound (Lemma 5.1) and the perturbed
   Loewner-order certificate (Theorem 5.2), with tightest overlap ratio
   $0.2561 < 1$ across all 299 stages.
2. **Hidden strictly upper triangular stochastic matrix and exact corner pivot (Theorem 2.2, all $q \ge 2$):**
   With $v_i = c_i R'(c_i)$ and $V = \operatorname{diag}(v_i)$, $C = V^{-1} D_q V$
   has exact Cauchy form (Lemma 2.1), $L_{qq} = q^2$ (hence $w_q = 1/q^2$), and
   $P = -V^{-1} N_q V$ is strictly upper triangular with strictly positive
   superdiagonal entries whose first $q - 1$ rows are probability vectors.
3. **Hermite polynomial representation and exact checkerboard signs (Theorem 3.1, all $q \ge 2$):**
   Characterizes every row of $B_q$ and $U_q$ via unique degree-$(q-1)$ Hermite
   polynomials $Y_k$, proving exact nonzero sign patterns
   $\operatorname{sgn}(U_{kj}) = (-1)^{j-k-1}$ ($j > k$),
   $\operatorname{sgn}(L_{ij}) = (-1)^{i-j}$ ($i \ge j$), and
   $\operatorname{sgn}((U^{-1})_{ij}) = (-1)^{j-i}$ ($j \ge i$).
4. **Uniform radius barrier $\|U_q - I\|_2 \to 1$ (Theorem 4.1, all $q \ge 2$):**
   Proves $r_q^2 \ge 1 - 1 / \sum_{i=1}^q P_{q-1}(2 c_i - 1)^2$ with explicit
   dyadic lower bound $\sum P_{q-1}(2 c_i - 1)^2 \ge 1 + \frac{2}{9\pi^2}\max(0, \lfloor\log_2(\sqrt{2}q/\pi)\rfloor)$,
   establishing $\liminf_{q\to\infty} r_q \ge 1$ so no uniform radius below $1$
   can hold.
5. **Uniform-in-$\mu$ real-eigenvalue bound (Theorem 7.1, all $q \ge 2$, all $\mu > 0$):**
   Every real eigenvalue $\lambda \in (-1, 0)$ satisfies
   $|\lambda| \le 1 - 1/\omega_H$ for every SPD $H$ with $HD + D^\top H \succeq 0$
   (with $H = \operatorname{diag}(w_i)$ admissible for all $q$).

## Scope and open status

- IE-27 for stage numbers $q > 300$ (both the spectral disk and $\|U_q - I\|_2 < 1$)
  remains open. Section 8 documents the remaining scale $1 - r_q \sim 1.15 q^{-1/2}$
  and why weighted Lyapunov, diagonal $H$, Euclidean accretivity, and real-only
  arguments fail.
- `verified.txt` records the exact full output of
  `python3 -IB verify.py --max-q 300 --jobs 4` across all 299 consecutive stages
  $2 \le q \le 300$ (~14 minutes on 4 cores; ~7 minutes on 8 cores).

## Files

- `PROOF.md`: complete proofs of Theorems 2.2, 3.1, 4.1, 5.2, 5.3, 7.1 and
  error-bound analysis (Section 6).
- `verify.py`: deterministic Python 3 standard-library verifier (rejects `-O`
  and `-OO`).
- `replay.sh`: checks `SHA256SUMS`, confirms `-O`/`-OO` rejection, and replays
  `python3 -IB verify.py --max-q 300` byte-identically against `verified.txt`
  (pass `--quick` to run `2..40` and verify exact prefix match in ~2 seconds).
- `verified.txt`: captured exact output of `python3 -IB verify.py --max-q 300`.
- `SHA256SUMS`: SHA-256 digests of all package files.

## Verification

```sh
bash replay.sh          # full 2..300 byte-identical replay (~7-14 min)
bash replay.sh --quick  # fast 2..40 exact prefix + controls check (~2 s)
```
