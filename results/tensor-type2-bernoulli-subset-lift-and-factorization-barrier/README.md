# Bernoulli subset lift and factorization barrier for Gaussian tensor sums (TR-18)

Self-contained proof and deterministic standard-library verifier advancing
OpenProblemsInNLA TR-18 (Bandeira-Gopi-Jiang-Lucca-Rothvoss STOC 2025 /
Randomstrasse101 Entry 8, Conjecture 16: near-optimal type-2 bound for Gaussian
sums of symmetric tensors in the low-$p$ regime $2 \le p < 2r$).

## Main results

For $d \ge 2$, $r \ge 2$, $2 \le p < \infty$, $a = 1/2 - 1/p$, and independent
standard real Gaussians $g_1, \dots, g_N$, let
$J_p(T) = \sup_{\|x_j\|_p \le 1} |T(x_1, \dots, x_r)|$ and
$I_p(T) = \sup_{\|x\|_p \le 1} |T(x, \dots, x)|$:

1. **Halved threshold via Bernoulli subset-transition lift (Theorem 1):**
   For every $p \ge 2 \lceil r/2 \rceil$ (so $p \ge r$ for even $r$ and
   $p \ge r + 1$ for odd $r$, halving the STOC 2025 threshold $p \ge 2r$), and
   every sequence of real $r$-forms $T_1, \dots, T_N$ (with no independence,
   rank, or shared-support assumptions),
   $$\mathbb{E}\,J_p\!\left(\sum_{i=1}^N g_i T_i\right) \le K \left(\sum_{i=1}^N J_p(|T_i|)^2\right)^{1/2}, \qquad K = O_r\!\left(d^{1/2 - 1/p} \log^{1 + r/p}(2 + d N)\right).$$
   More generally, the same bound holds whenever each $T_i$ admits a two-block
   admissible signed factorization $T_i(u, v) = c_i \sqrt{D_i(u)} H_i(u, v) \sqrt{E_i(v)}$
   with $\|H_i\|_{2 \to 2} \le 1$ (even when $p < 2\lceil r/2\rceil$), proved by
   lifting $r$-linear forms to a truncated Bernoulli subset-transition matrix
   dilation $Z_T$ with context-decomposed operator norm and Gaussian
   trace-moment bounds.
2. **All-$p \ge 2$ signed matrix bound (Theorem 2):**
   For arbitrary signed $d \times d$ real matrices and every $p \ge 2$,
   $$\mathbb{E}\,J_p\!\left(\sum_{i=1}^N g_i T_i\right) \le 2 \gamma_p d^{1/2 - 1/p} \sqrt{2 e \lceil \log(2d) \rceil} \left(\sum_{i=1}^N J_p(T_i)^2\right)^{1/2},$$
   via convex separation for diagonal $\ell_{p/(p-2)}$ dominance (improving on
   the $d^{1 - 2/p}$ matrix remark in Bandeira et al.).
3. **Sharp polynomial factorization barrier (Equation 9):**
   Proves that two-block admissible factorizations cannot extend to arbitrary
   signed $r$-tensors without incurring a factor at least
   $C_r^{-1} d^{(\lceil r/2 \rceil - 1)/2}$ (in particular $\Omega(\sqrt{d})$ at
   $r = 3$), persisting after block symmetrization.
4. **Exact Carathéodory compression and structural exclusions:**
   Reduces TR-18 without loss to $N \le 1 + m(m+1)/2$ summands
   ($m = \binom{d+r-1}{r}$) preserving the exact Gaussian law; establishes
   exact bounds and obstructions for one-coordinate slices, signed Steiner
   cubics (including the exact Fano-plane Rademacher histogram), non-multiplicativity
   of real cubic tensor squares ($x^3 - 3xy^2$), naive $p$-interpolation, and
   the finite-scale compatibility of the December 2026 projective cotype
   construction (`arXiv:2612.23743`).

## Scope and open status

- Unrestricted TR-18 in the low-$p$ signed regime (in particular symmetric
  signed cubics at $r = 3, p = 2$) remains open.
- The verifier executes 11,320 deterministic checks across 31 categories
  covering all finite identities, exact rational checks, Bernoulli transitions,
  Fano-plane histograms, and numerical witnesses; it does not formally certify
  the asymptotic proofs.

## Files

- `PROOF.md`: complete self-contained proof, obstruction, and literature audit.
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
