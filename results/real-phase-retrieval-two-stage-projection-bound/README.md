# Two-stage projection bound for critical real phase retrieval (FR-04)

Self-contained proof and deterministic standard-library verifier improving the
universal polynomial deterioration bound for minimally redundant real
phase-retrieval frames (OpenProblemsInNLA FR-04 / Balan-Wang Conjecture 5.1) by
a factor of 32 in the exponent gain over the December 2026 baseline.

## Main results

For every integer $n \ge 2$ and every real $(2n-1) \times n$ matrix $A$, let
$L(A)$ be the maximum Euclidean row norm and let $\omega(A)$ be the minimum
least singular value over all $n \times n$ row submatrices.

1. **Universal polynomial deterioration bound (Theorem, Sections 1 to 7):**
   There exist absolute constants $C, c > 0$ such that
   $$\omega(A) \le C L(A) n^{-2 - 1/1000},$$
   and every full-spark $(2n-1) \times n$ real matrix has two adjacent absolute
   maximal minors (differing in one row index) whose ratio is at least
   $c n^{1 + 1/1000}$.
2. **Two-stage projection architecture:**
   - **Dimension 3 event generation (Section 5):** generates the rare paired
     slab event inside a three-dimensional kernel $E_H$, paying only two ratios
     $P_3 = S_1 / S_3 \lesssim K^2$ of reciprocal-volume means instead of
     $P_{25}$.
   - **Dimension 25 critical-moment shell test (Sections 4 and 6):** reuses a
     Lipschitz hinge mark $a_j(w) = \mathbf{1}_{\{\|z_j\| \le A_0\}}(|\langle z_j, w\rangle| - \lambda)_+$
     on the 25-dimensional shell $1 \le \|y\| \le 2$, which preserves
     $O(\min(1, u^2))$ density regularity at the critical moment $q = h - 1 = 24$,
     matching the metric entropy of $S^{24}$ exactly and producing a
     $K^{-101}$ vs $K^{-108} \log^{24} m$ contradiction (with $K = m^{1/980}$).
   - **Strengthened dual-array singular-value tail (Section 3):** chooses an
     exterior label $l \notin B$ after fixing a pair $(i, k)$ in the primal and
     orthogonal-complement arrays to obtain
     $\Pr_0(r_{B,i} \le a r_{B,k}) \lesssim K^2 a^{1/5}$ and
     $\mathbb{E}_h[\mathbf{1}_{\{\sigma_{\min}(Z) \le a\}}/V_F(Y)] \lesssim P_h K^3 a^{1/5}$.
   - **Compression to original row norm (Section 7):** uses a logarithmic
     derivative barrier $\Phi(C, b) = \operatorname{tr}(C(I - bC)^{-1})$ to
     compress onto $\lfloor n/4 \rfloor$ row equations without losing $\sqrt{n}$.
3. **Exact algebraic Paley conference certification (Section 8):**
   Over $\mathbb{Q}(\sqrt{p})$ using exact Newton characteristic polynomials,
   certifies all orbits, full-spark determinants, minimum singular values,
   maximum adjacent ratios, and all 4,174,175 unsigned three-term Plücker
   identities at $n = 3, 7, 9$ ($p = 5, 13, 17$), proves singularity via exact
   null vectors at square orders $p = 9, 25$ ($n = 5, 13$), and independently
   certifies single-block upper bounds at $n = 15, 19$ ($p = 29, 37$).

## Scope and open status

- The universal exponential assertion of FR-04 (Balan-Wang Conjecture 5.1)
  remains open. No lower construction of subexponential decay is claimed.
- The standard-library verifier certifies the exponent ledger, exact nested
  deletion counts, and all finite Paley algebraic identities and witness bounds;
  it does not formally certify the analytic proof in `PROOF.md`.
- `explore.py` and `results.txt` provide optional exploratory NumPy benchmarks
  referenced in Section 8 and are not required by `replay.sh`.

## Files

- `PROOF.md`: complete self-contained proof and literature comparison.
- `verify.py`: deterministic Python 3 standard-library verifier (rejects `-O`
  and `-OO`).
- `replay.sh`: checks `SHA256SUMS`, confirms `-O`/`-OO` rejection, and replays
  `verify.py` byte-identically against `verified.txt`.
- `verified.txt`: captured exact output of `python3 -IB verify.py`.
- `explore.py`, `results.txt`: optional NumPy exploratory script and recorded
  table for small dimensions $n \le 13$.
- `SHA256SUMS`: SHA-256 digests of all package files.

## Verification

```sh
bash replay.sh
```
