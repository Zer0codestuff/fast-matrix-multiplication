# Exact unit Hlawka constant for noncommuting matrices in Schatten norms near p = 2 (MI-25)

Self-contained proof and deterministic standard-library verifier establishing
the first non-trivial exponent interval away from $p = 2$ on which Hlawka's
inequality holds with exact constant $C_p = 1$ for arbitrary noncommuting
complex matrices of every dimension (OpenProblemsInNLA MI-25 / Audenaert and
Kittaneh, arXiv:1201.5232, Section 8.2, Problem 7).

## Main result

Let $\|\cdot\|_p$ denote the Schatten $p$-norm, and let $C_p$ be the least
constant such that
$$\|X\|_p + \|Y\|_p + \|Z\|_p - \|X+Y+Z\|_p \le C_p \bigl(D(X,Y) + D(X,Z) + D(Y,Z)\bigr)$$
for all complex matrices $X, Y, Z$ of a common size, where
$D(U, V) = \|U\|_p + \|V\|_p - \|U+V\|_p$.

**Theorem.** For every $p \in [1.98, 2.01]$, $C_p = 1$. That is, Hlawka's
inequality
$$\|X+Y\|_p + \|X+Z\|_p + \|Y+Z\|_p \le \|X\|_p + \|Y\|_p + \|Z\|_p + \|X+Y+Z\|_p$$
holds for all noncommuting complex matrices of every dimension (and by density
on the entire Schatten class $\mathcal{S}_p$ of any Hilbert space). In
particular, $C_p = K_p = 1$ on $[1.98, 2.01]$.

## Key proof ingredients

1. **Scale-free convexity reduction (Section 2, Lemma 1):** rewriting the
   inequality symmetrically for $X + Y + Z + W = 0$ sorted by norm
   $a \le b \le \min(\|z\|, \|w\|)$, reduces Hlawka's inequality to the
   second-difference bound $V_A(b d / 2) \le V_A(s) + T$ with the smallest
   scale $a$ eliminated. As shown in Remark 2, naive perturbation of the
   parallelogram law fails for $p > 2$ already on commuting triples of widely
   separated sizes.
2. **Uniform convexity in $\tilde{x} = \hat{x}^{[p/2]}$ (Section 3, Lemma 2 and Corollary 3):**
   proves $1 - \operatorname{tr}(u^{[2/r]} v^{[2/r']}) \ge m \|u - v\|_2^2$
   with $m = (1 - 2\alpha)/2$, giving $T \ge \frac{m}{2} b \|\tilde{x} - \tilde{y}\|_2^2$.
3. **Thin-strip complex interpolation with quadratic far-side control (Sections 4 to 6, Lemmas 4 to 9):**
   interpolates directly via Poisson kernels of the strip between $p = 2$ on
   one edge and $p_0 = 1$ (for $p < 2$) or $p_0 = 4$ (for $p > 2$) on the other
   edge. Lemma 6 proves dimension-free quadratic error control
   $\|Y + \beta(X - Y)\|_{p_0} \le 1 + \Gamma(|\beta|)(1 + \tau^2)\delta^2$ on
   both far edges, and Section 6 closes all cases ($K \ge 1.4, \sigma < 1/8$;
   $K \ge 1.4, \sigma \ge 1/8$ via shifted interpolation $A - \lambda s$; and
   $K < 1.4$ via five explicit subcases) with explicit outward-rounded interval
   certificates.

## Scope and open status

- MI-25 outside $[1.98, 2.01]$ remains open (including exact endpoints of the
  $C_p = 1$ interval, $C_4 = K_4$, and the $\log(1/(p-1))$ gap as $p \to 1^+$).
- Section 8 reports exploratory numerical searches (up to $5 \times 5$ and
  structured $8 \times 8$ matrices) supporting $C_p = 1$ on $[p_c, p_W]$ and
  $C_p = K_p$ for $p > 2$; none of Section 8 is used in the proof.
- The standard-library verifier certifies all rational algebra, outward-rounded
  interval constants across $[1.98, 2.01]$, and floating-point matrix audits
  including a negative control at $p = 1.3$ (4,697 checks); the theorem rests
  on the proofs in `PROOF.md`.

## Files

- `PROOF.md`: complete self-contained proof and exploratory notes.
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
