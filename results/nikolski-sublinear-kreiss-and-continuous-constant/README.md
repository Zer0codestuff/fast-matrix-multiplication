# Sublinear dimension growth in the Kreiss matrix theorem and sharp continuous-time leading constant

31 December 2026. This directory pairs two companion proofs resolving Nikolski's (2013) sublinear dimension growth conjecture for general matrices in uniformly convex norms and determining the sharp asymptotic leading constant and fixed-cap threshold of the continuous-time Kreiss matrix theorem.

## Main results

1. **Sublinear dimension growth in uniformly convex and superreflexive spaces ([NIKOLSKI.md](NIKOLSKI.md), Theorems 1-2 & Corollary 3).** For every complex matrix $A\in\mathbb C^{N\times N}$ with minimal polynomial degree $m\le N$ and Kreiss constant $K(A)\le K$ in a norm whose primal or dual modulus of convexity satisfies $\sigma(K)=\min\lbrace \delta(27/(50K)),1/27\rbrace >0$,

```math
\sup_{n\ge0}\|A^n\|\le 142\,K^2\,m^{1-\sigma(K)/317}.
```

   In Hilbert / Euclidean space this gives $\sup_{n\ge0}\Vert A^n\Vert_2 \le 142 K^2 m^{1-1/(10^4 K^2)}$ with no diagonalizability or spectral assumption (settling Nikolski's conjecture, listed as open in `arXiv:2512.10025` Section 6). The same proof yields $\Vert A^n\Vert \le 223 K^2 (n+1)^{1-\sigma(K)/317}$ in arbitrary (even infinite) dimension and the continuous-time semigroup bound $\sup_{t\ge0}\Vert e^{tB}\Vert \le 142 K^2 m^{1-\sigma(K)/317}$.

2. **Sharper Hilbert exponent ([CONTINUOUS.md](CONTINUOUS.md), Result 3 & Section 6).** Using a Hilbert-space selection lemma with $B=4098$, $q=\sqrt{1-1/(16K^2)}$, and $\eta=\log(1/q)/\log(B/q)\approx 1/(267 K^2)$, every Euclidean Kreiss contraction satisfies

```math
\sup_{t\ge0}\|e^{tA}\|_2\le eK(q^{-1}+4K/\pi)\,n^{1-\eta},\qquad
\sup_{k\ge0}\|T^k\|_2\le eK(q^{-1}+4K/\pi)\,n^{1-\eta}.
```

   In particular, any Euclidean sequence realizing the leading constant $en$ must satisfy $K_A/\sqrt{\log n}\to\infty$.

3. **Sharp continuous-time leading constant in every norm sequence ([CONTINUOUS.md](CONTINUOUS.md), Result 1).** For both arbitrary norms ($C_+(n)$) and the Euclidean norm ($C_{+,2}(n)$), and even for any prescribed sequence of norms in each dimension,

```math
en-O(\sqrt{n\log n})\le C(n)\le en,\qquad \lim_{n\to\infty}\frac{C_+(n)}{n}=\lim_{n\to\infty}\frac{C_{+,2}(n)}{n}=e,
```

   improving the classical $(2n-1)/(\pi+1)$ continuous lower bound (Kraaijevanger 1994 / Eisner-Zwart 2006) via explicit diagonalizable matrices on a single vertical line.

4. **Exact fixed-cap dichotomy in arbitrary norms ([CONTINUOUS.md](CONTINUOUS.md), Result 2).** Writing $F_n(K)=\sup_{K_A\le K}\sup_{t\ge0}\Vert e^{tA}\Vert/(nK)$ over all norms, $F_n(K)\to e$ for every $K\ge 4/e$, while for $1\le K<4/e$,

```math
F_n(K)\le e\left[1-\frac18\left(\frac1e-\frac K4\right)^2\right].
```

   Every fixed $K>1$ still allows linear growth $\Omega_K(n)$ in suitable non-convex norms, demonstrating that uniform convexity in Result 1 is essential.

## Verification

Run from this directory using only the Python 3 standard library:

```sh
bash replay.sh
```

This runs both [verify_nikolski.py](verify_nikolski.py) (exact constant/identity checks, 60 adversarial selection point sets, and matrix tests) and [verify_continuous.py](verify_continuous.py) (exact polynomial construction and lower-ratio certificates up to $n\approx 2.7\times 10^{11}$ reaching $M/(nK)>2.7175$, plus numerical stress tests and negative controls).

## Status and caveats

- **Lean 4 formalization of `NIKOLSKI.md` (complete):** [formalization/nikolski-kreiss](../../formalization/nikolski-kreiss/README.md) machine-verifies all 15 exported theorems of `NIKOLSKI.md` (Theorems 1-2, Corollaries 3(a)-(c) including Hilbert, uniformly convex Banach, minimal polynomial, infinite-dimensional power bound, and continuous-time semigroups, plus `K = 1`) in Lean 4 (`v4.38.0-rc2` + Mathlib, 5,232 lines, 6,313 Lake jobs, 0 `sorry`, `[propext, Classical.choice, Quot.sound]` only).
- The companion results in [CONTINUOUS.md](CONTINUOUS.md) (sharp leading constant $e$, $K=4/e$ threshold, and sharper Hilbert exponent) passed internal hostile review and `verify_continuous.py` and are not yet formalized in Lean 4; independent external peer review is pending.
- Exact finite-dimensional continuous-time constants $C_+(n)$ and the sharp exponent $\theta(K)\in(0,1)$ for fixed $K>1$ remain open.
