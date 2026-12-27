# Sharp Kreiss matrix theorem in every dimension

27 December 2026. For a complex $n\times n$ matrix $A$ and any norm on $\mathbb C^n$ with induced operator norm, let

```math
K(A)=\sup_{|z|>1}(|z|-1)\,\|(z-A)^{-1}\|,\qquad C^*(n)=\frac{n^n}{(n-1)^{n-1}}\ (n\ge2),\qquad C^*(1)=1.
```

## Main results

The [proof](PROOF.md) is self-contained, elementary, and computer-free, and establishes:

- **Sharp universal bound in every dimension and every norm (Theorem 1(a)-(b)).** For every $n\ge1$, every norm on $\mathbb C^n$, and every $A$ with $K(A)<\infty$,

```math
\sup_{k\ge0}\|A^k\|\le C^*(n)\,K(A),
```

  and $C^*(n)$ is best possible for every $n$ and every norm ($4, 27/4, 256/27, 3125/256, \dots$), strictly improving Spijker's $en$ bound in every dimension and matching Nikolski's (2013) lower bound. The upper bound also extends to any bounded Banach-space operator annihilated by a degree-$n$ polynomial.
- **Exact attainment and strictness (Theorem 1(c)-(d)).** For every $n\ge2$ and every $K\ge4/e$, there exist an explicit norm on $\mathbb C^n$ and a nilpotent Jordan block $J$ with $K(J)=K$ and $\Vert J^{n-1}\Vert = C^*(n)K$. Conversely, for any norm differentiable away from $0$ (including the Euclidean operator norm), $\sup_k \Vert A^k\Vert < C^*(n)K(A)$ holds strictly for every $A$ with $K(A)<\infty$.
- **Single-power isolation (Theorem 2).** Only $k=n-1$ can approach $C^*(n)\kappa_k(A)$; every power $k\ge n$ stays below $(C^*(n)-\delta_n)\kappa_k(A)$ for a positive constant $\delta_n$ depending only on $n$.
- **Sharper Spijker arc-length inequality (Theorem 3).** If $g=P/Q$ has $\deg P\le m\le n$, $\deg Q\le n$, and $Q$ is zero-free on the closed unit disc, then $\theta\mapsto e^{i(n-m)\theta/2}g(e^{i\theta})$ ($0\le\theta\le2\pi$) has arc length at most $\pi(n+m)\max_{|w|=1}|g(w)|$, attained by $g(w)=w^m$.

## Verification

Run from this directory using only the Python 3 standard library:

```sh
bash replay.sh
```

[verify.py](verify.py) checks all 10 sections in exact rational arithmetic (symbolic polynomial identities, Sturm-certified rational examples, near-extremal tests reaching 99.25% of Lemma 9 and 87.59% of Proposition 4, branch comparisons, attainment orbit bounds, explicit matrix tests, and 76 negative controls). These checks support the written proof; the analytic steps (integration, maximum principle, mean value theorem, and limits) are proved in [PROOF.md](PROOF.md).

## Status and caveats

- **Lean 4 formalization (complete):** [formalization/kreiss](../../formalization/kreiss/README.md) machine-verifies all main theorems (`theorem_1a`, `theorem_1a_algebra`, `theorem_1b`, `theorem_1c`, `theorem_1d`, `theorem_1d_hilbert`, `theorem_2`, `theorem_2_algebra`, `theorem_3`, `theorem_3_attained`, `proposition_4`, `lemma_11`) in Lean 4 (`v4.38.0-rc2` + Mathlib) with 0 `sorry`, 0 custom axioms, and only `[propext, Classical.choice, Quot.sound]`.
- Independent human peer review has not yet been completed.
- Novelty rests on literature checks of arXiv, GitHub, and the web as of 27 December 2026 (where prior exact resolutions covered $n=2$ and a C++-assisted $n=3$, leaving $n\ge4$ open).
- Fixed-small-$K$ Euclidean bounds, $K<4/e$ attainment, and the matrix exponential $e^{tA}$ are not claimed here.
