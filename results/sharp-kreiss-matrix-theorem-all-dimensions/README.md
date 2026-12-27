# Sharp Kreiss matrix theorem in every dimension

27 December 2026. For a complex $n\times n$ matrix $A$ and any norm on $\mathbb C^n$ with induced operator norm, let

```math
K(A)=\sup_{|z|>1}(|z|-1)\,\|(z-A)^{-1}\|,\qquad C^*(n)=\frac{n^n}{(n-1)^{n-1}}\ (n\ge2),\qquad C^*(1)=1,
```

and for the continuous-time resolvent condition let $K_+(A)=\sup_{\mathrm{Re}\,z>0}\mathrm{Re}\,z\,\Vert (z-A)^{-1}\Vert$.

## Main results

The [main proof](PROOF.md) and [companion improvements](IMPROVEMENTS.md) are self-contained, elementary, and computer-free, and are formalized in [formalization/kreiss](../../formalization/kreiss/README.md) (38 Lean 4 modules, 4,089 lines, 23 exported theorems, 0 `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

- **Sharp universal bound in every dimension and every norm (Theorem 1(a)-(b)).** For every $n\ge1$, every norm on $\mathbb C^n$, and every $A$ with $K(A)<\infty$,

```math
\sup_{k\ge0}\|A^k\|\le C^*(n)\,K(A),
```

  and $C^*(n)$ is best possible for every $n$ and every norm ($4, 27/4, 256/27, 3125/256, \dots$), strictly improving Spijker's (1991) / van Dorsselaer-Kraaijevanger-Spijker's (1993) $en$ bound in every dimension and matching the lower bound of van Dorsselaer-Kraaijevanger-Spijker (1993), Kraaijevanger (1994), and Nikolski (2013). The upper bound also extends to any bounded operator on a nonzero complex Banach space annihilated by a degree-$n$ polynomial.
- **Exact attainment threshold (Theorem 1(c) & Theorem A).** For every $n\ge2$ and $K\in\mathbb R$, there exist a norm on $\mathbb C^n$ and a matrix $A$ with $K(A)=K$ and $\sup_k \Vert A^k\Vert = C^*(n)K$ **if and only if**

```math
K\ge K_0(n)=4\left(\frac{n}{n+1}\right)^{n+1}
```

  (strictly below $4/e$ for every $n$: $32/27, 81/64, 4096/3125, \dots$, increasing to $4/e$).
- **Strictness for smooth norms (Theorem 1(d)).** For any norm differentiable away from $0$ (including the Euclidean operator norm), $\sup_k \Vert A^k\Vert < C^*(n)K(A)$ holds strictly for every $n\ge2$ and every $A$ with $K(A)<\infty$, and the single-circle Cauchy bound is strict for every $k\ge1$.
- **Single-power isolation with explicit uniform gap (Theorem 2 & Lemma B).** Only $k=n-1$ can approach $C^*(n)\kappa_k(A)$; every power $k\ge n$ stays below $(C^*(n)-\delta_n)\kappa_k(A)$ with the explicit norm-independent gap $\delta_n=(6n-11)/(66n(2n-1))>0$.
- **Sharper Spijker arc-length inequality (Theorem 3).** If $g=P/Q$ has $\deg P\le m\le n$, $\deg Q\le n$, and $Q$ is zero-free on the closed unit disc, then $\theta\mapsto e^{i(n-m)\theta/2}g(e^{i\theta})$ ($0\le\theta\le2\pi$) has arc length at most $\pi(n+m)\max_{|w|=1}|g(w)|$, attained by $g(w)=w^m$.
- **Continuous-time matrix exponential (Theorem C).** For every $n\ge2$, every norm on $\mathbb C^n$, and every $A$ with $K_+(A)<\infty$,

```math
\sup_{t\ge0}\|e^{tA}\|\le e\left(n-\frac12-\frac1{16n}\right)K_+(A)<C^*(n)\,K_+(A),
```

  strictly improving the $en$ bound (the sharp constant for $e^{tA}$ remains open).

## Verification

Run from this directory using only the Python 3 standard library:

```sh
bash replay.sh
```

This runs both [verify.py](verify.py) (10 exact rational sections covering `PROOF.md`) and [check_improvements.py](check_improvements.py) (exact finite checks for `IMPROVEMENTS.md`). For full machine-checked verification of all 23 exported theorems, build [formalization/kreiss](../../formalization/kreiss/README.md).

## Status and caveats

- **Lean 4 formalization (complete):** [formalization/kreiss](../../formalization/kreiss/README.md) compiles cleanly with 0 `sorry`, 0 `unusedSectionVars` warnings, and standard axioms `[propext, Classical.choice, Quot.sound]` across all 23 exported theorems. Two secondary text-only corollaries in [IMPROVEMENTS.md](IMPROVEMENTS.md) (the compactness corollary below $K_0(n)$ and the larger-loss exponential variant 3(b)) are marked as not formalized.
- Independent human peer review has not yet been completed.
- Full texts of van Dorsselaer-Kraaijevanger-Spijker (1993), Kraaijevanger (1994, beyond its abstract), and "About stability estimates and resolvent conditions" were not accessible online during the literature audit and should be verified in a library before claiming priority on Theorem 1(c), $K_0(n)$, or the continuous-time bound.
