# Busemann G-spaces: Second Conjecture (Partial Findings and Reductions)

> **Newer results and the current open question are in [STATUS.md](STATUS.md).** Read that first. The text below is the state at 11:00 CET on 2 January 2027.

**Work-in-progress research findings, 2027-01-02.** The unrestricted second Busemann conjecture (that every finite-dimensional classical Busemann G-space of covering dimension $n \ge 5$ is a topological manifold) remains **open**. This folder preserves all proved conditional criteria, structural theorems, sharp surgery and geometric obstructions, cross-audits, and the exact remaining open frontiers so work can continue cleanly on another machine.

- **Companion result (First Busemann Conjecture, finite covering dimension):** [../busemann-finite-covering-dimension-conjecture/README.md](../busemann-finite-covering-dimension-conjecture/README.md) (original manuscript at [../busemann-finite-covering-dimension-conjecture/original/README.md](../busemann-finite-covering-dimension-conjecture/original/README.md), referred to as `first.md` in internal cross-references).
- **Independence:** None of the arguments below depend on the finite-dimensionality manuscript; they take finite covering dimension $n \ge 5$ as a standing hypothesis, matching Fujioka and Gu ([arXiv:2609.21357v1](https://arxiv.org/abs/2609.21357)).
- **Verification status:** Unformalized mathematical drafts cross-audited internally across multiple independent tracks. No Lean formalization exists, no complete proof of the unrestricted conjecture is claimed, and independent external mathematical review is still required.

---

## 1. Main Proved Findings

1. **Universal Hausdorff-dimension and packing gap** ([PACKING.md](PACKING.md); audited in [astra/review.md](astra/review.md), [opus/result.md](opus/result.md) §4, [neon/result.md](neon/result.md) §2):
   For every $n \ge 5$, there exist $\delta(n) > 0$ and $c(n) > 0$ depending only on $n$ such that any non-manifold $n$-dimensional Busemann G-space satisfies
   $$P(B(x, R), t) \ge c(n) (R/t)^{n + \delta(n)}$$
   on every admissible ball ($100R < \rho(x)$) and every $0 < t < R$, and $\dim_{\mathrm{H}}(U) \ge n + \delta(n)$ on every nonempty open subset $U$. Equivalently, producing one sequence of admissible balls and scales $t_k \to 0$ with $P(B(x_k, R_k), t_k R_k) \le C t_k^{-n}$, or one open ball with $\dim_{\mathrm{H}}(U) < n + \delta(n)$, or one positive-measure $n$-rectifiable subset forces $X$ to be a topological $n$-manifold.

2. **Pure-topological small point-inverse criterion and ultralimit disk obstruction** ([astra/result.md](astra/result.md) §§6 and 8; audited in [neon-full/result.md](neon-full/result.md) §1):
   For every $n \ge 5$, there exists $d_n > 0$ such that a single continuous map $g: D^n \to B(o, R)$ into a normal ball whose point inverses all have Euclidean diameter $< d_n$ (with no Lipschitz, Holder, packing, or distortion hypothesis) forces Quinn local index $i(X) = 1$, hence $X$ is a topological $n$-manifold. As a corollary, no Gromov-Hausdorff limit or metric ultralimit of rescaled admissible balls from non-manifolds of fixed dimension $n$ can contain a topologically embedded closed $n$-disk.

3. **Approximate section and single-mesh Lipschitz-grid criterion** ([neon-full/result.md](neon-full/result.md) §3, Theorem 2):
   A single continuous approximate right-inverse $g: \bar{B}_{\mathbb{R}^n}(y_0, \rho) \to U(o, R)$ of any continuous map $h: U(o, R) \to \mathbb{R}^n$ with error $< \frac{d_n}{2}\rho$ suffices for $i(X) = 1$. For an $L$-Lipschitz map $h: B(o, R) \to \mathbb{R}^n$, a single finite triangulation of $D_\rho$ of mesh $\le \frac{d_n}{6}\rho$ with a vertex lift satisfying $|h(a(v)) - v| < \frac{d_n}{6}\rho$ and an upper edge-length bound $d_X(a(v), a(w)) < \frac{d_n}{6(n+1)L}\rho$ already suffices (no lower distance bound and no mesh-to-zero sequence required).

4. **Double-distance-level thickening reduction** ([LEVELS.md](LEVELS.md); audited in [neon-full/result.md](neon-full/result.md) §1):
   On any double distance level $E_s = S(c, r) \cap S(p, s)$ ($8r < \rho(c)$, $0 < s < 2r$), a single continuous map $f: [0, 1]^{n-2} \to E_s$ with sup-norm point-inverse diameter $< a(n)$ (in particular, a single topologically embedded closed $(n-2)$-disk in $E_s$) thickens via the Fujioka-Gu motion $T(z, t)$ and radial coordinates to a small-fiber $D^n$-map, forcing $X$ to be a topological $n$-manifold without assuming monotonicity of $T$ or that $E_s$ is an ANR.

5. **Universal finite $\mathcal{H}^n$-measure for all continuous projective metrics on $\mathbb{R}^n$** ([neon-full/result.md](neon-full/result.md) §2, Theorem 1):
   Every continuous affine-geodesic metric on $\mathbb{R}^n$ ($n \ge 1$), with no smoothness, no ball convexity, and no Crofton positivity (covering all Hilbert 4th problem metrics, including signed Crofton measures), satisfies $P(Q', \epsilon) \le C_n (M/\epsilon)^n$ and $\mathcal{H}^n(Q') < \infty$ via affine mollification, Finsler Santalo induction, and John's ellipsoid comparison.

6. **Geodesic $n$-simplex packing reduction and radial regularity criteria** ([PACKING.md](PACKING.md) §5, [neon/result.md](neon/result.md) Theorem 2, [neon-full/result.md](neon-full/result.md) §4 Theorem 3):
   Bounding $\dim_{\mathrm{H}}(S_n) < n + \delta(n)$ for iterated geodesic $n$-simplices $S_n = \Phi_n([0, 1]^n)$ in one admissible ball forces manifoldness. By contrast, no scale-independent packing bound holds on metric balls across curved G-spaces ($\mathbb{H}^n(-\kappa^2)$), and scalar disconjugacy alone permits arbitrarily large interior Jacobi bulges $J(1/2)/J(1) \to \infty$.

7. **Sphere/level-set structure, local loop, Voronoi cones, geodesic-flow cross-sections, and positive resolution bridges** ([opus/result.md](opus/result.md) §§2-3, [neon-full/result.md](neon-full/result.md) §§5-6):
   - $h(x) = d(p, x)$ on $L \setminus \{p, p^*\} \to (0, 2r)$ is a proper approximate fibration with homotopy fiber $S^{n-2}$, and every exact level $E_s$ has shape $\operatorname{Sh}(S^{n-2})$.
   - Time-averaged distance gives an exact local cross-section $\Sigma^{2n-2}$ of the geodesic flow on $SX|_U$, proving $\mathcal{G}_{\mathrm{loc}}$ is an ENR homology $(2n-2)$-manifold with $i(\mathcal{G}_{\mathrm{loc}}) = i(X)^2$.
   - Every normal ball carries a continuous local power-associative loop structure $x * y = R_{m(c, x)}(R_c(y))$, and every finite-site truncated Voronoi cell is a strictly star-shaped geodesic cone over $S(p_i, \varepsilon)$.
   - Positive bridges to $i(X) = 1$: a proper degree-one map $U^n \to S^1 \times \mathbb{R}^{n-1}$ that is an $(\varepsilon_{\mathrm{Quinn}}(n)/2)$-homotopy equivalence measured only in $\mathbb{R}^{n-1}$ ([opus/result.md](opus/result.md) Theorem 5); a proper degree-one $\mathbb{Z}$-homology $\varepsilon(n)$-equivalence $U^n \to \mathbb{R}^n$ with no $\pi_1$-control ([neon-full/result.md](neon-full/result.md) §6.1); or an exact ENR boundary descent down to dimension 2 ([opus/result.md](opus/result.md) Theorem 6).

8. **Exact obstruction at three balls and three Voronoi cells, plus sharp surgery obstructions** ([THREE-BALLS.md](THREE-BALLS.md), [opus/result.md](opus/result.md) Theorems 2 and 4, [neon/result.md](neon/result.md) §4, [neon-full/result.md](neon-full/result.md) §§5-7):
   - Every nonempty intersection of **two** sufficiently small balls ($8R < \rho(c)$) is unconditionally a compact contractible AR (correcting an earlier working-note error).
   - Explicit straight affine-geodesic G-spaces on $\mathbb{R}^n$ ($n \ge 3$) exhibit disconnected **three-ball** intersections (including punctured common-boundary balls) at arbitrarily small scales in every nonempty open set ([THREE-BALLS.md](THREE-BALLS.md)), and for $n \ge 4$ exhibit disconnected **triple Voronoi** intersections $V_1 \cap V_2 \cap V_3$ ([neon-full/result.md](neon-full/result.md) Theorem 4(3)).
   - Bryant-Ferry-Mio-Weinberger (1996) surgery obstructions prove that fixed-codimension ENR suspensions, free antipodal involutions on $L$, and approximate $S^2$-fibrations over $\mathbb{R}^{n-2}$ occur with every Quinn index $I \in 1 + 8\mathbb{Z}$ ([opus/result.md](opus/result.md) Theorem 4).
   - Straight 2D Crofton G-spaces exist where midpoint and radial maps fail local $\alpha$-Holder continuity for every $\alpha > 0$ on every open set ([neon/result.md](neon/result.md) §4(1)).

---

## 2. Sharpest Remaining Open Frontiers

Resolving **any single one** of the following open problems settles the unrestricted second Busemann conjecture for all $n \ge 5$:

- **Frontier P1 (Geodesic $n$-simplex dimension / single-scale packing):** Prove that in an arbitrary $n$-dimensional Busemann G-space ($n \ge 5$), every iterated geodesic $n$-simplex $S_n = \Phi_n([0, 1]^n)$ in some small normal ball satisfies $\dim_{\mathrm{H}}(S_n) < n + \delta(n)$ ([neon-full/result.md](neon-full/result.md) Theorem 3(1)), or produce one sequence of admissible balls and relative scales $t_k \to 0$ with $P(B(x_k, R_k), t_k R_k) \le C t_k^{-n}$ ([PACKING.md](PACKING.md)). Even on $\mathbb{R}^3$, whether a non-projective Busemann G-space can have $\dim_{\mathrm{H}} > 3$ is open; projective metrics on $\mathbb{R}^n$ are now settled by [neon-full/result.md](neon-full/result.md) Theorem 1.
- **Frontier P2 (Small-fiber $D^n$-map, single-mesh section, ultralimit $n$-disk, or $(n-2)$-cube map in $E_s$):** Construct one continuous map $g: D^n \to B(o, R)$ with fibers of Euclidean diameter $< d_n$ ([astra/result.md](astra/result.md) §6); or a single finite-mesh approximate section of an $L$-Lipschitz $h: B(o, R) \to \mathbb{R}^n$ with upper edge bound only ([neon-full/result.md](neon-full/result.md) Theorem 2); or rule out secant saturation for iterated radial flows ([neon/result.md](neon/result.md) Theorem 3(2)); or find one embedded closed $n$-disk in a metric ultralimit of rescaled balls ([astra/result.md](astra/result.md) §8); or find one small-fiber map $[0, 1]^{n-2} \to E_s$ ([LEVELS.md](LEVELS.md)).
- **Frontier P3 (Controlled $\mathbb{Z}$-acyclic or $S^1 \times \mathbb{R}^{n-1}$ map):** Construct on some open $U \subset X$ a proper degree-one $\mathbb{Z}$-homology $\varepsilon(n)$-equivalence $U \to \mathbb{R}^n$ (or a proper surjection with $\mathbb{Z}$-acyclic fibers, [neon-full/result.md](neon-full/result.md) §6.1), or a proper degree-one map $U \to S^1 \times \mathbb{R}^{n-1}$ that is an $\varepsilon_0(n)$-homotopy equivalence measured only in $\mathbb{R}^{n-1}$ ([opus/result.md](opus/result.md) Theorem 5).
- **Frontier C1 (Counterexample test):** Construct a non-projective Busemann G-space metric on $\mathbb{R}^3$ with $\dim_{\mathrm{H}} > 3$ (refuting the universal Hausdorff-dimension hypothesis behind P1), or construct a genuine exotic ENR homology $n$-manifold ($n \ge 5$, $i(X) \ne 1$) admitting a Busemann G-space metric (refuting the second Busemann conjecture, de Groot's absolute-suspension conjecture, and the Bing-Borsuk conjecture simultaneously).

---

## 3. Eliminated Routes (Avoid Repeating)

The following approaches are provably obstructed without genuinely new metric-geometric input (full proofs in [THREE-BALLS.md](THREE-BALLS.md), [opus/result.md](opus/result.md), [neon/result.md](neon/result.md), and [neon-full/result.md](neon-full/result.md) §7):

1. Fixed-codimension ENR descent, antipodal involution on $L$, and approximate $S^2$-fibrations over $\mathbb{R}^{n-2}$ (all realized in every Quinn index $1 + 8\mathbb{Z}$ via BFMW96).
2. Purely topological homogeneity, conical charts, double/diagonal straightening, local power-associative loop structure, or $0\text{-DD}^{\{k, k\}}$ general position.
3. Good-cover topological Helly arguments on arbitrary small metric balls or Voronoi cells (refuted at 3 balls and 3 Voronoi cells).
4. Iterated Krakus-Thurston radial motions $T_q$ on $E_s$ (disconnected sublevel sets and rank degeneration at cusps).
5. Pointwise radial Holder regularity or scale-independent packing bounds on metric balls (refuted by straight 2D Crofton metrics and $\mathbb{H}^n(-\kappa^2)$).
6. Arbitrary Lipschitz surjections $B(o, R) \to D^n$ without coarse sections, or scalar disconjugacy bounds without global minimality control.

---

## 4. Directory Manifest and Recommended Reading Order

| File | Role |
|---|---|
| [PACKING.md](PACKING.md) | Core proof of the universal packing / Hausdorff-dimension gap, approximate Euclidean grid criterion, and radial Holder consequence. |
| [astra/result.md](astra/result.md) | Controlled grid criterion (§§1-5), pure-topological small point-inverse criterion (§6), dimension-5 check (§7), and GH/ultralimit $n$-disk obstruction (§8). |
| [LEVELS.md](LEVELS.md) | Thickening small-fiber $(n-2)$-cube maps in double distance levels $E_s$ to $D^n$-maps without monotone motion. |
| [THREE-BALLS.md](THREE-BALLS.md) | Unconditional two-ball contractibility plus explicit straight affine G-space counterexample with disconnected three-ball intersections in every open set. |
| [opus/result.md](opus/result.md) | Approximate fibration and shape $S^{n-2}$ of $E_s$, two-ball AR theorem, geodesic-flow cross-sections, sharp BFMW96 obstructions vs. $S^1$-controlled and dim-2 bridges, and line-by-line audit of `PACKING.md`. |
| [neon/result.md](neon/result.md) | Audit of `PACKING.md` §§2-4, cube-parametrization anisotropic Holder theorem, secant-avoidance reduction, 2D Crofton/VC bound, and falsification controls. |
| [neon-full/result.md](neon-full/result.md) | Latest full-conjecture synthesis: finite $\mathcal{H}^n$ for all continuous projective metrics on $\mathbb{R}^n$, approximate section / single-mesh grid criterion, geodesic $n$-simplex reduction and disconjugacy bulge, local loop / Voronoi cones / disconnected triple-Voronoi counterexample, $\mathbb{Z}$-acyclic criterion, Pareto analysis, and unified frontier map. |
| [astra/review.md](astra/review.md) | Independent stress test and recheck of `PACKING.md`. |
| [coord/SOURCES.md](coord/SOURCES.md) | Primary literature index mapping every local paper citation (`coord/*.txt`, `quinnres.pdf`, etc.) to its public arXiv/journal URL. |
| [coord/ideas.md](coord/ideas.md), [astra/ideas.md](astra/ideas.md), [opus/ideas.md](opus/ideas.md) | Chronological coordination and working notes preserved for provenance. |
| [neon/ideas.md](neon/ideas.md) | Superseded early working notes (contains a top banner flagging two corrected claims; preserved only for audit trail). |
| [SHA256SUMS](SHA256SUMS) | SHA-256 integrity manifest for all files in this directory. |

---

## 5. Continuing Work on Another Machine

To fetch only this findings folder (plus the companion first-conjecture proof) without downloading the full repository history:

```sh
git clone --depth 1 --filter=blob:none --sparse https://github.com/Zer0codestuff/fast-matrix-multiplication.git busemann-work
cd busemann-work
git sparse-checkout set results/busemann-second-conjecture-findings results/busemann-finite-covering-dimension-conjecture
cd results/busemann-second-conjecture-findings
shasum -a 256 -c SHA256SUMS
```

Suggested resumption workflow:
1. Read this `README.md`, then [neon-full/result.md](neon-full/result.md) §7 and [PACKING.md](PACKING.md) + [astra/result.md](astra/result.md) §6.
2. Pick **one** concrete frontier from Section 2 (P1, P2, P3, or C1) rather than retrying the eliminated routes in Section 3.
3. Download any needed primary papers directly from the URLs listed in [coord/SOURCES.md](coord/SOURCES.md) into a local gitignored cache.
