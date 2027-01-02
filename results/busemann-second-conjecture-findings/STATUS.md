# Current status: second Busemann conjecture

Last update: 2 January 2027, 19:10 CET. **The conjecture is open.** Everything here is an internal draft. No external mathematician has reviewed it, and nothing is formalized. "Checked" below means that a second agent of the same team re-read the proof.

This file covers the work after [README.md](README.md). Read it first if you are working on the problem in parallel. Git history shows what changed.

## The open question, as it stands now

**Does every G-space have one good point?** A yes proves the conjecture, provided Theorems R and P below are correct.

For a centre c write R_c for the geodesic reflection and Phi(w,u) = d(w,u) - d(w,R_c u). The point c is *good* if, for each fixed w != c near c, the function u -> Phi(w,u) has a continuous two-sided level-changing motion near u = c. Every point is good in smooth Riemannian and reversible Finsler metrics, and in every strictly convex normed space. Only one point is needed. A generic point is not always good: in one CAT(0) metric on R^3 it fails for a comeagre set of centres in a plane (Proposition 7 in [collab/opus2-old/result.md](collab/opus2-old/result.md)). Phi may be replaced near u = c by another continuous function that is antisymmetric under R_c. Details: [collab/coord-lead/one-good-point.md](collab/coord-lead/one-good-point.md).

## Results

| Result | File | Checked |
|---|---|---|
| **Quasiconvex charts (Thm 6.1).** If continuous geodesically quasiconvex functions without flat spots separate x_0 from every point of one small sphere around it, X is a manifold. No dimension hypothesis. It contains the Fujioka-Gu theorem on convex balls. | [opus56/result.md](opus56/result.md) §6 | yes |
| **Local convexity (Thm 6.4).** If in one open set every compact convex set has small compact convex neighbourhoods, X is a manifold. | same | yes |
| **Divisibility (Thm R).** Let Y be a closed ENR homology manifold of even dimension k, homotopy equivalent to S^k. If a closed T-manifold M is, near its fixed set, a cohomologically smooth T-family over Y, its swap signature is I(Y) a with a in Z[1/2]. Corollary: a closed G-space of even dimension k >= 6, homotopy equivalent to S^k, is a manifold. | [collab/opus3/divisibility.md](collab/opus3/divisibility.md) | logic yes, citations in progress |
| **One good point (Thm P).** One good point in X x R^j, for a suitable j, makes X a manifold. It uses Theorem R. | [collab/coord-lead/one-good-point.md](collab/coord-lead/one-good-point.md) and, with another proof of the signature, [collab/opus2-old/result.md](collab/opus2-old/result.md) | found twice independently, and one author checked the other's proof; a third audit is in progress |
| **Approximate version (Thm C).** Suppose that at one point c and one scale e all functions d(.,z), for z in S(c,r), are odd under R_c up to eta e. If eta is small enough, X is a manifold. Here eta depends on n and on a covering number of B(c,e) at scale e. Whether it can depend on n alone is open. | [collab/opus3/controlled.md](collab/opus3/controlled.md) | yes, except the use of Pedersen-Yamasaki in §4 |
| **Gromov-Hausdorff (Thm A).** For n >= 5 and rho bounded below, being a manifold is open and closed under pointed convergence of n-dimensional G-spaces. No limit of manifold G-spaces is a counterexample. | [collab/opus3/result.md](collab/opus3/result.md), corrected step in [opus56/result.md](opus56/result.md) §1 | yes |
| **Tangents.** One finite-dimensional weak tangent that is homogeneous, or has an isometry orbit of dimension >= n-2, or has an open piece of Quinn index one, makes X a manifold. | [opus56/result.md](opus56/result.md) §4, [collab/opus2/result.md](collab/opus2/result.md) §2 | partly |
| **Affine gap, measure criterion, zoom entropy (Thms 5.1, 5.3, 5.5).** Quantitative properties that every counterexample must have. | [opus56/result.md](opus56/result.md) §5 | no |
| **Light maps (Thm 4).** For a light f: U -> R^n on a homology n-manifold, either f has a local section, hence a chart, or Cantor-set fibres are residual over some ball. | [collab/opus2/result.md](collab/opus2/result.md) §4 | yes |
| **Light parametrizations of metric spheres** and degree witnesses, the reverse direction. | [collab/coord-lead/reverse.md](collab/coord-lead/reverse.md) | no |

## Dead ends, with proofs

- **Gluing the two halves of Sigma S(c,r) by soft arguments.** The gluing is equivalent to the conjecture (Theorem E, Proposition N in [divisibility.md](collab/opus3/divisibility.md)).
- **Slices centred at every m of a sphere L.** In one CAT(0) G-space homeomorphic to R^3 they fail at every scale (Theorem G in [multiscale.md](collab/opus3/multiscale.md)).
- **Trading the slice condition for acyclic intersections of two hemispheres.** The implication is true (Theorem 11 in [collab/opus2-old/result.md](collab/opus2-old/result.md)), but the hypothesis already fails for a smooth metric with K <= 0 on R^3 (Proposition 13).
- **"Some ball must be doubling."** False, even for affine-geodesic metrics on R^n ([opus2/result.md](collab/opus2/result.md), Theorem 1).
- **Charts from finitely many distance functions.** One metric on R^n, n >= 3, defeats all of them ([distance-charts.md](collab/opus2/distance-charts.md), Theorem 5).
- **Almost-odd distance functions at one point, for all z.** This fails at every point of some normed spaces ([almost-odd-existence.md](collab/opus2/almost-odd-existence.md), Theorem 9). The corrected condition (AO) is in the same file.
- **Generic or fast multiscale metrics with dim_H > n.** Such limits have dim_H = n ([opus3/result.md](collab/opus3/result.md), Theorem B).
- **Johnston-Ranicki, Cor. 1.6, as an input.** Hebestreit, Land, Weiss and Winges (arXiv:2406.14677v2) show that two results behind it contradict each other as stated. Theorem R avoids it.

## Being worked on here now

To avoid duplicate work:

1. Existence of a good point, or a G-space without any.
2. Adversarial audit of Theorems R and P, including the Ranicki-Weiss citations.
3. Audit of Theorem C, and its extension from "odd for all z" to the averaged condition (AO), which holds in all normed spaces.
4. Whether a G-space homeomorphic to R^n can have dim_H > n, starting with tangents that are Carnot groups.

**Not being worked on:** existence of quasiconvex functions near a point of a general G-space (enough by Theorem 6.1); neighbourhoods of points only in Theorem 6.4; a bound on degree witnesses in `reverse.md`; the question at the end of §6 of `controlled.md`, whether a normal ball of an n-dimensional G-space with small eta can contain more than M(n) almost orthogonal directions at one scale; formalization of Theorem 6.1, whose proof is elementary and self-contained.

## Numerical checks

The scripts next to the notes support individual computations and replace no proof. From `collab/`:

    uv run --no-project --python 3.13 --with numpy --with scipy --with mpmath --with python-flint==0.9.0 python -B opus3/kicked_slice.py 4

`opus3/level_topology.py`, `opus3/verify_noncancel.py`, `opus2/check_star.py`, `opus2/check_fold.py` and `opus2/check_odd.py` take no arguments. `opus2-old/sphere_critical.py` also takes none. All seven passed on 2 January 2027, each in under 30 seconds.

Some notes mention working feeds (`collab/opus1.md` and similar) and `collab/astra/result.md`. Those are not published. `divisibility.md` replaces the second one.
