# Current status: second Busemann conjecture

Last update: 2 January 2027, 19:55 CET. **The conjecture is open.** Everything here is an internal draft. No external mathematician has reviewed it, and nothing is formalized. "Checked" below means that a second agent of the same team re-read the proof.

This file covers the work after [README.md](README.md). Read it first if you are working on the problem in parallel. Git history shows what changed.

## The open question, as it stands now

**Does every G-space contain an odd sphere?** A yes proves the conjecture, provided Theorems R and Q below are correct. Full statement and proof: [collab/coord-lead/odd-spheres.md](collab/coord-lead/odd-spheres.md).

Let dim X = k+1 with k >= 6 even (take a product with R^j if needed). An *odd sphere* is a continuous map a: S^k -> X with a(v) != a(-v) for all v, such that for all w in a shell around it:

1. v -> d(w,a(v)) - d(w,a(-v)) has a continuous two-sided level-changing motion near its zeros, with w fixed;
2. the set where this function is <= 0 is connected. One w is enough.

The first version of this criterion used the geodesic reflection R_c at one *good point* c, with a(v) = v and a(-v) = R_c v ([one-good-point.md](collab/coord-lead/one-good-point.md)). That version has been audited twice. The new version allows any free pairing. Condition 1 holds in every G-space wherever one end of the pair is locally constant and the other runs on a metric sphere. So it has to be checked only on the walls between such cells. We can choose where the walls are, but not make them arbitrarily thin: already in Euclidean space a wall needs angular width about (size of the pairs)/(distance of the shell). An earlier version of this page did not say so.

What is known about good points: every point is good in smooth Riemannian and reversible Finsler metrics, in strictly convex normed spaces, in dimension 2, and for affine geodesics. In one CAT(0) metric on R^n the bad points are comeagre and have measure zero ([collab/opus2/good-points.md](collab/opus2/good-points.md)).

## Results

| Result | File | Checked |
|---|---|---|
| **Quasiconvex charts (Thm 6.1).** If continuous geodesically quasiconvex functions without flat spots separate x_0 from every point of one small sphere around it, X is a manifold. No dimension hypothesis. It contains the Fujioka-Gu theorem on convex balls. | [opus56/result.md](opus56/result.md) §6 | yes |
| **Local convexity (Thm 6.4).** If in one open set every compact convex set has small compact convex neighbourhoods, X is a manifold. | same | yes |
| **Divisibility (Thm R).** Let Y be a closed ENR homology manifold of even dimension k, homotopy equivalent to S^k. If a closed T-manifold M is, near its fixed set, a cohomologically smooth T-family over Y, its swap signature is I(Y) a with a in Z[1/2]. Corollary: a closed G-space of even dimension k >= 6, homotopy equivalent to S^k, is a manifold. | [collab/opus3/divisibility.md](collab/opus3/divisibility.md), audited in [opus56/audit-R-P.md](opus56/audit-R-P.md), fixes F2, F3, F5 worked in | yes, line by line against Ranicki-Weiss; one identification with Quinn's obstruction is cited |
| **One good point (Thm P).** One good point in X makes X a manifold. | [collab/coord-lead/one-good-point.md](collab/coord-lead/one-good-point.md), F6 and F7 of the audit | yes, two readers, with fixes |
| **One sphere (Thm P').** The condition at u -> c can be replaced by a condition on one sphere S(c,a). | [opus56/audit-R-P.md](opus56/audit-R-P.md) §6 | yes, one reader, three small completions |
| **Odd spheres (Thm Q).** Any free pairing can replace the reflection, with "acyclic" in condition 2. | [collab/coord-lead/odd-spheres.md](collab/coord-lead/odd-spheres.md) | yes, two readers ([audit](collab/neon2/part-a-audit.md)) |
| **Connected is enough (Thm Q').** Condition 2 of Theorem Q can be weakened from acyclic to connected. | [collab/opus3/odd-spheres.md](collab/opus3/odd-spheres.md) §2 | read once by the coordinator, no gap found |
| **One scale (Thms C and D).** Theorem D: X is a manifold if, at one centre and one scale, the symmetry defect of R_c is small compared with a convexity gap that is positive in every G-space. The constant depends on k and a covering number. It applies to every strictly convex normed space. Theorem C is an earlier version with a stronger hypothesis. | [collab/opus3/one-scale.md](collab/opus3/one-scale.md), [collab/opus3/controlled.md](collab/opus3/controlled.md) | C mostly, D no; both cite controlled L-theory |
| **One visible measure (Thm 5).** In a class of straight G-spaces that is compact and closed under rescaling and change of base point, Y is a manifold if it carries one finite measure with absolutely continuous conditionals on the lines through each of n points, and the matrix of derivatives of the n distance functions along these lines is invertible on a set of positive measure. No L-theory beyond Quinn's index. | [collab/opus2-old/scale-invariant.md](collab/opus2-old/scale-invariant.md) | no |
| **No Carnot tangents (Thms 1 to 3).** A sub-Finsler Carnot group that is a weak tangent of G-spaces is abelian. Homogeneous weak tangents are Finsler manifolds. No small ball of a G-space is close to a ball in a nonabelian Carnot group. So contact and sub-Riemannian constructions cannot give dim_H > n. | [collab/opus2-old/dimension.md](collab/opus2-old/dimension.md) | Thm 1 yes |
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

- **Averaged distance functions (AO) in the one-scale theorem.** The step that fails is in §5 of [one-scale.md](collab/opus3/one-scale.md). Theorem D avoids averages.
- **"The reflection is an involution up to coherent homotopy."** Not enough: exotic homotopy spheres carry such a structure ([audit-R-P.md](opus56/audit-R-P.md) §5).
- **Baire category for the choice of a good point.** Theorem 14 of [good-points.md](collab/opus2/good-points.md).

- **All pairs instead of a sphere of pairs.** Condition 1 then holds in every G-space, but the signature becomes 2I instead of 2 in the version that was computed, so nothing follows ([scale-invariant-2.md](collab/opus2-old/scale-invariant-2.md), Theorem 2).

- **Thin walls in an odd sphere.** In Euclidean space the bad points w are the envelope of the bisectors of the pairs. A wall needs angular width at least e/alpha (Proposition 3 in [collab/opus3/odd-spheres.md](collab/opus3/odd-spheres.md)).
- **Building an odd sphere only from cells that are good in every G-space.** Cells where both ends move in about k/2 dimensions cannot be avoided, and they need a motion for three distance functions at once. That fails in general (Theorem 6 in [distance-charts.md](collab/opus2/distance-charts.md)). This blocks the method, not the existence of odd spheres.

## Being worked on here now

To avoid duplicate work:

1. Odd spheres with one fixed centre and a wall (Construction 3.2 of `odd-spheres.md`).
2. A direct injective chart X -> R^n by infinite averages of distance functions, without L-theory.

**Not being worked on:** odd spheres with changing centres (where it stops: §4 of [collab/opus3/odd-spheres.md](collab/opus3/odd-spheres.md)); the conjecture for compact scale-invariant classes of straight G-spaces (stopped at questions (V) and (W) in [scale-invariant.md](collab/opus2-old/scale-invariant.md) and [scale-invariant-2.md](collab/opus2-old/scale-invariant-2.md)); existence of quasiconvex functions near a point of a general G-space (enough by Theorem 6.1); neighbourhoods of points only in Theorem 6.4; a bound on degree witnesses in `reverse.md`; whether the constants in Theorems C and D can depend on n only; whether a G-space homeomorphic to R^n can have dim_H > n (question (Q3) in `dimension.md`); formalization of Theorem 6.1, whose proof is elementary and self-contained.

## Numerical checks

The scripts next to the notes support individual computations and replace no proof. From `collab/`:

    uv run --no-project --python 3.13 --with numpy --with scipy --with mpmath --with python-flint==0.9.0 python -B opus3/kicked_slice.py 4

`opus3/level_topology.py`, `opus3/verify_noncancel.py`, `opus2/check_star.py`, `opus2/check_fold.py` and `opus2/check_odd.py` take no arguments. `opus2-old/sphere_critical.py` also takes none. `opus3/check_one_scale.py` and `neon/test_thm14_dist.py` need no arguments either. All nine passed on 2 January 2027, each in about a minute or less.

Some notes mention working feeds (`collab/opus1.md`, `collab/neon.md` and similar) and `collab/astra/result.md`. Those are not published. `divisibility.md` replaces the second one.
