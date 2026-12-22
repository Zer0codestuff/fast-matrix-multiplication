# One frozen opposite factor makes the DPS48 middle palette analytically reciprocal

At the literal normalized DPS48 rank-two-core seed, use the legal normalized six-variable D948 marked palette and fixed labeling of its 16 remaining summands. Work in characteristic zero and in the canonical rational D956 physical gauge. Near this seed, require the 16 core factors to have physical matrix rank at most two.

**If even one of the 16 opposite physical factors (mode 2) is held projectively to its value from the five-parameter D887 reference, then the only local completion is that reference, up to per-summand factor scaling.** The reference is evaluated at the same four outer palette parameters and the same middle coordinate \(x_1\); it uses \(y_1=1/x_1\). This is an equality of formal germs over any characteristic-zero field containing the rational seed, and of real or complex analytic germs. In particular with the outer parameters fixed at base, a sixth-direction deformation must move every one of the 16 opposite projective factors. No conclusion is made about completions whose every opposite factor moves, a different local branch away from this seed, a changed rank profile, or global matrix multiplication rank.

There is a second criterion with the same conclusion. Freeze to the D887 reference **any two** outer flags, one from each of the groups below. For mode 0 the flag is the column space of its physical 4×4 matrix; for mode 1 it is the row space. Define slot set \(J=\{0,1,4,7,8,10,11,13\}\) in zero-based core ordering, and \(J^c\) its complement. Group I consists of mode-0 slots in \(J^c\) and mode-1 slots in \(J\); group II is the reverse assignment. The flags can be allowed containment instead of equality because every chosen rank-two minor is a unit at the base.

## Exact linearization and rank witness

Use the concise 8×8×8 residual and its exact rational maps back to the three physical 16-dimensional modes. Near the seed these maps are rational in the palette parameters with unit denominators: use the eight selected fibers and invert the 8×8 row block. Normalize each of the first two factors in each slot by one fixed pivot, leaving 352 scalar core unknowns. The 512 concise Brent equations and 192 chosen \(3\times3\) Schur minors cut out the required core in this chart. Over the base field, every nearby exact core has its factors in these concise modes: each mode flattening has rank eight and each opposite Khatri–Rao factor list has rank 16 at the seed, which is an open property (the latter checked independently below). Thus one can use the normalized 352 coordinates without adding nonconcise unknowns.

The exact core Jacobian has rank 351: a nonsingular 351-minor is found modulo 7 and actually inverted over Q; a kernel vector with its shared free-coordinate derivative equal to 1 is verified in all 704 equations. Call that free derivative \(\lambda\), where the coordinate is slot 15, mode 2, concise coordinate 7, base value −15. Compute derivatives with respect to the middle coordinates \(x,y\) by literal differentiation of the projector rational formulas and
\[
  \mathrm d(FB^{-1})=(\mathrm dF-FB^{-1}\mathrm dB)B^{-1}.
\]
All 704 right-hand sides for each of the two parameter directions are checked against the exact linear solve. With outer coordinates fixed, the core tangent therefore consists exactly of the three scalars \((\mathrm dx,\mathrm dy,\lambda)\).

For **each** mode-2 slot, the freeze condition gives the same row space
\[
 \mathrm dx-\lambda/15=0,\qquad \mathrm dy+\lambda/15=0.
\]
Use any nonzero base coordinate to form the ordinary linear equations that two vectors define the same projective line; the row rank is exactly two and the literal projective equations are checked for all 16 slots. A freeze of a flag in group I gives the single equation \(\lambda=(105\,\mathrm dx-15\,\mathrm dy)/8\); in group II it gives \(\lambda=(75\,\mathrm dx+15\,\mathrm dy)/4\). Distinct groups differ by \(45(\mathrm dx+\mathrm dy)/8\).

## From tangent to an actual local theorem

Treat the four outer coordinates and \(x\) as independent inputs. Their 5D D887 solution on \(y=1/x\), transported to the same canonical physical gauge slotwise, is exact and satisfies every reference-coincident freeze. Holding the inputs constant at their base values in the derivative, either a single opposite projective freeze or two flagged restrictions from opposite groups forces \(\mathrm dx=0\), hence \(\mathrm dy=\lambda=0\). The combined Jacobian in the 353 unknowns (the normalized core coordinates and \(y\)) is thus injective. Choose 353 independent equations from the fully overdetermined list. Formal implicit-function uniqueness applies since the corresponding minor is a unit; analytic uniqueness follows likewise over R or C. The known D887 reference is a solution of all equations, so formally every completion coincides with it. In particular a ramified sequence of formal arcs does not evade the condition by hiding its first movement at a higher order.

## Reproduction and full reference bridge

- `f472-replay/verify_F481_D948_middle_exact_frozen_tangent.py 7 28` (project venv) gives exact Q factors of the tangent solves and every freeze row-space; JSON SHA-256 7c70e8dd7567b10f37547b3781624ac2c7a987e69a76631c72d4f24163aa8280. All three Khatri–Rao ranks are 16.
- `verify_F482_D887_exact_D956_gauge.py` proves the exact rational conjugacies at every vertex, not just at samples, by comparing a common selected cyclic-projector frame and all 1536 local projector coefficient identities. Every unnormalized reference trace is a nonzero constant, with product one in every slot. The gauge at each vertex depends on the local parameters alone. The Jacobian of each outer map is invertible at the base, and the explicit rational inverse used in F477 has unit denominators there. JSON SHA-256 86ea2c321461e42dbe3228e8b21f7f36c33127a95aa99fa6918917fa6998211f.
- `verify_F483_D887_ranktwo_reference_base.py 7 28` checks all 352 normalized base coordinates literally in the prescribed order, not merely equality of the tensors. JSON SHA-256 d25c1eabee8bb60cf519a20bdefd96c7279377e22aabe26bd4ab3faa7d2fea37.

This is stronger than the F480 all-channel freeze only in the germ and preserves the rank-two profile hypothesis.
