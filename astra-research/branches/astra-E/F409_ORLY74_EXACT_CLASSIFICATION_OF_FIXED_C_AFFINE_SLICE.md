# Exact affine-pencil locus in a fixed transverse slice at Orly 2×6×8/r74

On the specifically normalized 15-dimensional transverse tangent **linear
slice** for fixed C, an affine displacement of A can be continued exactly
iff it lies in the union of **four maximal affine-pencil carriers**: three
7-dimensional vector subspaces and one 5-dimensional vector subspace.
The coefficients are over Q (and the same support/identity classification
holds over characteristic-zero extensions). This is not a classification
of all nonlinear continuations, arbitrary gauges, or all decompositions.

Fix the first nonzero A coordinate in each product, hold C constant,
and eliminate B using 74 pinned independent A⊗C dyad rows. Let P=A₀⊗C,
Y=P B₀. Write `N(u)` for the dyad change linear in a slice coordinate u.
With I the pinned rows,
  M(u)=P_I⁻¹ N_I(u),     E(u)=N(u)−P M(u).
The restricted tensor is exact at (A_0+t u) iff
`E(u) (I+t M(u))⁻¹ B₀=0` for generic t (and t=0 in the anchor chart).
The transverse first-order data give E(u) B₀=0. Consequently the homogeneous
quadratic equations `E(u) M(u) B₀=0` are necessary.

- **F404:** independent basis of the actual 47 quadratic coefficient
  equations in the 15 transverse coordinates. Sources are the exact F331
  fixed-C tangent (dimension50) and the F341 choice of linear complement to
  the dimension35 physical gauges. This does **not** quotient arbitrary
  affine lines by gauges; the conclusion concerns this fixed complement.
- **F406:** recurse by an exact linear factor of a homogeneous polynomial
  equation that splits completely on the current linear subspace. Branch
  on both factors (or the only factor in a square); recompute the full
  specialized quadratic row space over Q after each restriction. At
  termination no nonlinear unresolved branch remains: 552 distinct
  subspaces evaluated, 500 branching nodes and 52 linear leaves on each
  of which all 47 quadrics vanish identically. For each branch the
  solution locus is the union of the two intersections; no discarded
  modular samples or irreducibility heuristics occur. Remove contained
  carriers by exact rational row-space inclusion: maximal leaf indices
  0,1,2,20, of dimensions 7,7,7,5.
- **F407:** every leaf has exact joint continuation. For its list of
  generating displacement directions build the smallest subspace
  `K=span{B₀ columns, M_i B₀ columns, M_i M_j B₀ columns,…}` by
  finite exact rational saturation. The computed `K` is invariant under
  each M_i and annihilated by each E_i. Thus for every tame rational or
  formal chart parameter vector t, `(I+Σ t_i M_i)⁻¹B₀` lies in K and
  solves the full 9216-entry tensor identity. This verifies simultaneous
  continuation, not a collection of separate affine lines. All 52 leaves
  passed (equivalently only the four maximal need be tested).

So the necessary quadratic equations describe exactly the regular affine
family locus in this specific transverse slice. The conclusion says
neither that the full local germ has dimension seven nor that a boundary
is incompatible; in fact F380 already exhibits a much larger unobstructed
formal tangent through cubic order, and F386/F401 give independent joint
C-moving nonlinear constructions.
