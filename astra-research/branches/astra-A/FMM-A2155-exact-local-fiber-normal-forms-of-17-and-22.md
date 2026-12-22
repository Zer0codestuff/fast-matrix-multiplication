# A2155 — Exact local scheme structures for the two frontier cores

This classifies **local exact deformations of the two pinned native
representations**, not all representations of the core tensors and not
their global rank. It excludes any finite-factor rank loss through an
irreducible family passing through those specific native tapes (or
regular arcs issuing from them). A distinct component may still have
rank16 or rank21, and no global 6³/152 formula is found.

## Data and findings

The true ordered factors of the 17-product 12×10×12 and 22-product
16×15×15 cores are obtained by exact rational coordinate elimination
from A2031, not by guessing signs from F₂. A2150 checks that the
physical dimensions and literal compact factors reduce to exactly the
A2146/A2148 binary inputs; all denominators are odd. Freeze the first
nonzero factor coordinate in A and B of each term to its native value
(only two product scalings); those values are units mod 2. A2151 and
A2153 prove the same exact sparse Jacobian ranks over Q and F₂:

| width | variables with scale fixed | Jacobian rank | tangent | known flip tangent span |
|---|---:|---:|---:|---:|
|17|544|532|12|12|
|22|968|948|20|20|

**17 core.** Six disjoint pairs, each sharing a single factor and
independent in both other axes, give exact two-parameter regroupings
(one local GL₂ mixing up to the two scalar gauges). Their products
fill a known smooth 12-dimensional subvariety of the gauge-fixed
fiber, the same dimension as its whole tangent. The completed local
ring is a formal power series ring in 12 variables. In this germ each
pair retains its exact subtotal, and the five leftover singleton
products remain fixed. This is smoothness over Q and in char 2;
no genericity assumption or heuristic dimension count is used.

**22 core.** Six disjoint pairs, four leftover singletons and two
disjoint L-shaped triples. Using 0-indexed local slots, the triples
are (11,12,13) and (14,15,16), with central slots 12 and 15. In each
triple the held A factors are independent and B,C span two dimensions.
Its 3D paired space in 2×2 matrices is the space with a single trailing
entry zero. The rank-one locus is exactly the two rulings where one
of the two corresponding trailing factor-coordinates vanishes. The
outer two products start in different rulings; in a neighborhood,
each stays in its own ruling. The central product can enter either.
Choosing three independent dyads in those rulings yields an exact
basis and its A coefficients are recovered by linear inversion. Each
choice is a smooth 3-parameter chart after the gauge. There are four
products of the two binary choices, with actual dimension 18 each
(the six disjoint pairs contribute another 12).

A2152 exact rational elimination eliminates the image of the Jacobian
from every quadratic term of the tensor equations in the 20 explicit
flip tangent coordinates; A2154 does the same by a separate binary
bit-echelon calculation. Exactly **two independent mixed monomials**
remain in both fields, and no other nonzero quadratic obstruction:

    z_(12→13, B) z_(11→12, C),
    z_(15→14, B) z_(16→15, C).

Each is the pair of directions trying to move the same central factor
away from *both* of its rulings; their cokernel vectors are independent.
Therefore the completed local ring is exactly

    k[[u₁,…,u₁₆,x₁,y₁,x₂,y₂]] / (x₁y₁, x₂y₂).

## Why the quadratic computation suffices to classify the germ

Use an invertible Jacobian minor to eliminate transverse coordinates
formally (successive coefficient solving). After this the remaining
exact constraints are an ideal I in a formal power series ring on the
whole tangent. Choose the four central B/C factor deviations as literal
coordinates x₁,y₁,x₂,y₂; their derivatives are the dual coordinate
vectors of the four flip directions in the displayed monomials. The
other 16 coordinates can be chosen linear and independent at the base.
The known four 18-dimensional charts map isomorphically on completed
local rings to the corresponding coordinate subspaces (their maps
have square invertible differentials onto those subspaces). Each of
those four subspaces therefore lies in the actual solution germ, giving
I⊂J=(x₁y₁,x₂y₂): intersection of the four corresponding coordinate
prime ideals, checked by monomials. The quadratic cokernel calculation
says two actual equations in I have precisely the two independent
quadratic parts spanning J mod the maximal ideal times J. Thus they
have the form A·(x₁y₁,x₂y₂) with a 2×2 coefficient matrix invertible at
0. Its formal inverse gives J⊂I. The 17 chart proof is the same formal
coordinate argument with the full 12-parameter exact pair chart and no
remaining ideal. This reasoning needs no analytic inverse function,
works after algebraic closure, and in char 2 uses ordinary second-degree
coefficients rather than division by two.

For both cores these complete local branches lie in the closed algebraic
variety preserving each original pair/triple subtotal. Consequently any
irreducible component passing through a native point is contained in
that closed set. A preserved pair requires exactly two terms by matrix
rank of the two opposite factors; a preserved L triple has flattening
rank three. A fixed singleton cannot disappear. Thus a regular family
through that native chart with finite limiting factors cannot reach
width16/21 merely by discarding a zero product. This argument does not
exclude paths switching through other components via distant singular
points not on a single irreducible family, non-finite-factor border
degenerations, or discrete unrelated exact formulas.

## Practical consequence and reproduction

The 20-million-step A2144 local binary walks found no saving on these
or the larger 20/25 chart versions; the theorem explains why simple
fixed-width continuous deformations have no chance near the original
charts even with exact nonbinary coefficients. A2148 bounded kernel
search (6.52M nodes) found no simple global three-mode projection
killing every noncore product; this alone is not a no-projection proof.
The better next starting point is an **actual alternate local 18/23
tape** projected from a wider ancestor, then either non-ruling
reparameterizations at that higher width or direct integer refactoring
across two disjoint pairs. Do not iterate elementary continuous
perturbations of the native width17/22 charts again.

Artifacts: A2150 rational compact bases `b8198f76…`; A2151 exact
Jacobian `6bb35fcb…`; A2152 Q quadratic `7d670a2a…`; A2153 independent
binary Jacobian `6cbc5876…`; A2154 binary quadratic corroboration.
