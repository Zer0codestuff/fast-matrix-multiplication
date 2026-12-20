# A rank-two output-moment candidate must have osculating-plane motion

Rational exact 6×2×8, hypothetical R≤71. This is a further necessary
condition; it does not yet exclude all output rank-two cases. The
scalar Hessian lower ≥4 used below is F402.

Fix generic contracted direction t. Regarding the left pivot a as
variable, let V(a) be the output span of the moment tensor. Suppose
it has generic dimension two (dimension zero/one is already F350/F377).
At a nonsingular generic point, differentiation of V as a Grassmannian
map gives dV: left-pivot directions → Hom(V,W/V). For any normal
covector η on W/V, write N_η for its composite into V*. Symmetry
of all third derivatives of the moment Hessians says, for every
right input y and left directions x,z,u,
  N_η(x) [M(a)(z,u,y)] = N_η(z) [M(a)(x,u,y)].
This follows by differentiating in affine coordinates of a and then
projecting off V; derivatives of the V-valued coefficients contribute
zero in the quotient. If some N_η has rank two, then for x∈ker N_η
the right hand side shows M(a)(x,−,−)=0. All scalar Hessians would
have rank at most two on a dense open, contrary to F402. Thus the
linear space of matrices {N_η} consists entirely of rank≤1 matrices.

A rank-one linear matrix space either has a common row ray or a common
column ray (otherwise two members have independent row and column
rays and their generic sum has rank two). If the common ray is on the
left-pivot covector side, the Grassmannian map V(a) has differential
rank at most one. Otherwise, there is a shared line K(a)⊂V(a)
annihilated by all N_η. Choose local frame v(a),w(a) of V with v
spanning K. Then dv=α v+β w (no quotient derivative for v).
Exterior differentiation and projection off V give
  β ∧ overline(dw) = 0.
If the differential rank of V is ≥2, overline(dw) has at least two
independent scalar 1-forms, so β=0. Hence K is projectively constant
in a. This argument also applies if a fixed line is apparent directly.

### Excluding a fixed plane or a moving plane with a fixed common line

If V is constant in a, pole separation places every im S_G(t) inside
V_t. Pick two residue output vectors at fixed generic right inputs
that span V_t generically in t. They are polynomials of degree≤2 in t,
so one fixed output subspace U of dimension≤6 contains V_t for all
generic t. The output quotient by U has zero residue tensors, and
its projected decomposition can be restored to the original by
at most 2 dim U balanced coordinate dot products (F402). They are
inactive in the residue criterion. This restored decomposition must
have at least 96 products by F350, so R≥84.

Suppose V(a) moves but contains an a-independent line K_t. Project
by K_t at fixed generic t. This gives a varying rank-one output moment.
The scalar Hessian integrability and pole argument of F377, applied
to this quotient at that fixed t, forces all active quotient left rays
to lie in one 2-plane. If no original nonzero residue group is
contained in K_t generically in t, all original active rays lie there.
If one such group does occur, choose one generic right input whose
residue output polynomial spans K_t generically in t; one fixed
subspace U of dimension≤3 contains it. Project by U. Any residue that
could survive this projection was already active after projecting by
K_t and has left evaluation in the same 2-plane. Add at most 2 dim U
balanced coordinate products to restore the full output. The restored
tensor still has active span at most two by construction (new coordinate
dot products are inactive). F402 gives restored rank at least 88
for active span≤2 (the elementary full 2-row lower suffices), whence
the original R≥82. Thus both constant intersection cases contradict
R≤71.

### The remaining curve profile

We must have generic dV rank exactly one. Write dV(x)=α(x)D for
its single left-pivot differential α and an internal map D:V→W/V.
If D had rank two, choose two normal covectors whose restrictions
along D span V*. The symmetry relation above, with x∈ker α and
α(z)≠0, then puts ker α in the common left Hessian kernel. All
scalar Hessians would have rank at most one, contrary to F402.
Hence D has rank one. Its kernel K(a) is a line in V; it is not
constant in a by the preceding exclusions. Then dv lies in V and
varies projectively, so V(a) is the osculating 2-plane of the curve
of K(a). The same exterior identity shows the variation of K uses
the one motion direction of V.

Finally each active pole hyperplane ({a:a·λ_G=0}) must be
contracted to a point of the Grassmannian image curve. A rational
Grassmannian map is defined at the generic point of a divisor by
primitive Plücker coordinates. Along the active pole, the limiting
plane contains im S_G by taking the leading moment residue. If
that divisor mapped dominantly onto the image curve, every generic
plane would contain the same nonzero residue direction. We have
already shown a common fixed line is impossible. Thus the pole
hyperplane maps to a single image point. This does not yet show
that such a contracted arrangement with span six is impossible.
