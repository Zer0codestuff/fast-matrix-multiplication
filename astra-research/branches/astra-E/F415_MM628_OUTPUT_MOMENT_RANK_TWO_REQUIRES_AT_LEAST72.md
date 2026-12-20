# A generic output-moment rank-two chart for rational 6×2×8 requires at least 72 terms

Combines the independently audited osculating and line-balance reductions
F410/F412 with rigidity of very small active projective groups. This
still does not establish a global lower above 68; the hypothesis is
**generic output-moment rank at most two**.

Assume R≤71. By F350/F377 the moment rank is exactly two, and F410/F412
apply: the plane is osculating, all pole divisors are naturally colored
by the contracted curve point, and bichromatic lines are balanced.
Fix any active group i, with (n_i) original scalar products. Repeat
the two restricted columns argument from F412, projecting away only a
fixed coefficient subspace of dimension (u_i) containing the residues
of the remaining groups of its color. The argument gives the stronger
accounting formula
  R ≥ 2(40−u_i)+n_i,
since the two individually injective target maps have 40 coordinates
each before the output quotient. Here always (u_i≤6) by choosing
at most two independent quadratic residue output polynomials at
generic right inputs. Consequently every active group satisfies (n_i≤3).

## Equality pressure forces rank-one left and right pencils in every active group

The generic image of (S_i(t)) is a line or plane inside its color
plane. It always lies in the fixed span of the (n_i) output vectors
in that group.

- If (S_i(t)) generically spans its color plane, *all* residues of
  that color are already in that fixed span, so (u_i≤n_i≤3), which
  is impossible in the displayed accounting formula at R≤71.
- Otherwise (S_i(t)) supplies a generic image line in some fixed
  subspace of dimension (q_i≤n_i). All same-color residues lie in
  the sum of this subspace and the coefficient span of *one* further
  quadratic output residue polynomial independent of this line
  (when no further direction exists, only the first subspace is
  needed). Thus (u_i≤q_i+3≤n_i+3). A singleton group would give
  R≥73, a two-term group R≥72. Therefore **all active groups have
  three products**, each residue image is generically one-dimensional,
  and that moving line has fixed coefficient span of dimension 3
  (dimension ≤2 would again force R≥73).

If a three-product active group had rank-two left pencils, they would
be proportional by constant weights (F350). The matrix residue
polynomial (S_i(t)) would then have degree at most one; a nonzero
column polynomial generates its generic image line and has fixed
coefficient span at most 2. Contradiction. Hence every active group
has rank-one left pencils with a constant common left row direction.

The three original output vectors of the group must be independent
(the moving image spans 3). In that basis the three rows of (S_i(t))
are (s_r(t)eta_r^perp(t)), with (s_r) linear and nonzero.
Generic rank one implies the three nonzero linear right pencils
(eta_r^perp(t)) are projectively proportional. If one had rank
two, all would be proportional by constant weights, and after
factoring the common right pencil the output image would be generated
by a polynomial of degree at most one. Again impossible. Thus all
three right pencils instead have rank one with the same physical
outer right direction. Their actual right input linear factors
therefore live in a subspace of dimension at most two (the two
contracted rows using that single physical right direction).

## The extra term in the bichromatic line accounting

There are at least two colors: otherwise the residues, and hence the
full moment, would all lie in one a-independent output plane, already
ruled out in F410. Pick pivot group i and a bichromatic line through
it containing another active group j. Restrict left columns and
project outputs as above. The groups on this line other than i are
terms of one balanced line block after restriction. Its right-input
flatten rank (r_0+r_1) is bounded by the dimension of its actual
right factor span, which is **strictly below** the number of its
original terms: among them, the three terms of j span at most two
right directions. Restriction or projection can only lower this span.

All other blocks retain the usual bound by the sum of their two
diagonal-map ranks. Therefore outside pivot i there must be at least
(34+34+1=69) products, and adding the three pivot products gives
(R≥72), contradiction.

In particular for **all** rational R≤71, generic output moment rank
must be at least three. As before, this is only a necessary Yang
chart condition, not a bound for unrestricted rational matrix
multiplication.
