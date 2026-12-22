# A2067 — A single coefficient-relation update cannot shorten a separated packet decomposition

Let a tensor have a specified direct presentation as the sum of
packets T_p of exact local ranks r_p, presented with these product
counts. Fix one mode as the slice mode. Group the terms within each
packet by their proportional slice-mode factor, writing
T_p = Σ_(g in p) a_g ⊗ M_g, with each M_g supported in intrinsic
opposite marginals B_p, C_p. Minimality of each packet gives
Σ_(g in p) rank(M_g) = r_p. Assume that for distinct p and q,
B_p ∩ B_q = C_p ∩ C_q = 0. No direct-sum assumption on the full
collections of all marginal subspaces is made.

Consider any single exact coefficient-relation update
`M_g → M_g + c_g Z` with Σ_g c_g a_g = 0. Z is any matrix in the
opposite pair space (arbitrary rank, coefficients and field). Then
the sum of the updated matrix ranks is at least Σ_p r_p. In
particular, simultaneously refactoring every updated matrix at its
optimal rank cannot shorten the tape by this change.

## Projection lemma

A matrix Z of rank k, with image U and row space V, admits
projections preserving arbitrary fixed opposite marginals B, C
pointwise, such that the projected Z has rank at most
`α = max(0, dim(U∩B) + dim(V∩C) − k)`.

Indeed, let U₀=U∩B and V₀=V∩C have dimensions u,v. Treat Z as an
isomorphism V*→U. Choose a (k−v)-space L in U containing U₀ when
u≤k−v and contained in U₀ otherwise. Take a common complement D
to L and Z(ann(V₀)) in U. Equal-dimensional subspaces always have
a common complement over any field: pair bases of their disjoint
quotients by their intersection, take the paired sums, and extend
off their full sum. Therefore D is the image under Z of the dual
of a retraction V→V₀, and dim(D∩U₀)=max(0,u+v−k).
Choose a retraction U→U₀ killing a complement to D∩U₀ inside D:
that complement is disjoint from U₀, so this is possible.
The retractions on U,V extend to the full paired spaces with
identity on B,C, since the maps agree on U∩B and V∩C. Their projected
Z has rank α, as claimed.

## Cost comparison

Set k=rank Z and u_p=dim(im Z∩B_p), v_p=dim(row Z∩C_p).
For any affected matrix in packet p, Sylvester's rank inequality
gives
`rank(M_g+c_g Z) − rank(M_g) ≥ k − u_p − v_p`.
To see this, concatenate bases of the column and row spaces of the
two summands, with an invertible block-diagonal middle matrix.
The two outer concatenations have ranks at least
rank(M_g)+k−u_p and rank(M_g)+k−v_p, respectively.

Only packets with α_p=u_p+v_p−k>0 can possibly save anything.
There is at most one, since pairwise disjointness gives
u_p+u_q≤k and v_p+v_q≤k. If no such packet exists, all matrix
ranks are individually nondecreasing. Otherwise let p be that
packet and S_p=Σ_(g in p)c_g a_g. If S_p=0 its complete subtotal
is unchanged, hence local minimality prevents any gain. If S_p≠0,
at least one exterior packet q is affected. Its affected matrices
each cost at least α_p, because u_q+v_q≤2k−u_p−v_p.
Meanwhile p's *total* gain is at most α_p: project the updated
tensor T_p+S_p⊗Z into B_p,C_p by the lemma. The original T_p
survives and the projected correction has rank at most α_p, so
subadditivity gives R(T_p+S_p⊗Z) ≥ r_p−α_p. This cancels
the exterior charge and proves the assertion. If the slice
marginals also intersect pairwise trivially, S_p≠0 requires at
least two exterior packets, and the same reasoning gives a
strict positive charge.

## Scope of the application

A2052 proves the hypotheses in all three modes of the new A2031
exact strict153 tape, by unit certificates. Thus a one-dimensional
opposite-coefficient relation update, even with arbitrary new
dyads and a high-rank matrix in the free two-mode space, cannot
reach 152 in any field. This is stronger than the fixed
binary mixed-dyad-dictionary restriction: it allows the matrix
banks to change freely and only constrains the number of
simultaneously used coefficient relations to one. It leaves open
multiple genuinely coupled coefficient directions, physically
new slice-mode rays, and all global rank questions.
