# The abelian sector argument for graph tensors

There is a convenient extension of the three-index theorem. Take any
finite loopless graph (parallel edges allowed), a vector space V_e
on each edge, and one tensor factor for each vertex. The graph tensor
places the identity pairing of V_e and V_e* on its two endpoints and
groups the incident spaces at each vertex. The ordinary matrix
multiplication trace tensor is the triangle graph tensor. Assume an
independent finite abelian semisimple group acts on each edge space
and its dual, split over the field.

Then the minimum rank among projectively stable algorithms for this
graph tensor is exactly the sum of ordinary ranks of all character
blocks, with one choice of edge character per edge. Each block is
itself a graph tensor with the corresponding multiplicity dimensions.
The same reasoning applies to border-rank families as in
[the three-index theorem](three-index.md).

To count active edge-character assignments of an orbit, let Γ be the
product character group, D the stabilizer annihilator and Q=Γ/D. Orient
edges arbitrarily. For the difference of two active assignments,
let q_e lie in the image Q_e of the edge character group. At every
vertex the incident signed sum is zero in Q, since the weights of
that vertex factor all lie in one coset of D. The number of allowable
difference assignments is therefore

    (∏_e κ_e) |ker(∂ : ∏_e Q_e → Q^V)|,

where κ_e is the edge quotient-kernel size and ∂ is the signed
incidence map. We need |im ∂|≥|Q|. Add the edges one at a time.
The subgroup contributed by an individual edge has order |Q_e|,
and its intersection with the sum of the earlier image subgroups
projects injectively onto a subgroup of Q_e ∩ Σ_(earlier f) Q_f
by reading one endpoint. The injection uses that this edge has two
distinct endpoints. Hence the image grows at least by the factor
|Q_e|/|Q_e∩Σ_earlier Q_f|. Multiplying those factors telescopes to
|Σ_e Q_e|=|Q|. It follows that the number of difference assignments
is at most (∏ κ_e)(∏ |Q_e|)/|Q|=|D|=orbit length.

As in the triangle proof, every projected active orbit contributes
at most one simple term. Counting per block proves the lower bound,
and computing the blocks independently proves equality. This
argument does not give unrestricted graph-tensor additivity.
