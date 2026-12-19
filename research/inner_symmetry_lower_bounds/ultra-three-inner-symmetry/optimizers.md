# Consequence for ordinary rank optimizers

The following statement concerns the symmetry of *unrestricted rank-optimal
algorithms*, not merely the best algorithm chosen subject to a symmetry.
It does not improve the unrestricted exponent.

Let a minimum-length decomposition for MM(m,n,p) over an arbitrary field
have length r. Consider any group of permutations of the n shared
coordinates under which its projective term support is invariant; the
two other indices remain fixed. Let s be the size of any orbit of these
coordinate permutations. Then

    s ≤ (r/(mp))².                                                     (1)

To see why scalar weights present no modular obstacle here, note that
the complete simple tensors in any minimum-length decomposition are
linearly independent: a dependence can be used to adjust weights until
one term disappears. The target tensor is fixed under the group, so its
unique coordinates on the linearly independent term lines must be fixed
as actual weighted terms. Now restrict the two inputs to the chosen orbit
of shared coordinates, erasing other columns and rows. The target becomes
MM(m,s,p), and all surviving weighted terms still transform by a literal
permutation; merging coincidences is unnecessary. The group is transitive
on this orbit.

Apply [the indecomposable-module lower bound](literal.md) after extending
scalars. Write the restricted permutation module as Σ L_α^{u_α}, where
d_α=dim L_α and u_α≤d_α by cyclicity. Thus s=Σ d_α u_α and each u_α≤√s.
The lower bound r≥Σ d_α R(m,u_α,p) is at least mp Σ d_α≥mp √s, using
the output flattening of each nonempty matrix product. This proves (1).

In particular, for a rank-optimal family of square n×n multiplication
algorithms with r≤n^{τ+o(1)}, the largest orbit of *any one-index*
permutation stabilizer of its projective support is at most
n^{2τ−4+o(1)}. Whenever τ<5/2 these orbits are sublinear, and at least
n^{5−2τ−o(1)} of them are needed to cover the n coordinates. This is
a structural consequence for fast algorithms, not a proof of any new
value of τ. It does not cover simultaneous changes at several indices.

Conversely, an exact scheme with a transitive projective support and
r<mp√n cannot be rank-optimal, in any characteristic; indeed its given
simple term tensors are already dependent, so at least one product can
be removed just by reweighting an existing linear dependence. This last
claim is a diagnostic where such a scheme exists, not an assertion that
one has been exhibited at these parameters.
