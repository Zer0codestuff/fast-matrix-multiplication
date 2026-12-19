# All degrees and all fields when scalar weights are also preserved

Distinguish two models. In the **projective** model the group permutes
the lines of the rank-one terms, without requiring the scalar weights to
be permuted. In the **literal** model the weighted simple tensors are
permuted. The prime-power result in [field-dichotomy.md](field-dichotomy.md)
works in the weaker projective model. The following supplies a global
non-semisimple lower bound in the literal model, even at mixed-prime
dimensions, without assuming the group order is invertible.

Over any field K let e_lit,K(n) be the minimum for some transitive
permutation group on the shared index in the literal model. Then

    liminf log_n e_lit,K(n) = 1/2 + ω_K(1,1/2,1),
    limsup log_n e_lit,K(n) = 3.

These are restrictions on algorithms. They make no statement about
unrestricted rank, and the general mixed-degree projective lower bound
in positive characteristic is **not** claimed.

## Lower bound using indecomposable modules, not ordinary Fourier projections

Extend scalars to an algebraic closure and let V be the degree-n permutation
module of the transitive group G. As a finite-dimensional group module
write V=⊕_α L_α^{u_α}, with pairwise nonisomorphic indecomposables L_α
of dimensions d_α. Because V has a cyclic vector (one coordinate vector),
u_α≤d_α even when the representation is not semisimple: project that
vector onto the u_α copies of L_α. If those u_α vectors are linearly
dependent in L_α, their common linear relation persists under every
linear combination of translates, contradicting cyclicity in the entire
direct summand. In particular u_α≤sqrt(n), since n=Σ d_αu_α.

Aggregate products by projective output line z. Each resulting bilinear
coefficient matrix M_z, in m by p blocks of size n by n, is a module
homomorphism V^p→V^m: literal term invariance makes the aggregate at this
fixed output line invariant under conjugation by every group element.
It is enough to assume this homomorphism property for each aggregate.
No conclusion here asserts it follows just from projective term-support
invariance in modular characteristic. Each M_z has ordinary rank at
most the number of products aggregated into it.

Recall a standard elementary consequence of the finite-dimensional
Krull–Schmidt theorem. End_G(L_α) is a local algebra, with residue
division algebra equal to the algebraically closed base field. A
composition L_α→L_β→L_α for nonisomorphic indecomposables is noninvertible:
otherwise L_α splits off L_β. Thus reducing an arbitrary block module
map M:V^p→V^m keeps a scalar matrix Mbar_α in each type (reduce its
same-type entries modulo the local radical) and sends cross-type entries
to zero; this respects sums and compositions. Moreover

    rank_K M ≥ Σ_α d_α rank_K Mbar_α.                                 (*)

Here is a direct elimination proof of the inequality. A nonzero
residue entry in a same-type block is an invertible endomorphism of
L_α. Move it to a pivot position, scale it to identity, and clear the
rest of its row and column by invertible module row and column operations
on the source and target copies. This splits off an identity on one
copy of L_α. In the reduced scalar matrices these same operations perform
an ordinary pivot on α and preserve ranks on all other types (products
through a different indecomposable are radical). Repeat to split off at
least rank Mbar_α identity copies of every type, proving (*).

Each (i,k) coefficient of the target is identity on V. Its reduced block
on type α is the identity on the multiplicity axis of size u_α. It follows
that Σ_z (Mbar_z,α)⊗z reconstructs precisely MM(m,u_α,p). Hence
Σ_z rank(Mbar_z,α)≥R(m,u_α,p), and (*) gives

    r ≥ Σ_α d_α R(m,u_α,p).

For m=p=n, split a width L=ceil sqrt(n) into ceil(L/u_α) chunks as in
[transitive.md](transitive.md). Thus r≥[n/(2L)]R(n,L,n) over the algebraic
closure in **every characteristic**. Extension leaves the rectangular
exponent unchanged, as in the main prime-power proof.

The upper bound along a subsequence uses prime powers ℓ^a with
ℓ≠char(K) (any prime in characteristic zero): the monomial algorithms
and trace descent of the prime-power construction preserve the actual
weighted terms, not just their lines. The limsup upper bound is naive and
is forced along primes by the cyclic-shift theorem in the projective model.
This proves the two limits. Over F2, where nonzero scalars are all 1,
literal and projective permutations also agree on a reduced term support
with no canceling duplicates.

The proof here concerns exact invariant algorithms and uses the
classification of a fixed module over a finite-dimensional algebra;
no claims about specialization of indecomposable decompositions in
degenerating families are needed.
