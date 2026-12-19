# Optimal asymptotic cost of transitive symmetry on the inner index

Work over the complex numbers. Let e(n) be the smallest number of scalar
products for exact n×n matrix multiplication among all decompositions
whose **projective simple-term support** is permuted by *some transitive
permutation group on the n shared coordinates*. The group acts on columns
of A and the matching rows of B, with output fixed. Both the group and the
algorithm may depend on n; no particular circuit or tensor-power rule is
fixed. This is a restricted exponent theorem, not an improvement to
unrestricted matrix multiplication. No claim of literature priority.

Let w denote the ordinary rectangular exponent ω(1,1/2,1) over C. Then

    liminf (log e(n))/(log n) = 1/2 + w;
    limsup (log e(n))/(log n) = 3.

**Every prime n has e(n)=n³**, whereas there is a matching subcubic family
at n=q(q−1), q a prime power. Thus an asymptotic claim which pads to a good
size must not be interpreted as preserving transitivity at the original
dimension. No numerical value of an unknown ω is being asserted. Even
the elementary Strassen bound gives w≤1+(log_2 7)/2 by tiling the outer
dimensions into squares of side √n; hence the liminf is at most
1.5+(log_2 7)/2 ≈2.904. The universal liminf lower bound is 2.5 by the
ordinary output flattening. The formula determines the restricted exponent
in terms of a familiar unrestricted **rectangular** exponent.

## A pointwise bound for every transitive action

Put L=ceil(sqrt(n)). For every n≥1,

    e(n) ≥ [n/(2L)] R(n,L,n).                                          (1)

Here R is ordinary bilinear rank, with no symmetry restriction. To prove
this, let G be any transitive permutation group on the n hidden coordinates.
Over C its permutation module splits into inequivalent irreducibles

    C^n = ⊕_λ E_λ ⊗ C^{u_λ},      d_λ=dim E_λ,     n=Σ d_λ u_λ.

Skip components with u_λ=0. The regular module C[G] surjects
G-equivariantly onto C^n via g↦g·e_1, by transitivity; each irreducible
of dimension d occurs with multiplicity d in the regular module. Complete
reducibility gives u_λ≤d_λ and therefore u_λ≤sqrt(n).

Group the simple terms in the algorithm by their projective output line z.
For each such z the first-input coefficient span S_z in (C^n)^n is
G-invariant, because G fixes output coordinates and permutes the terms.
In the isotypic decomposition it must have the form

    S_z = ⊕_λ E_λ ⊗ T_{z,λ},       T_{z,λ} ⊆ C^{n u_λ}.

For example, this follows by decomposing the subrepresentation S_z and
using Schur's lemma on the inclusion into the ambient representation.
For fixed λ, project the first-input coefficient vectors onto one
coordinate of E_λ (discard the other irreducibles). On the second input
choose the matching dual inner-coordinate positions; distinct positions
pair to zero. This restricts the target to MM(n,u_λ,n). The contribution
of output bundle z uses at most dim T_{z,λ} products, by expanding in a
basis of that first-input span and combining the arbitrary second forms.
Thus Σ_z dim T_{z,λ}≥R(n,u_λ,n), and counting total dimensions yields

    r ≥ Σ_z dim S_z ≥ Σ_λ d_λ R(n,u_λ,n).                              (2)

The representation need not be regular, faithful on coefficient spaces
beyond its given action, abelian, or monomial for this lower bound.
Splitting an L-wide inner product into ceil(L/u) chunks of width at most u
shows R(n,L,n)≤ceil(L/u)R(n,u,n). Since 1≤u≤L, ceil(L/u)≤2L/u. Apply this
in (2) and sum d_λ u_λ=n to prove (1).

In fact (2) is exact for any fixed representation in the weaker one-sided
stable-bundle model of [bundles.md](bundles.md): repeat an optimal
multiplication on each of d_λ coordinates of E_λ. Even if G mixes those
d_λ coordinates densely, the span of first-input forms at fixed output
is E_λ tensored with a subspace and is G-invariant. If each E_λ admits
a basis in which G acts by monomial matrices, the *actual projective
terms* of this construction are permuted: each copy uses the same
algorithm; scalar multipliers on the two inputs cancel. Thus the
lower bound is attained in the stronger original model as well.

## Matching sizes: a transitive nonabelian family

Take G=AGL(1,q)=F_q ⋊ F_q^×, acting by **left translation on its group
elements**, a permutation action of degree n=q(q−1) (not the degree-q
action on the field). Its regular representation has q−1 distinct
one-dimensional constituents inflated from F_q^× and q−1 copies of one
irreducible E of dimension q−1. To see the latter, use the basis of
nontrivial additive characters of F_q. Translations multiply each
coordinate by the corresponding character, giving distinct weight spaces;
multiplication by field units permutes these characters transitively.
Any invariant subspace is therefore zero or all of E. This is a monomial
representation. The sum of squares (q−1)+(q−1)^2=|G| accounts for every
irreducible. The q=2 case degenerates harmlessly to two characters.

By the matching construction just given, the optimal rank for this fixed
regular action (not only the weaker bundle model) is exactly

    (q−1) [ n² + R(n,q−1,n) ].                                         (3)

Consequently at these sizes e(n) is at most (3), which is at most
2√n R(n,L,n), since q−1≤√n and R(n,L,n)≥n². This matches the universal
pointwise lower bound up to absolute constants. There is no assumption
that *every* transitive action of these degrees has low cost: the cyclic
regular action still costs exactly n³.

## The two limits

By definition of the rectangular exponent, R(n,ceil(√n),n)≤n^{w+o(1)}
in the exponent sense: for every ε>0 it is O_ε(n^{w+ε}).
Conversely R(n,ceil(√n),n)≥n^w for each fixed n>1. Otherwise tensor powers
of that one scheme supply ranks R(n^k,ceil(√(n^k)),n^k)≤R(n,L,n)^k
by cropping, and padding to the next power bounds all intermediate sizes,
contradicting the definition of w. Rounding the inner dimension changes no
exponents. Apply these inequalities to (1) at all sizes and (3) along
the infinite sequence q=2^k to get the liminf statement.

For prime n, transitivity implies n divides |G|. Cauchy's theorem supplies
an element of order n; as a permutation on exactly n points, it must be
an n-cycle. The single-shift theorem in [README.md](README.md) requires
n³ terms. The naive decomposition is always allowed, so primes attain the
global pointwise upper bound and give the claimed limsup.

## Small independently checkable contrast

At n=6 in the shared index and with outer dimensions 2 and 2, the
six-cycle requires 24 products. The regular nonabelian group of the same
degree, AGL(1,3)=S3, admits a **22-product** algorithm for the same
2×6 by 6×2 product: two scalar sectors use 8 products, the two copies
of the 2-dimensional sector use Strassen's 7 twice. The file
`affine6_test.py` constructs the factors in the original group-element
basis over Q[ζ_3], verifies every tensor coefficient exactly, and
checks that the *weighted* term tensors are literally permuted by all
six regular permutations. Its success is not a rank record for this
format. It demonstrates that a transitive nonabelian action and a
transitive cyclic one can have rigorously different exact costs.

Only classical facts about representations over C, finite groups, and
bilinear rank are used. The lower bound (1) also holds for limits of
termwise G-stable families at fixed G with ordinary ranks in (2) replaced
by border ranks, via the finite-union argument for the fixed sector tests.
The limit theorem above is stated for **exact rank** and does not rely
on any conversion from border rank.
