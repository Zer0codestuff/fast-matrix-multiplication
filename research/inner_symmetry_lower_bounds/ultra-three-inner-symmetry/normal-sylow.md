# Mixed sizes in defining characteristic: reduction through a normal Sylow subgroup

A formula in this note is an exact bilinear matrix multiplication
decomposition. Let K have characteristic p, and let G be a transitive
permutation group on the shared n coordinates. The two outside dimensions
are m and c. Suppose G has a **normal Sylow p-subgroup** P. Put
a=p^{v_p(n)} and q=n/a.

Even if G permutes only the projective term lines, not the weights,
a formula of length r satisfies

    r ≥ a Σ_λ d_λ R_overline-K(m,u_λ,c).                               (1)

Here the split permutation module of G/P on the q P-orbits has
irreducible dimensions d_λ and multiplicities u_λ. The notation
R_F denotes ordinary unrestricted tensor rank over a field F. In fact
(1) assumes only that the first-input span belonging to each fixed
projective output direction is G-invariant. No part of the proof
assumes a semisimple action of G itself.

For a **fixed regular** group G=P⋊H, with P a Sylow p-subgroup and with
a split monomial irreducible basis for the prime-to-p group H, (1) is
attained over an algebraically closed field; it is

    r = |P| Σ_λ d_λ R(m,d_λ,c).                                       (2)

Over a splitting base field the same upper formula uses R_K and (1)
remains a lower bound with R over its algebraic closure.

## Proof of (1)

Since P is normal, its orbits are permuted transitively by G. Every
P-orbit has size a: if G_x is a point stabilizer then the image of
G_x in G/P has prime-to-p order, so |P∩G_x|=|G_x|_p. Thus
|P:P∩G_x|=|G:G_x|_p=a. No relation among the isomorphism types of the
different P-orbit modules is assumed.

Write V=K^n, a direct sum of these q transitive P-orbit permutation
modules. Let I be the augmentation ideal of K[P]; it is nilpotent
as in [the prime-power proof](modular-transitivity.md). The quotient
V/IV is K^q, using the sum of coefficients in each orbit. G induces
on it the transitive G/P permutation action. For each output direction
w, let S_w⊆V^m be the G-stable span of its first-input forms, and let
T_w be its image in (V/IV)^m. If dim T_w=s, choose s row-and-orbit
coordinates on which the projection has full rank. The projection of
S_w onto those s P-modules is surjective modulo I, hence surjective
because I is nilpotent. Each selected module has dimension a. Thus

    dim S_w ≥ a dim T_w.

Specialize A to be constant along each P-orbit, and B to be supported
at a single representative of each orbit. This produces the ordinary
MM(m,q,c) tensor. The projected first-input span at w is T_w, with no
assumption on the transformations of the remaining second-input forms.
Now G/P has invertible order and is split after scalar extension. Its
semisimple decomposition gives Σ_w dim T_w≥Σ_λ d_λ R(m,u_λ,c) by
specializing in turn to one coordinate of each irreducible, with
matching dual B directions. Combine the two bounds.

The same lower proof works for border families under the given group,
replacing the ranks in (1) by border ranks. For each sector the
specialization is fixed and its border-rank sublevel is closed. Take
the finite union of the intersections of sector sublevels under the
budget in (1). The argument does not involve the limiting subspaces.

## Attainment for regular monomial quotients

On physical coordinates (x,y)∈P×H, left translation by (g,h) maps
(x,y) to (g h(x),hy). In the y dimension use a regular H-module basis
from all its matrix coefficient functions, with multiplicity d_λ for
each irreducible. Implement an optimal MM(m,d_λ,c) algorithm on that
multiplicity axis, copied on each of the d_λ representation positions.
Because H is monomial there, left translation sends any term to its
corresponding term in another position, with mutually inverse scalars
on the two forms and no change of output. Repeat the entire construction
for each x∈P. Translation permutes these copies as x→g h(x), independent
of y. Counting gives (2). The scalar weights are literally permuted.

## An optimal interpolation when two primes are prescribed

Fix two distinct primes p and ℓ. At sizes n=p^A ℓ^B consider square
multiplication over characteristic p, and minimize over all transitive
actions with **normal Sylow p-subgroup**. Let α=lim B log ℓ/log n along
a chosen sequence n→∞, with 0≤α≤1. Then its limiting exponent equals

    1 − α/2 + ω_K(1,α/2,1).                                         (3)

When α=0 this gives 3; when α=1 this is the nondefining-characteristic
transitive exponent. At positive intermediate α there is no reason to
expect that the endpoint formula, independent of prime factors, applies
to this class.

Indeed q=ℓ^B. By transitivity of G/P, u_λ≤d_λ and u_λ≤√q. Put
L=ceil√q and split an L-wide matrix product into width-u_λ chunks in
(1). Since Σ_λ d_λ u_λ=q, the lower bound is
n R_overline-K(n,L,n)/(2L). For the upper take a direct product of a
regular p-group of order p^A and the order-ℓ^B group from
[the truncated-ring construction](prime-powers.md), an admissible
transitive action with normal Sylow p-subgroup. Use the
[direct additive basis](semidirect.md) over K on the ℓ-power part
and independent copies on the p-power part. For B=0 use the naive
algorithm. For B>0 the upper bound is
O_ℓ(log(2q) n/√q) R_K(n,L,n).
For the exponent sandwich, the existence of the width exponent is the
usual square-padding and tensor-power argument. If α varies with n,
monotonicity and splitting show that changing the inner exponent by ε
changes rank by a factor at most 2n^ε in either direction. A finite
coefficient extension does not alter the unrestricted exponent (simulate
a fixed finite scheme after powering). This proves (3). The optimization
over transitive groups *without* a normal Sylow p-subgroup remains open
here.

## Same nonabelian group, different modular behavior

Take the regular action of S3 on the six shared coordinates. In
characteristic three there is a normal Sylow C3, and quotient C2
is multiplicity-free on two coordinates. Formula (1) forces **24**
products for 2×6 by 6×2, achieved naively. In the field F4 of
characteristic two, the same coordinate action admits **22** products.
Use its normal C3 as the *additive* group in the semidirect construction,
where division by three is available, and H=C2 permutes the two
nontrivial additive characters. Formula (1) of [semidirect.md](semidirect.md)
gives 2 R(2,1,2)+2 R(2,2,2)≤22, using Strassen on the width-two sector.
The orbit argument shows the count is exact over F4 using the ordinary
rank-7 lower bound for 2×2 multiplication. The code only needs the
explicit 22-product upper bound, plus the independently proved
characteristic-three lower bound.

For the regular action of S3^k on n=6^k shared coordinates, take
tensor powers of this 22-term example, then tile the outside indices
from 2^k to 6^k. In characteristic two over F4 this costs at most
198^k, whereas in characteristic three the same action forces exactly
216^k (normal C3^k, abelian quotient). This is a fixed-action
comparison, not a lower bound over *all* transitive symmetries
at mixed degree n=6^k, or a result about unrestricted rank.

Use `python3 -B modular6_test.py | cmp - modular6-audit.json`.
The factors check all 576 tensor coefficients and exact weighted
permutation under all six left translations in F4. The supplementary
F3 replay directly checks the augmentation-pivot rank inequality on
stable spaces in two C3 orbit modules, including growing paired supports.

## Recursive reduction through any normal p-core

The first half of the proof does not need P to be Sylow. Let N be an
arbitrary normal p-subgroup of a transitive G and let a be the common
size of its coordinate orbits. Define the *bundle cost* to be the minimum
sum of dimensions of specified G-stable first-input spaces S_w whose
bilinear contributions with fixed output w sum to the target. Then

    bundle_cost(G) ≥ a · bundle_cost(G/N on the orbit set).

The proof is precisely the per-orbit quotient V/IV and pivot-irrep-free
Nakayama step above. This applies even when the remaining quotient has
modular representation theory. For the regular action of a split group
G=N⋊H the inequality is equality in the bundle model: copy the quotient
formula on each N coordinate, with the direct sum of its specified
first-input spaces at every output. The larger group permutes those
copies and preserves or moves their spaces by the quotient action.
An actual weighted-term invariant H algorithm also copies literally.
Thus whenever a quotient formula attains its bundle lower bound, copying
it gives a minimum even in the stronger literal and projective models.

For example in F4 the regular group C2×S3 on twelve shared coordinates
has no normal Sylow 2-subgroup. Use its normal C2 factor instead and the
S3 modular 22-product optimum above on the quotient. The first six-point
bound also holds for bundle-stable spaces via the exactness in
[semidirect.md](semidirect.md), so 44 products are optimal for 2×12 by
12×2 under these fixed regular symmetries, below 48 naive. This example
is not an optimization over all possible twelve-point groups.
