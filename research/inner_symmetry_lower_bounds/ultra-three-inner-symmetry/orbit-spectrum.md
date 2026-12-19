# How many symmetry orbits can a fast algorithm afford?

Fix β in (0,1]. At square size n allow a group acting by permutations
on the shared n coordinates with **at most floor(n^β) orbits**; it need
not be transitive. Let e_K(n,β) be the least rank in this class. Require
the group to permute the projective term support over characteristic zero;
over arbitrary fields the theorem below is for literal weighted terms.
Write ω_K(1,α,1) for the ordinary rectangular rank exponent at width n^α.
Then the full limit, over **all integer dimensions** n, is

    lim log_n e_K(n,β) = (1−β)/2 + ω_K(1,(1+β)/2,1).                   (1)

At β=1 this is the unrestricted square exponent. At β=0 (exact
transitivity) a uniform all-size claim would be false: every prime size
forces n³. However, allowing just O(log n) orbits already restores the
full all-size exponent 1/2+ω_K(1,1/2,1). In particular there are subcubic
algorithms with only O(log n) shared-index orbits **at all sizes in every
field**, even on defining-characteristic prime powers. The lower bound
for arbitrary positive characteristic here uses literal term invariance;
the positive constructions have literal invariance over every field.

## Lower bound without assuming equal orbit sizes

If a permutation group has c coordinate orbits, its module V is generated
by c vectors: one coordinate vector per orbit. Write the module as
Σ L_i^{u_i} over the algebraic closure, with d_i=dim L_i. In characteristic
zero use the semisimple output-bundle bound of [transitive.md](transitive.md).
In arbitrary characteristic with literal weighted symmetry use the
indecomposable-module bound in [literal.md](literal.md). Both give
r≥Σ d_i R(n,u_i,n). The projections of c generating vectors into u_i
copies each have d_i coordinates per copy. If u_i>c d_i there is a
common nontrivial linear relation across copies for every generator,
hence for everything they generate. Thus u_i≤c d_i. Since
n=Σ d_i u_i, we have u_i≤sqrt(nc).

Suppose c≤T, where T may be a larger real upper bound. With
L=ceil(sqrt(nT)), width splitting gives R(n,L,n)≤(2L/u_i)R(n,u_i,n),
so

    r ≥ [n/(2L)] R_overline-K(n,L,n).                                  (2)

Use T=n^β. The exact rectangular exponent is unchanged on scalar
extension (finite coefficient fields and tensor powers), and the rounded
width has the asserted exponent by the same tensor-power argument as
in [transitive.md](transitive.md). For T=C log n the prefactor loses
only a subpolynomial amount relative to √n, and L≥ceil√n; this gives
the stated logarithmic-case lower bound as well.

## Upper bound at every integer, including primes

Fix an auxiliary prime ℓ different from char(K); ℓ=2 or 3 suffices.
At each inner block size s=ℓ^a there is a regular transitive group with
monomial irreducibles of dimensions d≤sqrt(s) whose dimension sum is
O_ℓ(log(2s) sqrt(s)). Over an arbitrary K use the trace-descent proof
of [field-dichotomy.md](field-dichotomy.md), with extra O_ℓ(log(2s))
products. If the **same action** is repeated in parallel on t equal
blocks, the multiplicity axis per irreducible is t d, the irrep axis
itself remains d. Use an ordinary K-formula for MM(n,t d,n), repeated
on each irrep axis, then descend the roots as before. Thus this algorithm
for MM(n,t s,n) has t orbits and costs at most

    O_ℓ(log²(2s) sqrt(s)) R_K(n,t ceil(sqrt(s)),n).                     (3)

For s=1 use the trivial action and one ordinary formula.
For 0<β<1 choose an ℓ-power s between 2n^{1−β} and 2ℓ n^{1−β}
(round up). For all sufficiently large n, write n=t s+h with 0≤h<s
and t≥1. The bulk action in (3) uses t≤n^β/2 orbits. Express h in base ℓ:
each nonzero digit gives at most ℓ−1 independent extra blocks of its
place-value size, all ℓ-powers ≤s. Use an independent regular action for
each such block, and add its product to the bulk. The direct product of
these groups on the disjoint coordinate blocks preserves the combined
terms. The remainder uses O_ℓ(log n) orbits, so the total is ≤floor(n^β)
for sufficiently large n. Each remainder cost is no larger than (3) up
to constants, since t≥1. The polylogarithmic number of blocks is harmless.
Here sqrt(s)=O(n^{(1−β)/2}) and t ceil(sqrt(s))=O(n^{(1+β)/2});
constant factors in the inner width change rank by at most a constant
factor via splitting. This proves the matching upper exponent. For
β=1 simply take the trivial group acting on all n coordinates.

For the O(log n)-orbit conclusion dispense with the bulk and expand all
of n directly in base ℓ. It takes at most (ℓ−1)(1+floor(log_ℓ n))
blocks. Sum (3) with t=1 at the respective block sizes. The total is
at most a polylogarithmic factor times sqrt(n)R_K(n,ceil(sqrt(n)),n),
which matches (2) in exponent. Any constant C large enough to contain
this displayed number of blocks in C log n suffices; no assertion here
claims every fixed constant number of orbits works at every size.

On the exact prime-power sequence s=p^a in nondefining characteristic
the construction can use t=p^{floor(βa)} identical blocks directly.
In defining characteristic the logarithmic construction deliberately
does **not** insist the orbit sizes are powers of the field characteristic.
No assertion here imputes this orbit-count exponent to unrestricted tensor
rank beyond the endpoint β=1.
