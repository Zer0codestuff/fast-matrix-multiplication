# At every fixed-prime-power size: a field-dependent sharp transitive exponent

Fix a prime p. Write e_K(n) for the least rank of an n×n multiplication
scheme invariant under some transitive permutation group on its n inner
coordinates, as in [transitive.md](transitive.md). Then, at **the very same
sequence of sizes** n=p^a:

* In characteristic p, e_K(n)=n³ exactly ([proof](modular-transitivity.md)).
* In characteristic zero,
  lim_{a→∞} log_{p^a} e_K(p^a) = 1/2 + ω(1,1/2,1) < 3.

Thus the optimal characteristic-zero transitive exponent obtained earlier
only along affine-group sizes q(q−1) is also attained **along all powers
of each fixed prime**, with polylogarithmic overhead. It is not necessary
to claim that ordinary tensor rank differs between these fields. The
limit over characteristic-zero fields and the meaning of the rectangular
exponent are specified in [rational.md](rational.md).

## Small orbit-growth group with power-of-p order

For k≥1 take the additive group of A=F_p[t]/(t^k), the multiplicative
group H=1+tA, and their semidirect product G=A⋊H acting by left translation
on itself. Its order n=p^{2k−1}; H is abelian of order p^{k−1}. The group
labels live in characteristic p, but for the upper bound we work with
representations and matrix-multiplication coefficients in characteristic zero.

Pair x,b∈A by the coefficient of t^{k−1} in xb, and use
χ_x(b)=ζ_p^{[t^{k−1}]xb}. The pairing is nondegenerate: if x has first
nonzero coefficient in degree j, test against t^{k−1−j}. It identifies
all additive characters with x∈A. Multiplication by H acts on x up to
inverting the group element, which does not change the orbit calculation.
For each nonzero x of valuation j (0≤j<k), the stabilizer in H consists of
1+y with yx=0, i.e. y∈t^{k−j}A. It has order p^j; every orbit there has
size d_j=p^{k−1−j}. In each valuation there are (p−1)p^{k−1−j} such x,
giving exactly p−1 orbits. The zero character has stabilizer all of H.

For completeness, for each orbit choose representative x and each
one-dimensional complex character θ of H_x. The character (b,h)↦χ_x(b)θ(h)
of A⋊H_x is multiplicative by invariance of χ_x. Induce it to G, using the
cosets of H_x in H as basis. This representation has dimension
d=|H:H_x| and is monomial. Restricting to A gives the d distinct
characters in the orbit, each once; H permutes their lines transitively,
so the representation is irreducible. Different orbits give disjoint A
weights, and for fixed x distinct θ are distinguished by their H_x action
on the χ_x weight line. The sum of squares is |A||H|: an orbit of size d
contributes |H_x|d²=|H|d, and all orbits partition A. Thus the list is
complete without assuming a classification of representations of p-groups.

The sum of dimensions of all inequivalent irreducibles is exactly

    D = p^{k−1} + Σ_{j=0}^{k−1} (p−1)p^j·p^{k−1−j}
      = [1+k(p−1)]p^{k−1} = O_p(log n · sqrt(n)).

Every irreducible dimension d is ≤sqrt(n). In the regular module the
multiplicity of each d-dimensional representation is d. By the monomial
construction of [transitive.md](transitive.md), run d identical copies of
an MM(n,d,n) scheme, allowing the group to permute the copies projectively.
The cost over C is at most D R(n,ceil(sqrt(n)),n). If the desired exponent
a is even, take the direct product with one extra cyclic group of order p;
the order multiplies by p, each old irreducible has p character twists,
and D multiplies by the fixed constant p. This covers all positive a.

## Exact descent preserving transitivity over Q

It is important that merely simulating arbitrary complex arithmetic need
not preserve *projective term symmetry*. The descent here does. The
induced monomial matrices have nonzero entries in the Mth roots of unity
where M=max(p,p^{ceil(log_p k)}): every 1+y∈H obeys (1+y)^{p^s}=1 for
p^s≥k, and A has exponent p. Thus M=O_p(k). The additional cyclic factor
for even exponents stays in the same roots. Write E=Q(ζ_M).

A regular-representation change of basis to copies of these induced
representations can be made over E. For instance, take as columns all
matrix coefficient functions g↦ρ(g)_{i,t}. Orthogonality gives a basis,
the entries lie in E, and the change-of-basis inverse also lies in E.
Left translation on their i index is monomial with entries in μ_M,
and t is fixed. Apply the *same rational* MM(n,d,n) algorithm at every
i for a given ρ. Its output directions are rational and invariant,
whereas its two scalar inputs x and y, E-valued linear forms on the
original rational entries, transform into forms from another i multiplied
by mutually inverse Mth roots. The overall sum xy times output directions
is exactly the rational target. Take the normalized rational trace of the
sum. For each scalar product use the identity

    Tr_E(xy) = (1/M) Σ_{j=0}^{M−1} Tr_E(ζ_M^j x) Tr_E(ζ_M^{−j} y).

Indeed, opening both traces over automorphisms σ_a,σ_b gives the inner
geometric sum M if a=b mod M, zero otherwise. Divide also by [E:Q] to
normalize the trace of the rational output. This expresses each product
using M rational products, and replacing (x,y) by (ζ_M^h x,ζ_M^{−h} y)
just permutes j. This last fact is what ensures actual projective term
symmetry survives descent. Zero summands may be discarded, since nonzero
maps permute among themselves. The rational algorithm therefore costs

    e_Q(n) ≤ O_p((log n)² sqrt(n)) R_Q(n,ceil(sqrt(n)),n)

on all powers of p. It transfers directly to any characteristic-zero
field. Combine with the universal transitive lower bound and equality of
ordinary rectangular exponents in [rational.md](rational.md) to prove
the asserted limit. The earlier order-eight example remains a smaller
explicit coefficient-level witness for a strictly positive separation
at sizes 8^k.

## Arithmetic replay

`truncated_test.py` constructs the truncated ring and directly enumerates
all H-orbits of additive characters for small p,k. It checks stabilizer
profiles, sum of squared degrees, and the closed formula for D without
assuming the representation count in the computation. It additionally
tests the root-trace descent identity exactly on every pair of power-basis
coordinates for small prime-power M, via integer Ramanujan sums. These
are finite checks of the combinatorics and descent; the proof covers all k.
