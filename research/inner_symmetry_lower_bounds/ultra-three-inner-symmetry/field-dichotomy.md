# Complete field-by-field dichotomy at all prime-power sizes

Fix any base field K and prime p. Write e_K(n) for the least exact bilinear
rank of n×n multiplication compatible with *some* transitive permutation
group on the shared index. Let w_K=ω_K(1,1/2,1) denote the exponent of
ordinary rectangular matrix-multiplication rank over K. Then

    lim_{a→∞} log_{p^a} e_K(p^a)
       = 3                  if char(K)=p,
       = 1/2 + w_K          if char(K)≠p.

In the first case e_K(p^a)=(p^a)^3 exactly at every size. In the second
case the exponent is strictly below 3 even by Strassen tiling. This is
a classification of **transitive-equivariant complexity**, not a change
to unrestricted exponents. The unrestricted rectangular exponent itself
is not evaluated. No literature-priority conclusion has been established.

### Lower bound in nondefining characteristic

Every transitive permutation group of degree p^a contains a **transitive
p-subgroup** (Sylow point-stabilizer argument in [modular-transitivity.md](modular-transitivity.md)).
If the field has characteristic different from p, this subgroup has
invertible order. After extending to an algebraic closure, its permutation
representation is completely reducible, regardless of whether the order
of the original larger group is invertible. Apply the proof of (1) in
[transitive.md](transitive.md) to this transitive subgroup: for L=ceil√n,
r≥[n/(2L)] R_overline-K(n,L,n). Its split regular module contains each
irreducible with multiplicity equal to its dimension, by the decomposition
of a split semisimple group algebra into ordinary matrix algebras.

The usual exact rectangular exponent is unchanged on passing to the
algebraic closure: one fixed finite algorithm there uses coefficients in
a finite extension E of degree d. Power that algorithm there; simulate
each product in the powered algorithm with at most d² base-field products
in a fixed basis. A K-linear functional taking 1 to 1 recovers the answer.
Thus the overhead is d², independent of the number of powers. This gives
the stated lower exponent over K itself. For defining characteristic the
separate nilpotent-augmentation argument proves exact naive cost.

### Upper bound with field descent that keeps the permutations

Take the truncated-ring group of [prime-powers.md](prime-powers.md), and
if necessary its product with one extra C_p. When char(K)≠p its induced
representations are still split and monomial after adjoining a primitive
Mth root of unity ζ, for a p-power M=O_p(log n). The same explicit little
group proof applies: the additive characters are distinct over a splitting
field, their projection idempotents average over p-groups of invertible
order, and the sum of squares is n. Their regular coefficient functions
supply an invertible group basis over E=K(ζ); one may equally use the
finite-group dual-representation matrix coefficient orthogonality instead
of complex Hermitian conjugation. Run **ordinary K-valued** algorithms
on the inner multiplicities in this basis. The factors x and y become
E-valued linear forms with reciprocal μ_M scalar changes on translation,
and all output vectors remain K-valued.

The field extension E/K is finite Galois (it is the splitting field of
the separable polynomial X^M−1), and its distinct automorphisms are
distinct exponents on ζ. Since E/K is separable its trace pairing is
nondegenerate; pick θ with Tr(θ)=1. This works even when char(K) divides
[E:K] and Tr(1) vanishes. For every x,y∈E the exact identity

    Tr(θxy) = (1/M) Σ_{j=0}^{M−1} Tr(θ ζ^j x) Tr(ζ^{−j} y)

follows on expanding traces and summing the Mth roots. Distinct
automorphisms pair to zero, identical ones contribute M. M is invertible
in K. The extraction Tr(θ·) returns a base-field target unchanged;
the reciprocal-root action on x,y only permutes the j summands. This
delivers a K-scheme with actual projective term symmetry, using at most
M base-field products per splitting-field product. If a form is
zero it is deleted with all its translates. The resulting bound is

    e_K(n) ≤ O_p((log n)^2 sqrt(n)) R_K(n,ceil(sqrt(n)),n)

for every n=p^a. Combine with the lower bound and the tensor-power
characterization of w_K to prove the limit. The bounded-size cases
also satisfy the asymptotic bound after increasing the p-dependent
constant.

### Exact descent replay when Tr(1)=0

`descent_test.py` tests base fields F2 and F3, including ζ of orders 3,
9 and 7 in extensions of degree divisible by the base characteristic.
It constructs the quotient fields, verifies the roots' orders and the
nontrivial trace-one multiplier, and checks both the bilinear trace
identity on a basis and exact cyclic relabeling of its terms. This
specifically exercises the case in which taking a normalized field
trace divided by the degree would be mathematically invalid. The
group/classification proof is not inferred from these finite examples.
