# Exact binary rank of the 14-product packet with up to three native helpers

In the exact A675 rank-313 scheme modulo 2, put
`I=[30,39,128,140,142,161,167,169,182,186,235,239,250,252]`.
Its intrinsic (U,V,W) dimensions are (11,9,8). Its exact rank 14,
with no pairing restrictions, is proved in A787 and A789.

**Result:** for every subset H of the 299 complementary native slots
with |H| <= 3, rank(T_I+T_H)=14+|H| over F2. Original products outside
I+H are frozen for any claimed full-scheme implication. Nothing
here proves an absolute lower bound for <7,7,9>.

## Simple and batch substitution

If k native helpers have independent projected factors on one axis
modulo the packet, then the tensor projected to that outside modal
space has flattening rank k: the paired factors of the helpers are
independent, as confirmed by full paired rank 313 on every axis of
A675. In an arbitrary decomposition choose k terms whose projections
are independent there and quotient by their full factors. This
eliminates k terms and preserves the old local modal space
injectively. If each helper can then be killed by a retraction on one
of the other axes while preserving T_I (the chosen-kill factors span
a space disjoint from the corresponding old factor space), then rank
is at least rank(T_I)+k. One term can be peeled in the same manner
relative to the combined packet and remaining helpers whenever its
factor lies outside their modal span in at least two axes.

A788 certifies all 299 single helpers and all 44,551 pairs by batch
substitution. A790 identifies the unpeelable triples from modal
circuits; independent brute force A800 directly tests each of the
4,410,549 triples on all three quotient spaces, obtaining precisely:
`[113,172,180], [113,178,187], [170,181,188], [172,178,188]`.
A791 certifies the middle second and fourth tuples by batch
substitution. The remaining two rank-17 certificates are below.

## Constant contact after sacrificing two terms

For the first hard triple use modes (A,B,C)=(U,V,W); for the second
use (V,W,U). In the compact calibrated modal bases, respectively
the helpers `[113,172,180]` and `[170,181,188]` add the three terms
```
a (Y+b) T  +  (X+a) Y S  +  X Z (T+c)
```
where a,b,c are old vectors; X is outside A, Y,Z outside B, and S,T
outside C. The equality of the two appearances of a follows from
the exact helper vectors (see A793 and the compact inputs). These
are GF(2) tensor products, not commutative polynomial shorthand that
identifies distinct slots.

The B outside flattening has rank two because its supported A-C
dyads are independent. If the combined rank were <=16, a quotient
on B eliminating two paid terms gives rank <=14. Relative to the
old B-space its effect is Y -> p, Z -> q, for arbitrary p and q.
The result is
```
T_I + a(p+b)T + (X+a)pS + Xq(T+c).
```
Projection X,S,T -> 0 gives T_I, so exactly fourteen terms survive
and produce a *minimal* decomposition of T_I. After projecting on
A0, the C outside slices indexed by S,T are a p, a(p+b).
Their sum a b is a fixed mandatory dyad in the A-B paired span
of this minimal decomposition. Thus it suffices to exclude a b
from every length-fourteen paired span of T_I on this axis.

For [170,181,188], analyze the augmented target L+<ab> in A-B
(9 by 8) and free C dimension 11. The augmented target has dim 12,
so a rank-14 cover has grade dimension <=2. The full rank-one atlas
is 130,305. Atlas A794 at p=0 and independent direct-span A796:
grade-zero span rank 8, 37 productive classes with single gain <=2,
655 flags with greatest inner dimension 11 < 12. The exhaustive
256-contact calculation A794 agrees, but p=0 is already logically
sufficient because it is the constant dyad alone, not because p
is assumed to equal zero physically.

For [113,172,180], use the contact-extension equality:
```
rank(T_I + ab ⊗ new_C) <= 14 iff
some shift z in C0 satisfies rank(T_I + ab ⊗ z) <= 13.
```
Necessity eliminates a paid term by quotient on the extra C line;
sufficiency adds the one term ab⊗(new_C+z). Extension rank <=14 is
also exactly the desired paired-span condition (free coefficients
on C). A795 checks all 256 z, using the common rank-10 hyperplane
of U contractions annihilating a. All 255 shifts with target
dimension 11 are excluded by quotient flags of dimension <=2.
The remaining shift z=32 (basis coordinates in the compact input)
has target dimension 10, and is treated with grade dimension <=3.

At z=32 the unrestricted V-W atlas has 128,355 nonzero grades,
grade-zero rank 5, and 35 productive grades, each of internal rank
one modulo grade zero. A 3-dimensional grade space has at most
seven nonzero grades. Given n occupied grades and s productive
grades, its inside gain is at most n-r+s, where r is the rank of the
occupied grade labels; this is rank-nullity on one representative
per occupied grade plus the productive fibres. To gain five with
r=3 requires n+s>=8. No productive grade cannot work. Exactly one
productive grade requires *all seven* members of the 3-space;
its six other points form three saturated pairs modulo that grade.
At least two productive grades specify an already determined plane;
include every possible extension coset of that plane with enough
occupied positions. A798 prunes cosets by existing occupied edges.
A801 independently enumerates every coset from the full transposed
rank-one atlas, without that edge pruning, and uses a separate
all-seven enumeration for one productive grade. Both compute the
same 843,751 final flag spans and max gain 4 < 5. All 256 shifts
are excluded; both hard triples have exact rank 17.

## A zero-sector condition for larger helper packets

Suppose h native helpers have B projected rank h-1 and their full C
factors span a space disjoint from C0. In rank <=14+h-1, eliminate
h-1 paid terms by quotient on B to obtain at most 14 terms. A
projection on C killing all helpers now gives exactly T_I. Hence
all fourteen projected terms are nonzero and the projected paired
B-C dyads are independent: a dependence would let us eliminate a
term by reallocating the free A coordinates, impossible for rank 14.
Every one of their A factors therefore lies in A0. Otherwise
projecting the sum to A/A0 would be a nontrivial relation among
independent B-C dyads. Projection on C didn't affect the A factors;
they are still in A0 before killing helpers. Thus the original tensor
after B quotient must have zero contribution in A/A0.

With full C factors, the resulting condition is
```
sum_i [A_i] ⊗ (b_i + beta_i · p) ⊗ C_i = 0.
```
Here beta_i denotes the B outside coordinates, b_i is the B0
component in a fixed section, and p are all possible B shifts.
This is a linear span membership on each B0 output coordinate.
A805 and independently A807 verify its failure in 15 four-helper
and 36 five-helper sets, with explicit certificates. During this
work A804 constructed a genuine different rank-313 binary scheme
by a 13-term *perturbation of the core* plus one correction term.
Its associated contact alone was feasible, but a separate
zero-sector proof rules out the tested 18-to-17 helper packet;
the new 313 scheme remains useful without implying a 312 scheme.

For size 4, A799 identifies 80 unpeelable sets, 56 closed by batch
substitution, and A802 and A805 close 17 of the remaining 24 in
their union. Seven are left by these certificates. For width 5
A790 enumerated *minimal circuit closures*, not all five-helper
sets; counts on those cannot be extended to all width-five scopes.
