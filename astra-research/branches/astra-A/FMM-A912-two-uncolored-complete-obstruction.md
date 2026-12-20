# A912: complete two-uncolored obstruction for the tied quartet

Every exact rank-59-or-less formula for the A891 quartet requires
at least three atoms whose V factors are outside the four original
spaces. The two exceptional V factors need not be generic and may
synchronize across any colors. The proof uses the A903 slice
lower bounds, A905/A907 setup, and two independent finite enumerators.

## Deficiency graph for arbitrary parameter pairs

As in A907, the four color corrections satisfy
G_i=G_*+Σ_(a=1,2) x_a ⊗ z_ia ⊗ y_a, with z_4a=0. Let U^+,W^+
be the collective support spaces of all corrections. We may
project the exceptional factors onto these spaces: the physical
sum of the two exceptional atoms has exactly the canonical
coefficients G_i−G_4 (up to signs) in the three independent colors,
so it is already supported inside U^+,W^+. Projecting the two
atoms does not change this sum. If a term disappears we apply
A903 or A905. This also handles dependent x_a or y_a.

Annihilators of the U, W support of G_i inside the collective
spaces are identified injectively by evaluation on (x_1,x_2) or
(y_1,y_2). Indeed the quotient of the support by the exceptional
factor span is common, so a functional vanishing on both
has to vanish on the whole collective space. The five possible
evaluation types are: zero; first axis; second axis; a line
with both evaluations nonzero (oblique); full plane.
Let d_Ui,d_Wi denote their dimensions. For any i,j and any two
annihilators f of U(G_i), g of W(G_j), double contraction gives

  Σ_a f(x_a)g(y_a)(z_ia−z_ja)=0.

If both differences vanish, the corrections are equal and types
agree. If exactly one difference is nonzero, its coordinate must
not have both evaluations active. If both are nonzero, a nonzero
pair of types must either be opposite axis lines or both oblique
lines: a full plane paired with a nonzero subspace violates one
of the singleton tests, and an isolated shared coordinate also
violates it. This is necessary even when the two differences
are dependent; treating oblique–oblique as freely possible is
an intentional overcount.

For each exceptional atom no three z-values agree, as in A905.
Hence each equality partition is the all-singleton partition
or a matching of one or two doubletons (ten choices). A909
enumerates the 100 ordered pairs of partitions and the five
types on all eight sides using exactly the above constraints.
Among profiles with total D=Σ(d_Ui+d_Wi)≥6 it counts 36,200 of
D=6; 8,808 of D=7; 1,130 of D=8; none higher.

## Exact elimination to seven dimension profiles

Colored cost ≤57 and A903 imply D≥6; since D≤8 the intersection
spaces span the collective spaces (a missing dimension would
cost four) and total Δ≤2. Thus l_i,m_i∈{0,1,2}, with at most
one 2, and u=Σl_i,w=Σm_i. Use both A903 slice bounds and A899's
projected-correction bounds with each G_i's actual dimensions.
Additionally, if any coordinate annihilator exists on U (or W),
contracting every other correction with it gives rank≤1 because
the difference contains only one surviving exceptional dyad.
The intersection spaces span U^+ (resp. W^+), so it must hit
one intersection. If it hits a U intersection of dim l_i>0,
there is a projection preserving U_i and having correction
rank≤1+(l_i−1)·dim W(G_i); similarly on W. This follows by
completing that one nonzero functional to a basis of the
intersection dual and extending linearly. Such a prospective
price must fit the color's cap implied by the other colors.

A910 applies these tests. The fully separate bitset-CSP verifier
A911 independently obtains the same raw counts and precisely
the same seven shapes. The possible shapes (up to U/W swap) are:

* 4×4 collective dimensions, all intersections one-dimensional:
  three colors doubly deficient (1,1), and the fourth either
  (0,0), (0,1), or (1,1). All nonzero evaluation lines are oblique.
  Every colored cost is at most 15.
* 4×5 collective dimensions, U intersections all one-dimensional,
  W intersections (1,1,1,2) in one of four assignments.
  Defects are (0,1),(0,1),(1,2),(1,2). The U-deficient lines
  are oblique. Every colored cost is at most 15; when the W
  defect and W intersection are both 2, its cap is 13.

## Finish 4×4

Take a W-annihilator g of a doubly deficient color j; it is
oblique. For every color i with U-deficiency, there is an oblique
U-annihilator f. Their double contraction as above forces the
two differences for (i,j) to be collinear or both zero. Therefore
G_i g has rank ≤1. When i has no U deficiency, G_i g may have
rank two but not higher (G_j g=0). Some W intersection line
must be hit by g because they span W^+. Project to that W_i
using the contraction; its correction rank is at most 1 if
d_Ui=1, and at most 2 if d_Ui=0. There are respectively 2 and
3 U quotient pivots to eliminate. Either case proves cost ≥16,
contradicting the cap 15.

## Finish 4×5

Take an oblique U-annihilator f in one of the U-deficient
colors j. Every other color i has a nonzero W-annihilator g_i.
Its evaluation vector is nonzero, so because f is oblique the
double contraction is a nontrivial relation on the two
differences. Thus f G_i has rank at most 1 for every i. Some
U intersection line must be hit. Project to that U_i, with
remaining correction rank at most 1, and eliminate its
d=5−d_Wi−m_i W quotient pivots. If d≥2, this proves cost≥16.
If d=1, d_Wi=m_i=2, so the cost is ≥15 versus cap 13.

This closes all cases with two exceptions, as well as the earlier
one-exception and colored cases. It does not settle the quartic
59 problem, any exterior helper, or the global rank-312 target.

Reproduction: fmm_a909_two_uncolored_support_types.cpp;
fmm_a910_two_uncolored_support_prices.py;
fmm_a911_independent_two_uncolored_certificate.py.
