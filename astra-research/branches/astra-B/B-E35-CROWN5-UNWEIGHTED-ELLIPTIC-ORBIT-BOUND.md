# Unweighted five-name crown: exact S5-equivariant rank 16

The unrestricted tensor rank remains between 15 and 16,
from the existing Koszul minor and shifted upper.
This result proves the stronger lower only for rational
decompositions permuted by relabelling the five names.

## Orbit reduction

Attach to every name its six signed row coefficients, two
colors per factor. A stabilizer can only permute equal rows
or act by rational factor signs of product +1. One row type
gives a mean-only fixed term. Two row types give orbit lengths
5 or 10, with one common centered profile per phase. Three
types have exact multinomial size at least 20 and a faithful
sign action of order at most two. The orbit-10 possibility
requires multiplicities (3,1,1) and exchange of singleton
types. For a + sign phase they are equal in that phase; for
a − sign phase the majority type vanishes and the singleton
rows are opposites. In either case each phase has one
centered profile and so only one binary centered contribution.
The size-15 possibility with multiplicities (2,2,1)
and double-type swap again has one centered profile per phase:
positive sign identifies the two double types, negative sign
forces the singleton color pair to zero. Four types have multinomial size at least
60 and in the extremal (2,1,1,1) no faithful sign action of
order four; five types have at least 30 even after dividing
the full multinomial by four.

The fully centered binary cubic needs three rational
rank-one terms (discriminant 5), so a length-ten plus
length-five version with only two centered contributions
is impossible. Consequently ≤15 requires exactly three
length-five orbits. Their pair dyads are forced symmetric
by the centered and mean quadratic spans as in the
weighted argument, hence the finite three-slope chart
applies with no leftover cubic at all.

## Elliptic obstruction

Put l=5, u=s_1+l−1, where s_1 is the sum of the three
finite slopes. The condition that the pure mean cubic be
zero fixes s_2=u+(l−1)u²/(l−4) and s_3=−u²/(l−4).
The slope polynomial is

    t³−(u−l+1)t² + [u+(l−1)u²/(l−4)]t + u²/(l−4).

For a rational slope t the conjugate branch parameter
passes through (t,y)=(-l+1,l) on the conic
y²=(1−t)²−4((l−1)t+1)(t+l−1)/(l−4).
Set j=(y−l)/(t+l−1) when t≠−l+1. The discriminant of the
other two slopes, on the + solution for u (change y's
sign if needed), is

    −200 (j−5)² (j+1)(j²−5) / [(3j+5)²(j²+15)²].

Thus distinct rational slopes require a rational point on
z²=−2(j+1)(j²−5); using X=−2(j+1), Y=2z this is
E: Y²=X³+4X²−16X.

For completeness the standard 2-isogeny descent can be
checked with elementary congruences. The dual partner is
E': Y²=X³−8X²+80X. Square classes of nonzero X for a
rational point on Y²=X³+aX²+bX are squarefree divisors d
of b, with primitive quartic
N²=dM⁴+aM²R²+(b/d)R⁴. E admits ±1 (X=−4 and O),
but d=±2 is impossible: M odd gives a nonsquare mod8;
M even gives R odd and residue 8 mod16. E' has X≥0,
so d∈{1,2,5,10}; 2 and 10 likewise give nonsquares
mod8 or 16. The two descent images therefore have size
two. The isogeny kernel contributes one nontrivial
square class 80→5 on E', so the composition [2] has
index 2 in E(Q); with one rational two-torsion point,
the free rank is zero. Good reductions at both 3 and 7
have six points; prime-to-characteristic torsion bounds
combine to total order at most six. E(Q) is exactly
O,(0,0),(-4,±8),(4,±8).

These give j=∞,−1,1,−3. The last three either have zero
discriminant or repeat the initially chosen slope;
the infinite case t=−4 is checked directly in the
cubic. The other excluded slope t=−1/4 (where the
quadratic in u turns linear) also repeats. A root t=0
forces u=0 (non-distinct). If just one slope is infinite,
swap colors to make all finite; if both zero and infinity
are present, the third ray is u+v and the symmetric triple
has a nonzero pure mean residue.

Thus no rational 15-product S5-equivariant decomposition
exists, whereas the known shifted fold consists of three
5-orbits plus one fixed ray and gives 16. This is not a
proof excluding a non-equivariant 15-product decomposition.
