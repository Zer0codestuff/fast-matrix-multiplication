# A1322 — exact all-fields rank 9 of the smallest open one-plus core

Core slots [30,31,32,39,40,41,126,127,150] of the 153-product stock. Its 7×6×6 projection has the exact slice matrix

    [x0  -x0-x1  x4       0   0    0 ]
    [x1   0      x2+x3    0   0    0 ]
    [0    0      x3       x2  x1  -x5]
    [0    0      0        x4  x0   x5]
    [0    0      0        x4  x4   x5]
    [-x6  x6     0        0   x6   0 ]

The seven slices are independent by a seven-coordinate determinant 1. Let S be this slice space, and N the four-dimensional coefficient subspace x0=x1=x4=0. All rank-one members of S lie in N. More importantly, the images in S/N of all rank-at-most-two members lie in only the four projective lines (x0,x1,x4) = (1,0,0), (1,−1,0), (1,0,1), (1,−1,1). Every triple of these directions has determinant ±1.

**Proof of the four-line condition.** The top two rows have zero right block. If independent, they span the whole rowspace at rank≤2, so the right block of rows 2–4 must vanish. This forces x0=x1=x2=x4=x5=0, contradicting independence. Thus the top rows are proportional, and the 0/1 minor gives x1(x0+x1)=0. If x0≠x4, the difference of rows 3 and 4 puts column direction e4 in the rowspace. Removing column 4 leaves rank≤1. Row 3 in that quotient has entries (x4,x5) only in cols 3,5; if nonzero, both top rows in the disjoint cols 0,1,2 vanish, forcing x0=x4=0, a contradiction. So x4=x5=0 and x0≠0, giving the first two lines. If x0=x4≠0 we get the last two lines directly; if x0=x4=0 proportionality forces x1=0 so there is no quotient image. Outside N the original matrix has rank≥2: in the first case row 0 and the e4 difference are independent; in the second case the rows (0,3), cols (0,3) minor is x0*x4≠0.

**Rank lower bound.** Suppose eight rank-one paired dyads span S. Their span is of dimension 7 or 8. Dimension 7 would use only native dyads and cannot get beyond N. In dimension 8 normalize every exterior dyad to the same image modulo S and choose one exterior dyad D0. The differences Di−D0 and the native dyads generate S. Their images in S/N are all zero or on the four lines. The difference of any two difference-images is also on one of the four lines, since Di−Dj has rank≤2. But two noncollinear nonzero points on different listed lines cannot have a difference on any of the four lines (all triples independent). Therefore the difference-images span at most one dimension, not the required three. So rank is at least nine. The nine original atoms give equality, over every field. This is stronger than the finite binary quotient-one test; no modular nonexistence extrapolation.

The explicit slice extraction, unit minors, and small finite controls are independently replayed by fmm_a1322_rank9_core_cap_certificate.py, artifact FMM-A1322-rank9-core-cap-certificate.json. This rules out the smallest one-plus core as a rank-152 source; five other compact cores remain to test, starting with the width-ten core.
