# Sharp star trade at the exact zero-core stability boundary

The local colour theorem proves the uniform opposite-half
axis layout is unique up to independent restrictions of the
free leg through excess m−2 (m≥10), and gives a new layout
at exactly m−1. This note realizes that next layout physically
on the odd one-defect chart, not merely abstractly.

Let A image and C kernel use u=(1,1) at their common short
axis. Pick a set S of s middle-axis marked vertices. For
all j in S, A(i,j) only needs to map the chosen line L at
j into the correct image line at i; for j not in S, it
still needs its whole image in that line. Require B(j,k)
to have image in L for j in S, with other B arcs unrestricted.
Then C(k,i)A(i,j)B(j,k)=0 on every ordered marked triple.
For one star (s=1), this reaches excess exactly m−1, proving
sharpness of the preceding abstract stability result.

## Two physical choices for one star

1. L is the first coordinate line. Retain the A vertical
   P constraint on the star column and release Q. Replace
   the B anchor by Gamma_B=0 using the exact formal gamma
   theorem. On each targeted outgoing arc j0→k the two
   necessary B row tests are (q_j0+p_k) alpha_k and
   (q_k−q_j0) beta_k after raw signs. Those 2(m−1) rank-one
   linear tests can each use a single physical coordinate:
   pick the J basis dual to those B rows within the allowed
   A paired column flag, and pick the K basis dual to the
   corresponding C degree of freedom. B holes are diagonal
   across these chosen literal coordinates. This has a
   small exact repeat ledger with new products 3,1,5 for
   ordinary, outgoing-star and incoming-star arcs.
2. L=u. Keep A thin on star columns and half elsewhere.
   B needs its ordinary P/Q half condition only on star
   rows. No gamma change is needed. The J spans are
   orthogonal: B uses row sums on stars, A uses their
   column differences, plus ordinary paired columns on
   non-stars. B's holes are a single literal strip of
   length 2(m−1). The three repeat prices are 2,1,3,
   resulting in the same 2m(m−1) total repeat price as
   the wide opposite-half chart but different masks.

At d8,m5,j0=2, both have exactly 45/8/50 holes (but not
the same physical masks). The two independent comparisons
are 2234 vs 2338 (coordinate line), and 2225 vs 2325 (u).
All four verify 21,381,376 exact coefficients plus three
quadratic-block integration trials. Do not compare the
rank counts between these different masked tensors.

## Multi-star extension

For any selected star set S use the L=u implementation.
When |S|≥2, the masks have the exact physical sizes
A: m×(2m−s), B: s×2m, C: 2m×m. The two middle-axis
support groups are disjoint by orthogonality, and the C
high row span and B high column span pair fully. In
particular, the necessary middle-axis allocation is
only 2m rather than 2m+s. Angular repeat dyads are solved
over Q in four cases according to whether the arrow's
source and target are in S. New-product costs are 2,1,3,2
for (out,out), (in,out), (out,in), (in,in). The cross
classes have identical cardinality, so the complete
angular replacement still needs 2m(m−1) new products
before same-mask compression, with zero inner core.
Thirty independent dense rational replays at m=4…8
certify this against the unaggregated coefficient source.

The d8,m5,s3 witness is 2199 vs 2311 against local face
and identical common-leg compression; the independent
macro partition is analytically stronger (1906), so
this fixture is only a correctness control. Larger
star counts and compatible staggered block injections
are being checked separately. No full-matrix record is
claimed.

At d16,m8,s3 the physical upper bound is **13,977** with
104/48/128 holes. Matched local-face 14,670, and the stronger
completed same-mask macro control **14,635**, composed of
1,664+1,344+7,302+4,325. All complete 1,214,383,104 exact
Brent checks +3 on each. The 4,325 leaf is parsed exactly
from the Université de Lille public LRP (integers over a common 48
and exact verification), and the two small leaves use the
same DPS outer rank48 at different weighted role orders.
See 32x33x33_m14635_Q_B-E35-OPPOSITE-MULTISTAR-EXACT-MACRO-SPLIT-certificate.json.
