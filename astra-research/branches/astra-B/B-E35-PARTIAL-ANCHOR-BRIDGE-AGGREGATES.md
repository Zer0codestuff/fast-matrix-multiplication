# Partial C anchor, bridge deadlines, and exact common-B recentering

Native E35 (2d,2d+1,2d+1), d≥5. Take no A holes when proving
the local packet count (any further holes can be projected afterwards).
Put u≤d−2 distinct lower elementary directions in the short suffix
and their u paired upper directions in the wide C band, which has
width w≥2u. One lower direction is lambda0, assigned ordinal t; the
other u−1 use ordinary names besides 0,2,L=d−1. Use the existing
strong C row and B column width W. Ordinary lower C stars draw
from d−3 names excluding 0,2,L.

At anchor row a>0, let c_a be the number of lower suffix
ordinals covered by its physical C hole. The anchor price outside B
is 2c_a. Each selected ordinary lambda_j clears an edge and a column
term, lambda0 clears the two vertices instead, and the synthetic and
last-index combinations are not counted. Inside B the g0 carrier
is reserved and column terms overlap the strong packet, yielding
c_a+[t≤c_a]. Outside B, g0 is excluded from that band rather than
reserved. No B regular star uses g0. Relative to the ordinary C
deadline counts, ordinary row h at physical position j gains one
bridge exactly when both lambda_h and lambda0 are contained in both
C holes. The matched lambda_h ordinal k therefore earns one more
iff max(k,t)≤min(c_j,c_a). The bridge's B factor uses g0, so cannot
overlap any counted B extra role. No within-C duplication by tags.
The shared B/C gauge and exact strong-ray support follow from the
same e0/l_h pairing as in B-E35-FULL-LOWER-ANCHOR-B-FLOW.md.

Enumerate the anchor position and its short ordinal. For each pair
the rest is one integral assignment/flow (ordinary B row deadline
bonuses and compatible C ordinal slots, plus no-bonus assignments).
Validity checks in E35_joint_C_B_deadline_flow.py and physical
materialize_E35_one_defect_C_B_flow.py. Independent exhaustive
enumeration on 160 tiny cases exactly matches. 119/300 seeded d8
profiles improve the finite previous packet portfolio (ordinary
per-position B/C, B alone, full lower alternative), maximum
17 fewer product slots in the analytic grammar. Individual
physically projected ranks are rechecked and may have smaller gaps.

## Weighted disjoint carry after projection

In the raw chart V(0,j)=e0⊗lambda_j and
sum_j w_j lambda_j=0, including the last and synthetic (weighted Q
row identity). When the anchor is exterior to B and t≤c_a, its
diagonal lambda0 vanishes in C. The still-live column(0,j),slot2
share a B factor and inherit a nontrivial relation over their C
factors. Eliminating the synthetic pivot removes one product.
Likewise an ordinary matched exterior star has its diagonal
lambda_h gone, and the already established slot5 relation removes
one. The supports lie in disjoint (row,slot) groups. The B carrier
survives by its pairing with the exterior C row, and no A hole was
used; exact materialization asserts every operation, support
and active-factor rank. The partial flag always leaves the
synthetic direction outside the narrow band.

d8 max pilot: (16,17,17), B width1 extra height3, C physical
widths (14,9,8,8,8,8,7,3,2). Anchor/bridges give 2,317
(actual; analytical 2,318). Six disjoint column aggregates
(slot2 anchor plus five ordinary slot5) give **2,311**,
all 21,381,376 exact coefficients and 3 noncommuting blocks.

D17 Winograd wrapper has target (66,69,53), widths
((34,32),(35,34),(35,18)). The matched 1,508 exact
Strassen/Winograd placements across 116 shapes report eleven
improved individual placements, one measured strict full-shape
comparison (101,878→101,877 using only the guaranteed count).
The exact native partial-anchor (34,35,35) already reaches
17,990, rather than guaranteed 17,992. Do not equate this local
verification with a fully flattened global Brent verification.

## Uniform two-column specialization

For d≥6 the exact Winograd stencil with widths
((2d,2d−2),(2d+1,2d),(2d+1,d+1)) has target
(4d−2,4d+1,3d+2). Product with zero-based index 5 has native
shape (2d,2d+1,2d+1). Its A and B have full main logical
blocks; its C scatters to (0,1),(1,0),(1,1) in native trace
order. Hence exactly d last rows lack their last two
columns, and no other masks are needed for this recipe.

Use u=1, put only lambda0 into the lower suffix and its paired
upper direction into the other wide slot. The distinguished C
row gives 2d products, each of d−3 ordinary exterior rows gives
two, and the anchor gives two. The anchor column relation adds
one more. Thus the guaranteed replacement saves **4d−3** over
full R1(d), and two products over the same ordinary u=1 + exterior
common-column price. The other six exact terms remain valid:

    2 R1(d) + R2(d) + R_E38(d,2)
      + R_Q(2d,2d,d+1) + 2 R_Q(2d−2,2d+1,d+1) − (4d−3).

Here the two rectangular R_Q terms may be instantiated by
any exact schemes; the current d17 nested E49 uses four
commit-pinned public leaves and the exact Smirnov40×40 leaf.
No claim of a globally optimal or literature-best rank.

Physical d17 leaf after the one extra column aggregate gives
17,989 against an independently projected ordinary upper
bound 17,992 and common-leg compressed 17,991 at equal masks.
Physical d8 maximum pilot after equivalent compression is
2,311 against 2,315; controls checked at their respective
entire masked coefficient arrays. These are unrelated to
the interleaved tensor's different 91 fixed holes.

## Upper-aware anchor terms and A compatibility

With a fixed partial lower prefix, keep the literal alpha basis
(no filtered replacement by coordinate units). In the output-phase
row 0 the sum of adapted upper and lower left vectors is e0.
The explicit ghost for raw (row0, X) is minus alpha0 at row0;
the real upper/lower Q columns then give
X0+X2=e0⊗(alpha_j−alpha0) and
X1+X3=e0⊗(alpha0−alpha_j+lambda_j).
Both are equal to the corresponding Y sums, since offsets cancel.
By the destination rotations, edge(0,j) slots 7 and 2 have
these respective C factors. Slot 10 is minus slot 7 minus
ell_j, i.e. e0⊗(alpha0−alpha_j)−l_j⊗lambda_j.
This is rank two in general, but vanishes if its two raw row
components fit their respective masks. For the synthetic Q
upper row, X0+X2 is a nonzero multiple of e0⊗alpha0.
Boundary(0) slot18 has that form; slot14 is its opposite by
Y2(0,D)+Y3(0,D)=0. Boundary slot17 has fixed left e0 and can
also be taken when the anchor-row short hole is full width.

For no A holes and paired upper order identical to lower order
on the selected u names, the anchor row covering m upper
ordinals, including alpha0, gives m−1 slot7 terms, min(m,u)−1
slot2 terms, and two boundary terms (plus one for full width).
A C role matched to ordinary lower k earns the mixed slot10
bonus precisely when the anchor also covers both alpha0 and
alpha_k. All of these supports use slots distinct from any
ordinary B or C extra. The flow may distinguish equal lower
deadlines with different upper widths. In the uniform width-two
case m=u=1 the **two boundary terms explain the exact** observed
17,989 guarantee after the one aggregate. So the stronger
uniform packet saves 4d−1 rather than 4d−3 against full R1.

For A holes, require u+r>max A width where r=min(d,w−u),
w≥2u+2, and t_A≤d−2. Put alpha0 at upper ordinal r;
no assigned A deadline reaches that slot, so place it by
swapping two unassigned basis coordinates. Every other A
star and its original deadline survives. The first r upper
slots contain at least u−1 ordinary admissible names besides
alpha0. On A the C anchor's edge(0,j) slot6 has left e0,
excluded from every A hole by the position of alpha0. No A
star has name0, and other newly counted slots are disjoint.
This proves the A and partial C/B prices add under the stated
conditions; if the anchor row reaches upper ordinal r, all
selected paired alpha names lie in its band. For outer scans
one can conservatively shrink an available A hole to enforce
the strict margin and project the remainder afterwards.

D8 matched three-incident example: A widths 12,10,8,7;
B extra height3; raw C widths 14,9,8,8,8,8,7,3,2.
New projection 2,286 versus best tested prior 2,301.
Identical exact common-leg compressor gives **2,272 vs 2,286**
and the two output archives each check all 21,381,376 exact
coefficients and three noncommuting blocks.

D17 complete exact hierarchy now archived:
66x69x53_m101874_Q_B-E35-partial-anchor-outer-hierarchy.json.
64 Winograd identities, exact changed and normal leaf archives
(including both nested E49 leaves), 10,494 noncommuting outputs.
Same stencil and matched ordinary compressed leaf is 101,876;
earlier pinned tableau was 101,878. Independent D outer support
and cost audit: ../astra-D/audit_B_E35_101874_independent.json.
No globally flattened Brent check or literature-global claim.
