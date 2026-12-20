# Cyclic biflag: all mixed VWW angle cores removed

Choose two disjoint sets of ordinary internal labels,
V of size m and W of size l. In **each** phase require
the signed colour condition image in u=(1,1) on arcs
V→W and kernel contains u on arcs W→V. The W→W arcs are
unrestricted. For any oriented face with exactly one
V and two W vertices, each of the three trace rotations
vanishes: the outgoing colour image at its V vertex is
inside the kernel of the incoming colour. No ordinary
core multiplication survives in this entire VWW sector.
This differs from selecting a marked clique in one pair
of opposite half legs.

## Physical even lift and the two guards per V label

Use even LITA N=2d. On every variable axis assign, for
each V label i, the explicit basis vectors e_i and
e_i−e_(d+i) to groups A and B respectively; both raw
directions of W go in group C, all remaining coordinates
in group D. The A row-sum span and the B col-difference
span are orthogonal; W pairs nondegenerately inside C.
For every leg mask A×C and C×B.

The two rho/column corrections in the even adjusted
view need additional literal guards. At V label i,
rho_i is the V row sum times its own upper column, now
the literal A diagonal coordinate. The extra horizontal
pair offset is the raw lower V row times its own column
difference, now the literal B diagonal coordinate. No
hidden off-diagonal rows are involved. Mask these two
diagonals, or mask the stronger complete A×A and B×B
guard blocks. The latter is a four-class box geometry
with sizes (m,m,2l,2(d−m−l)); all wider statements about
the macro comparator use these complete guard blocks.

## Repeat budget, including the exact E33 same-edge identity

There are m·l(l−1) oriented VWW faces with 8 raw angular
products each. Replace their entire sector by:
- on a repeated arc V→W: 3 new products, zero existing
  receivers needed;
- on a repeated arc W→V: 3 new products, zero existing
  receivers needed;
- on a repeated arc W→W: **1** new product and six ordinary
  edge updates, with the third vertex in V.

The two-arc coefficient replay is separated by type
and by incoming/outgoing orientation. For WW the six
fixed pairs already span both two-arc correction columns.
For the same-edge correction write D=Y0+Y1, P=Y0+Y2,
S=Y2+Y3, Q=Y1+Y3. The unrestricted 64-coefficient identity is

    T_same = sum_cyclic (D_A P_B Y3_C - S_A Q_B Y0_C)
             + (Y0-Y3)_A (Y0-Y3)_B (Y0-Y3)_C.

The six cyclic terms are read into stock slots (8,0),
(7,2), (6,1), using the positive S/Q pair convention
(the literal stock gauge can differ in sign). The exact
24-dimensional receiver column space does not already
contain T_same, since the augmented rank is 25.
Furthermore the rank-one remainder has exactly four
normalized rational/complex representatives in this
quotient: choose either Y0-Y3 or Y1-Y2 on each leg,
with an even number of Y1-Y2 choices. All 16 projective
charts were solved exactly; this uniqueness is only
modulo the six specified immutable receiver pairs.

Each directed cross arc already drops six even LITA
stock products: the three cyclic occurrences of each
of the CD/BD and AC/AB pure prototypes, respectively
using the vanishing S,D or Q,P. These do not overlap
any WW receiver. If an active WW slot happened to be
zero on projection, permit it to become live within
the old stock budget; do not charge a new product.
Thus the uniform even masked-rank bound is

    R_even(2d) - (8m-1) l(l-1) - 6ml,

before optional generic common-leg compression; the
same inequality remains true after the extra full guard
mask via restriction. No exact bound on unmasked
multiplication follows.

The version-three colour ledger and independent dense
rational checks are in
B-E35-OPPOSITE-BIFLAG-MIXED-VWW-EXACT-v3.json.
The one-edge quotient/uniqueness artifacts are
B-E35-E33-SAME-EDGE-FOUR-RAYS.json and
B-E35-BIFLAG-WW-ONE-PRODUCT-EXACT-GROEBNER.json.

## Scope of the macro controls

For the complete guard blocks, 29 live macro cells and
195 literal rectangles form a frozen price control from
the pinned public/literature leaf portfolio. The LP dual
is rounded down and every box checked with exact integer
arithmetic; thus it is a rigorous bound on the best
partition using these leaf prices. A matched integer
partition (when reported) is independently checked for
exact cell coverage. This is not a rank lower bound for
the masked tensor itself, nor for stronger unlisted
leaf recipes. The full ordinary price is also examined
before optional physical restriction; when available,
the same physical clipped ordinary witness is preferable.

First sparse-guard physical control: even 18×18×18,
m2,l5, old local-face control 2842, first complement
route 2662 with four WW repeats (subsequently improved
exactly in the v3 file). Both checked all 34,012,224
coefficients plus three noncommuting blocks. The sparse
and complete guard versions are different masks.

## Cross-column fold and sharp ordinary stock charge

Write a_w = D(v,w) and b_w = P(w,v) per phase, with the
V label v fixed, and let A=sum_w a_w, B=sum_w b_w. Use
Π for a product across the three independent phase forms.
The complete contribution of both crossing-arc classes is
precisely

    sum_{w ≠ z} Π(a_w+b_z)
     = l sum_w [Π(a_w+B/l)+Π(b_w+A/l)]
       - sum_w Π(a_w+b_w) - Π(A+B)/l.

The first line groups the six directed same-arc moment families
by their complementary closing W name. The second follows by
expansion: the remaining pure and mixed total terms form the
single last cubic. Thus the exact cross price per V vertex is
at most min(l(l−1),3l+1), rather than 6l. At l=2 it is
exactly 2; at l=3 the six-product pair form is exactly
optimal for this isolated cross tensor, from the exact
5-dimensional commutator obstruction. The other finite
cross-star lower bounds in the scoped artifact do not
establish an unrestricted tensor-rank lower.

The ordinary stock charge can also be sharpened **uniformly**.
In even LITA the four ordinary cyclic edge prototypes
contain Q, S, P, P, respectively, and the zero tests
can also use the S in the first prototype or D in the
third prototype. In a V→W arc, P=Q=0 kills prototypes
0,2,3 (nine products). In W→V, D=S=0 kills 0,1,2
(nine products). For the complete guard case, let the
remaining literal V→V coordinates be u (A-row,B-col)
and v (B-row,A-col). A direct expansion in the explicit
dual shear gives raw signed colours (v,u−v,−v,v) and
rho=0; the two column offsets cancel. Thus P=S=0
identically on V→V and all four cyclic edge prototypes
vanish. This yields exactly the following **charged** slots,
with any additional uncharged zeros allowed:

    18 m l + 12 m(m−1).

The raw improved upper bound for complete guards is therefore

    R_even(2d) - (8m−1)l(l−1) - 18ml - 12m(m−1)
         + m·min(l(l−1),3l+1).

It uses no ring- or denominator-dependent rank relaxation.
This version strictly includes the earlier conservative
bound; geometry and comparison scopes are unchanged.

Physical results: 18³ complete guards, m2,l5,
2,550 vs 2,818 same-mask local face/ordinary common-leg
control, all 34,012,224 exact plus three blocks. At 32³,
m3,l4, the v4 shifted fold with W and exterior rebase
gives 13,639 vs 13,876, all 1,073,741,824 exact +3.
The equivalent pair fold has three fewer precompression
products and is tested separately. The complete-guard
macro LP certificate prices the d16,m3,l4 layout at
least 14,440 within its pinned palette; this is not a
general lower bound on masked multiplication.
