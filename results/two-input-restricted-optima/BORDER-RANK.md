# Geometric border optimum at m=2n

For n≥120 and 3≤b<K, in the dimensions of the main result and with
m=2n, the separate minimum geometric border rank is exactly 3n+2.
The entire output is retained. The companion exact minimum is 5n,
not merely a bound for one coordinate restriction.

## 1. Integer coefficient witnesses

Partition the K contracted labels into K-b private left labels,
which have full 2n rows in U, and b private right labels, which
have full n columns in V. Add to U one cell at each of three
right labels, all in the same row. Add to V one cell at a left
label in a fixed output column. The defining restricted product
has exactly 3n+2n monomials, giving the exact upper.

Exchange the old V and output modes. There is a 3-by-n outer
product, with short inputs x_i and long inputs y_j, plus an
opposite dot of length 2n whose B-variable at the one output
row/column intersection is y_(n-1). Classical Schönhage shifts
in the 3n products (x_i+z U_ij)(y_j+z V_ij) allow two rows
and n-1 columns of independent pairs. Complete each U column
to zero sum on row 2 (take last U column zero), and each V
row to zero sum on column n-1 (take last V row zero). Subtracting
one unshifted (sum x_i)(sum y_j) from the sum of products
leaves z² times the independent 2(n-1) dot terms: the cross
coefficients cancel exactly and completions never create other
order-two pairs. Read outer products at order zero. In the
row-2 last-column gate replace x_2 by x_2+z² w; its y-factor is
exactly y_(n-1). This adds one shared-variable dot product at
order two. The last independent dot term is a separate scalar
gate. Thus 3n+2 gates suffice geometrically. The entire Laurent
coefficient identity is over Z and works in char 2 without
nonunit constants or a degree interpolation argument.

## 2. Sharp geometric border lower

Apply the [opposite half-index coordinate specialization](AUXILIARY.md)
to the two input spaces. It cannot raise geometric border rank,
by closedness, and preserves their dimensions. For coordinate
masks let a_i,b_i be the row and column counts at a contracted
label. The two input marginals sum a_i or b_i over mixed labels,
where both are nonzero. The output marginal is the union area
of these rectangles, regardless of relative alignment.

Suppose border rank <=3n+1. The input marginals force at least
K-b-1 exclusive A labels and at least b-3 exclusive B labels:
subtract their maximum possible contributions from the prescribed
areas. Thus there are at most four mixed labels. Normalize counts
x=a_i/(2n), y=b_i/n. Each xy<2/n from its rectangle area, and
x+y<=1+xy by (1-x)(1-y)>=0. Total signed excess is 3/(2n)+1/n,
so the total negative deficit is at most 8/n. Every larger
normalized side exceeds 1/3 and every smaller one is at most 6/n,
including pure labels. The total small-side size and separately
the total tall deficit are at most 24/n. Comparing the first
area with the number j of tall A labels therefore forces
j=K-b (the discrepancy from this integer is <1).

Let P_+,Q_+ denote the absolute small sides on the right, left.
Then P_+=3+Delta and Q_+=1+E with Delta the left tall row defect
and E the right tall column defect. If r_L,r_R are the mixed
counts there, their two marginals are at least 2n r_L+3 and
n r_R+1. Thus r_L=1 and r_R<=3. In particular Q_+<=6, E<=5.
Let q be the union size of the right small row sets. Each such row
has at least n-5 right outputs; the left rectangle of size
(2n-Delta)Q_+ intersects at most q Q_+ of those. Also
Delta=P_+-3<=r_R q-3. Consequently the output rank is at least

    2n Q_+ + q(n-5-Q_+ - Q_+ r_R)+3 Q_+.

The q coefficient is always at least n-29. If Q_+>=2, or if
Q_+=1 and q>=2 (use the stronger coefficient n-9), the area
exceeds 3n+1. Thus Q_+=q=1, and all mixed right labels use the
same single row and all n columns. Since P_+>=3, exactly three
are mixed, Delta=0. The left tall side uses all 2n rows. So the
mask necessarily gives exactly the shared output-cell tensor
constructed in Section 1.

By the [disjoint outer-plus-opposite-dot lemma](AUXILIARY.md), replacing
the shared input by an independent coordinate would give a tensor of
geometric border rank at least 3n+3. This replacement can be done by
enlarging that input and adding one rank-one difference tensor, valued
in the dot output. Subadditivity therefore gives lower bound 3n+2
for the shared tensor, contradicting the original budget. Together
with the integral Laurent witness, the border optimum is 3n+2.

Public comparison: the fixed one-layer boundary of [Fan–Wang, December 2026](https://arxiv.org/abs/2612.09548)
and the [Solomonik–Bläser aggregation](https://arxiv.org/abs/2610.26563)
do not optimize both oblique input spaces at these prescribed dimensions.
