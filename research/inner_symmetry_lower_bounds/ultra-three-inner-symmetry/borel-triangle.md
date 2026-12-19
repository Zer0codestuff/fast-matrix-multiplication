# Three independent flags give a sharp rectangular exponential rate

Over native F_q, q≥3, let the three **independent full upper
triangular groups** act at the three vertex indices of ordinary
MM(m,n,c). Each shared occurrence uses the dual action. The rank
with reduced active projective support satisfies

    q^(m+n+c−7) ≤ R_Borel(m,n,c;q) ≤ m n c · q^(m+n+c−3).            (1)

Thus the sharp base-q exponential rate is the **sum** of the
three vertex dimensions up to an additive O(log(mnc)) in the
exponent, even for rectangular multiplication. This contrasts
with the 6n+O(1) rate for three full linear groups at square
size n. It does not assert an unrestricted rank bound.

For native F2, a finite active support exists precisely when
m,n,c≤2, and then the exact count is m n c. Larger dimensions
contain the [binary flag obstruction](poset-linear.md).

## Upper bound

On one shared index of dimension d, the scalar-pairing active
formula from [poset-linear.md](poset-linear.md) uses at most
d q^(d−1) lines, including d=1. Tensor the three pairing
formulas and group their edge factors into the three matrix
coefficient factors, as in the trace tensor of a triangle.
The full product of the three flags permutes these projective
lines, all with nonzero weights.

## Lower bound from one necessary orbit

Use the coefficient representation by arrows around the triangle,
with the groups acting by independent base changes at the vertices.
The last-last-last target triangle is nonzero, so some term has
a nonzero bottom-right coefficient on each arrow. Write its
arrows in blocks

    A = [ X  a ]
        [ b  d ]

at their last row and column; each d≠0. Fix this term. Let r
be the minimum of the ranks of its three arrows.

At each vertex i take the last-column unipotents

    g_i = [ I  u_i ]
          [ 0   1  ].

Their product group has q^(m+n+c−3) elements. A projective
stabilizer within a p-group fixes each nonzero coefficient
matrix literally: its scalar lies in F_q^× of order prime
to p. Thus on an arrow from j to i, the equation is
g_i A=A g_j. Comparing the last column gives
d u_i=A u_j, where the shears are extended with bottom
coordinate zero. Hence the stabilizer tuple is determined
by any one u_j, following the cycle. Each u_i is in the image
of its incoming arrow, so by choosing the smallest such
image the stabilizer has at most q^r choices.

Now enlarge the group at **one** vertex i by allowing its
prefix identity to be replaced by an upper unitriangular H
on a chosen subset of prefix rows. Use its incoming arrow
from another vertex j, whose prefix action is still identity.
The stabilizer's top-left equation becomes

    (H−I) X = −u_i b.

On the kernel of the bottom prefix row b this gives
(H−I) X|ker(b)=0. Removing the last row and column costs
rank at most two and restricting the column space to ker(b)
costs at most one. Thus X|ker(b) has at least t=max(0,r−3)
independent rows. Choose H supported on any such t rows
in their original upper-triangular order. Row independence
forces H=I in every stabilizing element. Therefore the
enlarged group has size q^(m+n+c−3+t(t−1)/2), while the
stabilizer still has at most q^r elements. Since
t(t−1)/2−r≥−4 for every r≥1, the term orbit gives (1).

The enlargement is internal to the full Borel groups.
It is still a p-group: at the altered vertex an upper
unitriangular subgroup on prefix rows acts on all available
last-column shears. No assumption is made that the overall
term set preserves its weights, or that the highlighted term
itself has small matrix rank.

For F2, restriction to any one index with dimension at
least three invokes the three-coordinate one-index
transvection obstruction. If all axes have length at most
two, a nontrivial binary two-dimensional upper triangular
group is conjugate to the coordinate transposition group
(both have one nonzero square-zero off-identity Jordan block).
The [single-cycle theorem](README.md) already forces the
naive count whenever there is such an axis. The tensor
product of the two-term binary pairing formulas attains it;
if all axes have length one the statement is immediate.

## Replay

`borel_triangle_test.py` checks the defining top-left and
last-column stabilizer equations on three exact native
fixtures, including a nontrivial three-row enlargement and
a rectangular case. It computes the stabilizer dimension
with linear elimination and checks exactly that every
nonidentity prefix matrix in its fixture fails the selected-row
equation. The rank bound above does not rely on these fixtures.
