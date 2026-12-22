# C928 · Binary same-lane anchors obstruct any independent external-ray improvement

Let G be any simple bipartite output mask with e edges and width w.
Work over **F2**. In the matrix space of bilinear coefficient arrays,
let $U_0=\bigoplus_{\ell=1}^w U_\ell$, where $U_\ell$ is spanned by
the allowed-both-endpoints, same-lane coordinate monomials at lane
$\ell$. This is the $we$-dimensional span of all classical products.
The target space S consists of the e independent dot matrices inside
$U_0$.

Consider any exact formula chosen as rank-one dyads whose span
contains S. Group the dyads outside $U_0$ by their distinct nonzero
images in the quotient by $U_0$. Let h be the number of such images
and d their span dimension, with zero if none. Then
$$
      R\ \ge\ we-w(h-d).
$$
In particular **no saving is possible when the external images are
linearly independent**, including any chart of external dimension
one (since over F2 there is just one nonzero external image in that
chart). This applies to every mask, even dense ones, and to arbitrary
dyad factors and output routing within the stated quotient chart.
It is not a global rank lower bound once the image labels have
relations, and is not a claim about nonbinary fields or border rank.

## Canonical core per exterior image

In F2, a nonzero dyad is the 0/1 indicator of a Cartesian product
of its two factor supports; there are no nontrivial scalar gauges.
Its external image can therefore be identified with the set O of
such pairs not allowed-and-same-lane. Fix nonempty O. Let $A_0$ and
$B_0$ be the row-lane and column-lane coordinates which occur in O,
respectively. Both are nonempty. Every dyad in that class contains
them in its factors, and $D^0=\mathbf 1_{A_0}\otimes\mathbf 1_{B_0}$
is itself a dyad in the same class. Indeed its support is a subset
of every member's support and contains all off-mask entries O.

If a candidate adds a row-lane coordinate i beyond $A_0$, every
pair $(i,j)$ with $j\in B_0$ must be allowed and same-lane; otherwise
it would generate a new external entry. Hence if optional rows
exist, $B_0$ lies entirely on some fixed lane L and all optional
rows lie on L. Likewise if optional columns exist, $A_0$ lies on
some lane M and all optional columns lie on M. If both types of
optional coordinates are present in a single dyad, their pairs
must also be allowed and same-lane, so necessarily L=M. It follows
that **each actual dyad in the class differs from $D^0$ by a vector
supported on a single lane** (the lane may vary between members
when L≠M). This proof uses neither regularity nor absence of
four-cycles. A dyad inside $U_0$ likewise lies on a single lane.

## Project the spanning condition one lane at a time

Let G be the span of the internal formula dyads. By the last
observation, it is a direct sum over lanes of subspaces $G_\ell$
of $U_\ell$. Put $c_\ell=\dim U_\ell/G_\ell$ and $c=\sum_\ell c_\ell$.
The number of internal formula gates is at least $\dim G=we-c$.

For an external formula dyad write $D=D^0_v+\delta_D$ with v its
class and $\delta_D$ supported in a single lane. There are k external
formula gates, giving at most k lane-pure vectors $\delta_D$,
zero vectors allowed. When a linear combination of all dyads
lands in $U_0$, the total coefficient on each exterior class
forms a dependence among the h class images. The resulting
possible combinations of class cores thus form a subspace H of
$U_0$ of dimension at most $h-d$. Consequently
$$
     S\ \subseteq\ G+\operatorname{span}\{\delta_D:D\text{ external}\}+H.
$$
The projection of S onto each $U_\ell$ is *all* of $U_\ell$,
because its e distinct dot matrices contain every coordinate
basis monomial in that lane. Passing to each quotient
$U_\ell/G_\ell$ and summing the dimension bounds gives
$c\le k+w(h-d)$. Thus $R\ge we-c+k\ge we-w(h-d)$.

## Connection to the exact cycle scouts

For the width-two cycle $C_{2n}$, C927 exhausts the
one-exterior-ray chart in F2 for n=3,4,5 and finds no saving.
The argument above explains that exhaustive result for
all cycles, widths and masks. It does not rule out more general
cycle decompositions: a two-dimensional binary external chart
can have three nonzero images and one dependence, leaving open
up to a two-gate saving at width two, exactly the gap still
allowed by C922. Coefficient factors beyond binary or arbitrary
rank-one pairs after extension to an algebraic closure require
separate analysis; the all-ones core argument is intentionally
restricted to F2.
