# Exact characteristic selectors for a masked matrix product

For every finite nonempty set of primes S there is one finite, rectangle-free
output mask whose exact optimum in the compiler defined below is C over Q
and over every field of characteristic outside S, and C+g in every
characteristic in S, and C+|S|g over Z. The gap g can be made arbitrarily large.
The optimizer may use different contracted coordinates on every cycle,
with arbitrary left and right linear encoders. The lower bound does not
assume that these encoders arise from projectors.

This is a theorem about a specified split bilinear compiler for masked
outputs. It asserts neither unrestricted tensor rank for these masks nor
a new ordinary square matrix multiplication record.

## 1. Compiler and budgets

The target has contracted width D and outputs A_i B_j on edges of a
bipartite mask, where A_i is an input row and B_j is an input column.
Every chosen six-cycle has b_e shared edges, with b_e=2 or 3; its other
6-b_e edges are private. The examples below have no four-cycle and have
no six-cycles other than the designated ones.

On cycle e an algorithm may choose any D-by-D matrix P_e=L_e R_e with
paid width r_e and compute A_i P_e B_j at all six edges. It uses the
integer [eleven-product width-two C6 kernel](../cycle-mask-review/README.md)
on coordinate pairs and six classical products if there is a singleton.
Each output then separately pays for a dot product with coefficient
matrix I-P_e on a private edge or with

    Q_i = I - sum_(e incident to i) P_e

on shared edge i. Both ranks are valid lower bounds on the corresponding
counts over a field, since each split product contributes rank at most
one to that coefficient matrix. The encoders need not be common between
cycles, and P_e need not be self-adjoint, idempotent or commuting.
What is excluded is sharing gates between distinct residual outputs or
replacing the declared local kernel by a different multiwidth algorithm.

Write T_priv for the total number of private edges. Suppose positive
rational numbers x_i on shared edges satisfy sum_(i in e) x_i=1/2 for
every cycle. Put lambda_i=1-x_i. If s_i=rank Q_i, then
D <= sum_(e incident to i) r_e+s_i. Every private residual has rank at
least D-r_e, even when that last bound is negative. The kernel costs at
least (11/2)r_e. Consequently

    cost >= D*T_priv + sum_e (b_e-1/2)r_e + sum_i s_i
          = D*T_priv + sum_i lambda_i (sum_(e incident i) r_e+s_i)
                        + sum_i x_i s_i
          >= C0 + sum_i x_i s_i,

where C0=D(T_priv+sum_i lambda_i). These multipliers are rational
inequalities on integers, not arithmetic in the field.

If weights w_i in F_p sum to zero at every cycle and sum to one over
all shared edges, then in characteristic p

    sum_i w_i Q_i = I,  hence  sum_i s_i >= D.

Thus that characteristic requires at least C0+D min_i x_i products.
Reduction of any proposed integral program modulo p gives the same
integer lower bound. All widths and paid products of the original
program are still valid bounds after reduction.

Two certificates make this sharp. For the generic characteristic,
use projectors whose incident sums are I, whose ranks are even, and
whose complements have exact rank factorizations over the coefficient
domain. Each private residual then costs exactly D-r_e and every shared
residual is zero. For characteristic p and for integers, take
edge-disjoint cycles covering every shared edge except exactly one with
weight x_i=min x. Choose P_e=I for those cycles and zero otherwise.
For even D, both bounds are now attained exactly.

The same lower proof also covers a blockwise Laurent version of this
compiler, if each of the output identities above is required only
modulo positive powers of the parameter. Over the Laurent field each
output coefficient matrix is then I+O(t), so it is invertible. The
weighted sum at shared edges is also I+O(t) in the excluded characteristic.
The rank inequalities need no bound on poles in the intermediate maps.
This statement concerns the same separated residual model only.

## 2. A uniform projector and matching source for every odd prime

Fix odd p, put d=2p, and write chi for the quadratic character of F_p
with chi(0)=0. Use p+1 rows and columns indexed by infinity and F_p.
The infinity row has 0 at infinity and 1 elsewhere. Row x in F_p
has 1 at infinity and chi(x-y) in column y. Every row has norm square
p and exactly one zero. The infinity row is orthogonal to every finite
row because the nonzero character sum is zero. For distinct finite
rows the non-infinity inner product is -1: for y unequal to x', the
ratio (x-y)/(x'-y) runs over F_p excluding 1. Thus the rows are
orthogonal over Z. This is a conference-matrix form of
[Paley's construction](https://doi.org/10.1002/sapm1933121311).

For each (p+1)-subset S of the d coordinates, embed the conference
basis on S and complete it by the coordinate axes off S. Include all
B=2^(p+1) sign flips on S as separately indexed contexts, and repeat
each of them h times, where 1<=h<p and hB=1 mod p. Vectors are taken
as rays modulo their global sign, but contexts are never identified.

Every norm-p ray has a p-element support. In each containing S, exactly
one conference row has that support, and four sign choices produce
the given ray (the missing sign and global sign are free). There are
p possible S, so each such ray occurs 4ph times. Each coordinate axis
occurs hB*binom(2p-1,p+1) times, which is -1 mod p, whereas the total
number of contexts hB*binom(2p,p+1) is 0 mod p. These congruences
follow by comparing coefficients of X^(p+1) in
(1+X)^p(1+X)^(p-1) and (1+X)^(2p) in F_p[X].

Assign every context to one of its axes off S, for instance the least
one. For each coordinate i, append enough occurrences of the entire
coordinate basis to bring the number assigned to i to a multiple of
p, assigning all these additional copies to i. The number appended in
this step is 0 mod p, by summing all assigned counts. Append one more
coordinate basis and leave it unassigned. Now the total number m of
contexts is 1 mod p, and every ray, including every coordinate axis,
has total multiplicity divisible by p.

Group the assigned occurrences for each ray into p-tuples, and group
its remaining occurrences into p-tuples separately. The p-tuples form
a p-uniform hypergraph on the m contexts (edge labels distinguish
parallel edges). Each p-tuple uses p distinct contexts since no basis
contains a ray twice. Mark the p-tuples obtained from assigned
occurrences. They are a matching covering all but the unassigned
context. To a p-tuple for ray v assign the projector vv^T/(v^T v).
These sum to I at each context. Their factorizations and those of
their complements are defined over Z[1/p]: the complement uses the
other rays of any basis containing v. There are exactly 2m p-tuples,
since each context contributes d=2p ray occurrences.

## 3. Converting the source into a rectangle-free mask

Replace each p-tuple by a path of 4(p-1)+1 cycle variables numbered
0 through 4(p-1). Each path edge is a new shared context incident to
its endpoints. Attach the p old contexts to variables 0,4,8,... in
any order, one old context per listed variable. The number of shared
contexts incident to each variable is now two or three.

Use P at even variables and I-P at odd ones. All internal contexts
have incident sum I and the old contexts see exactly their former
projectors. If the original p-tuple was marked, mark the even
variables of its path; otherwise mark the odd variables. Every new
context has exactly one marked variable and every original context
except the unassigned one has exactly one.

Give the old contexts x=1/(2p) and w=1 mod p. In gap i, from variable
4(i-1) to 4i, assign to its four internal contexts

    x: (p-i,i,p-i,i)/(2p),    w: (-i,i,-i,i) mod p.

The two internal x values sum to 1/2 and the two internal w values
sum to 0 at an unported variable. At a port, the neighboring internal
numerators add to p-1 and the w values add to -1; this includes the
endpoints (where only one internal neighbor contributes). The port's
external edge gives the missing 1. Hence all the identities in §1
hold, and the global w sum is m=1 mod p since the internal w weights
cancel in each gap. The smallest x is 1/(2p), including at the single
uncovered original context.

Realize each shared context i as its own diagonal edge (R_i,C_i).
For a variable incident to two contexts a,b, insert a private row and
column indexed by a fresh symbol z. Add the four edges
(a,z),(z,a),(b,z),(z,b); together with (a,a),(b,b) these are a C6.
For a variable incident to three contexts a,b,c, add cross edges
(a,b),(b,c),(c,a) to their three diagonal edges.

To see why the resulting mask has no spurious small cycle, first
consider the bipartite incidence graph of cycle variables and shared
contexts. A cycle in that graph must use two different path modules:
within one module there is only a path and each old context meets
that module in at most one port. Between two ports in one module
the incidence distance is at least eight on the path, plus two links
to old contexts, so every incidence cycle has length at least twenty.
In particular two variables cannot share two contexts; every added
edge is private. If a four- or six-cycle existed in the output mask,
collect the variables owning its private edges. There are at most
six and at least one such variable, because the diagonal edges form
a matching. Their incidence graph is a forest. Consequently their
hexagons are glued as a forest of pieces: one can remove a leaf
piece with at most one shared diagonal edge connecting it to the rest
(ignoring degree-one context nodes). No other vertices are identified.
A simple cycle using exclusive edges of that piece and the rest
must travel at least five edges in the leaf piece and at least five
in the rest, the latter by induction since the rest has no cycle
shorter than six and contains the gluing edge. A cycle of length at
most six must therefore be precisely one designated hexagon.

Take two copies of the d-dimensional space, so D=4p. Every projector
and complement has even rank and the rank factorizations required
in §1. This proves optimal cost C0 in every characteristic except p
and C0+2 in characteristic p and over Z. For a multiple of this
width, take that many copies of the factorizations: the gap is
D/(2p). In particular, the upper bound in the good characteristic
is defined over Z[1/p], with equality over any field admitting
these coefficients. All identities are ordered bilinear identities,
and also work over associative unital rings in which p is invertible
as a central scalar.

For p=2, the separate [51-by-8-by-51 example](../oblique-cycle-review/README.md)
has the same gap formula D/(2p), starting at D=8. Its projector
source uses known Cabello bases and a shorter graph-subdivision
construction. The weighted proof in §1 specializes to x_i=1/4 and
w_i=1 there.

Finally choose D a multiple of 4p for every p in S. Take p disjoint
copies of the prime-p mask for each p in S, on disjoint row and
column sets. No legal kernel crosses these components and residuals
are charged separately. In a characteristic in S exactly one type
of component pays extra, totaling D/2. Over Z all component lower
bounds apply, using their own primes; the resulting gap relative to
Q is |S|D/2. Outside S the sum of generic budgets is attainable.
Thus over fields the precise bad-characteristic gap is uniform, and
over Z it is the sum of the individual prime penalties. For singleton
S the two gaps agree.

## 4. Concrete witness and exact replay

A smaller 43-context basis list for p=3 is pinned as 'bases.json'.
It has norm squares 1 and 3; the verifier checks every basis, repeats
each recorded multiplicity, groups the ray occurrences, and solves
the finite assigned-axis residue problem exactly. After path expansion
its mask has 1,419 rows and columns, width 12, 731 shared edges, 774
six-cycles, and 3,741 outputs. The counts are:

| Coefficients | Optimal products in this compiler |
|---|---:|
| Q, or characteristic other than 3 | 42,742 |
| Z, or characteristic 3 | 42,744 |
| All classical output dot products | 44,892 |

The recorded 1,084,713,364,944 coefficient positions are checked by
exact substitution: the local integer tape checks all its ordered
Brent positions; each private complement and each shared projector
sum is checked entry by entry. This proves all ordered global
coefficients including zeros, without running a trillion-entry dense
loop. The verifier independently finds every four- and six-cycle
in this fixture. The exact matching computes the Z witness.
The all-prime theorem is proved symbolically above, not inferred
from the fixtures. The verifier also checks orthogonality, path
weights and the multiplicity arithmetic at p=3,5,7,11,13,17; for
p=3,5 it explicitly enumerates the parent sign charts.

Replay with Python 3.9+:

    python3 -B verify_paths_v2.py | cmp - replay-v2.json

Run from this directory with the adjacent C6 kernel verifier present.
The package's root replay validates all hashes before running tests.

## 5. Prior art and boundary of comparison

[Cui, Mančinska, Nezhadi and Roberson](https://doi.org/10.1007/s00023-025-01632-5)
study projector-valued matching in graphs and hypergraphs. The
projector identity as a matching concept is not new. The p=2 source
orthogonal bases are due to
[Cabello, Estebaranz and García-Alcaine](https://arxiv.org/abs/quant-ph/9706009).
The norm-p conference construction is classical, as cited above.
[Schönhage](https://doi.org/10.1137/0210032) studies partial and total
matrix multiplication; his framework should not be confused with
this compiler budget. The local C6 proof invokes the known exact
rank of the full 3-by-2 by 2-by-2 product for its lower bound
([Alekseyev](https://doi.org/10.1016/0196-6774(85)90019-7)).
The nearby [Kauers, Moosbauer and Wood work](https://arxiv.org/abs/2602.11041)
combines products via shared factors in ordinary multiplication.
What is established here is the characteristic-specific exact cost
after placing the projector identities into C4-free output masks,
with a dual lower bound valid even for arbitrary oblique
contractions in the declared compiler. We do not claim priority for
unrestricted characteristic-dependent tensor rank or ordinary MM.

