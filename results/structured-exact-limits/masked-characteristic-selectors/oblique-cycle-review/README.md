# Exact arithmetic separation for cycle-based output masking

An exact integer six-cycle kernel can be combined with **rational
contraction subspaces** to beat every separate coordinate pairing
on a rectangle-free output mask. On the displayed 51-by-8 times
8-by-51 masked product, the optimal count in the model below is

| Coefficient domain | Optimal paid products |
|---|---:|
| Q, or a field of characteristic different from two | 1086 |
| Z, or a field of characteristic two | 1088 |
| Any fixed global coordinate pairing, over any field | 1088 |
| Literal rectangular partitions | 1128 |

The rational witness uses coefficients with denominator at most
four. It contains 1086 products and verifies all 23,471,424
ordered Brent positions, including unvisited zeros. This is
a separation for a precisely specified template model, not an
unrestricted bilinear rank lower bound for the whole mask.

## Model and graph

Start with a simple triangle-free graph H of m context vertices
and E context edges. For each vertex i create a shared output
edge (R_i,C_i). For each context edge ij add its own private
row R_e and private column C_e, and four private output edges
(R_i,C_e), (R_j,C_e), (R_e,C_i), (R_e,C_j). The two shared edges
and these four private ones form a C6. The output mask is
C4-free, and these are its only C6s. Indeed the graph has two
separate edge-subdivision copies of H, joined by the shared
matching. A cycle using none of those joining edges has length
twice a cycle in H. A six-cycle using them must use exactly two
and one subdivision path in each copy between the same endpoints,
which identifies one context edge. Four joining edges cannot
form a four- or six-cycle, since different shared edges are
vertex-disjoint and every intervening path within a copy has
length at least two.

The contracted width is D. For each C6 choose an arbitrary common
D-by-D contraction coefficient matrix P_e. Its contribution on
all six outputs is A_i P_e B_j. It is implemented by factoring
P_e through any paid width r_e, then using the verified eleven-
product integer C6 for each coordinate pair and six classical
products for a remaining singleton. A private edge has residual
I-P_e; a shared edge at i has residual

    Q_i = I - sum_(e incident i) P_e.

Residuals are paid separately, using general rank factorizations
of the individual dot product coefficient matrices. There is no
requirement that P_e be a projector, that two such matrices
commute, or that they are simultaneously diagonalizable. The
model does exclude coupling residual dot products to each other
or replacing the width-two C6 through a different, stronger
multiwidth kernel.

A global coordinate-pair scheme is the special case where the
same basis is used for all contracted sides and each 2D coordinate
packet chooses an edge-disjoint family of C6s. Since private edges
are exclusive, each packet chooses a matching of H. This count
is D(m+4E) - (D/2) nu(H) when D is even. Simultaneous global
change of basis does not affect the matching bound.

## Lower bound allowing arbitrary coefficient matrices

Over a field, let s_i be the matrix rank of Q_i, and let r_e
be the paid width for cycle e (so rank P_e<=r_e). Each of the
four private residuals of e has rank at least D-r_e. Summing
the per-context rank inequality and the gate budget gives

    mD <= 2 sum_e r_e + sum_i s_i,
    cost >= 4ED + (3/2) sum_e r_e + sum_i s_i
         >= 4ED + (3/4)mD + (1/4) sum_i s_i.

These inequalities are valid even if some paid widths exceed D.
For odd m, in characteristic two

    sum_i Q_i = m I - 2 sum_e P_e = I,

so the sum of residual ranks is at least D. The proof over Z
reduces the entire proposed tape modulo two. The paid widths
cannot increase and the cost of each original residual still
bounds the rank of its reduction, so the same lower applies.
No integrality or simultaneous-basis assumption is used in this
lower. Over characteristic different from two the first bound,
without the final D/4, will be tight.

## A rational projector packing attaining the lower

Use the nine orthogonal bases of [Cabello, Estebaranz and
García-Alcaine](https://arxiv.org/abs/quant-ph/9706009), equations
(1)-(9). The eighteen rays are represented by integer vectors
with squared lengths 1, 2 or 4. Each occurs in two contexts; turn
it into an edge between those contexts, and label that edge by
its rank-one orthogonal projector. The sum of the incident
projectors is I at each context. This is a known quantum matching
witness; see [Cui, Mančinska, Nezhadi and Roberson, Quantum Perfect
Matchings](https://doi.org/10.1007/s00023-025-01632-5). Here it
is used entirely as an exact rational linear algebra identity,
not as a quantum computing step.

The context graph has six triangles, with disjoint edge sets.
Subdivide one edge of each triangle into a path of length three,
alternating the labels P,I-P,P. This preserves the identity at
every old and new context and makes the graph triangle-free.
It now has m=21 and E=30, and the final output mask has 51 rows,
51 columns, and 141 edges. Its maximum matching has size ten,
both by odd cardinality and by the replayed matching witness.

Double every projector on two copies of the four-dimensional
space, so D=8 and each rank is even. For rank two, its factors are
two copies of the defining ray and the same ray divided by its
squared length. For a complement, take the three other orthogonal
rays in one of its original bases. This gives exact factorizations
with denominators dividing four. At every context the residual is
zero. Every private residual attains rank D-r_e. There is no
unpaid multiplication in the encoding, since all scalar
coefficients are fixed. The resulting exact budget is
4ED+3mD/4 = 1086. In characteristic two and over Z the matching
of size ten gives the matching budget 1088; this meets the
proved 1086+D/4 lower.

The same translation works for any odd triangle-free context
graph with an exact projector-valued matching and a matching
leaving one vertex unmatched. Subdivision as above preserves
feasibility and the one-unmatched property when starting from
such a matching. Replicating the contracted space by a positive
integer factor gives an unbounded additive gap in this compiler
model. It does not imply a separation for unrestricted rank.

## Reproduce

From this directory, while the verified local six-cycle packet
is at the adjacent path:

    set -o pipefail
    shasum -a 256 -c SHA256SUMS
    python3 -B verify_oblique.py | cmp - verified.json

An optional new output pathname emits a byte-identical complete
rational gate tape. The replay verifies the source bases and
their subdivision, enumerates every four- and six-cycle in the
mask, checks the matching, factors every coefficient projection
and private residual, and compares all ordered Brent coefficients.
It makes no empirical assumption about possible optimization.
