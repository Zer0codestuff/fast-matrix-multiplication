# Exact integer multiplication on a six-cycle output mask

Six entries of an ordinary 3-by-2 times 2-by-3 product form
a cycle if row i keeps columns i and i+1, modulo three.
Their split bilinear rank is exactly **11** over every
field, and their integer rank is also 11. Computing them
by a disjoint cover with rectangular subproducts takes 12:
the output mask has no two-by-two rectangle, so each
rectangle has one singleton outside index and its own
optimal rank is its classical volume.

This packet gives an exact signed formula, an all-field
lower by restriction to a known ordinary rank, and an
unbounded C4-free family on which the formula beats
every literal rectangle partition. It does not assert an
ordinary full-product record or historical priority for
the displayed masked identity.

## Eleven ordered products

Write the three left rows as (a,b), (c,d), (e,f);
write the three right columns as (u,v), (w,x), (y,z).
Use:

| Slot | Product |
|---:|:---|
| 0 | a(u-w) |
| 1 | (b-e-f)(u-x) |
| 2 | (a+b-e-f)u |
| 3 | b(v-x) |
| 4 | c(w-y) |
| 5 | d(x-z) |
| 6 | -(e+f)x |
| 7 | (d+e+f)(x-y) |
| 8 | (c+d+e+f)y |
| 9 | (d+f)(z-y) |
| 10 | (b-f)(u-v) |

The output rows are decoded as follows, with zero-based
indices. Each entry is checked against its two ordered
monomials.

| Output | Linear combination | Expands to |
|:---|:---|:---|
| 00 | -P1+P2+P3-P6 | au+bv |
| 01 | -P0-P1+P2-P6 | aw+bx |
| 11 | P4+P6+P7+P8 | cw+dx |
| 12 | -P5+P6+P7+P8 | cy+dz |
| 22 | P5-P6-P7+P9 | ey+fz |
| 20 | -P1+P3-P6+P10 | eu+fv |

Only additions, subtractions, and ordered left-times-right
products appear. The identity therefore holds over every
associative ring, including noncommuting matrix blocks.

For the lower bound specialize the three right columns to
U, V, U+V. Every adjacent pair is an invertible linear
chart of U,V with determinant 1 or -1. Thus the six observed
entries determine all six outputs of ordinary 3-by-2 times
2-by-2 multiplication. [Alekseyev's arbitrary-field lower
bound](https://doi.org/10.1016/0196-6774(85)90019-7) for this
ordinary shape is 11. Restriction cannot increase rank,
so the masked rank is at least 11. For integers reduce
a putative smaller formula modulo a prime. This lower does
not rely on the numeric search that suggested the formula.

Schönhage's [Partial and Total Matrix
Multiplication](https://doi.org/10.1137/0210032) and the
BCLR three-entry examples are relevant earlier partial
constructions. The full ordinary 3-by-2 times 2-by-3
shape has rank 15 over every field by [Burichenko's
proof](https://doi.org/10.1515/dma-2026-0015). Computing
all nine outputs by adding six coordinate products to
our formula would therefore be uncompetitive.

## An optimal edge-disjoint cycle packing in a C4-free mask

For q=3^h label the left outer indices by (a,b) in F_q^2,
and right outer indices by (x,y) in F_q^2. Keep the output
when y=a x+b. This bipartite graph has q^3 edges and
degree q. It contains no C4: two distinct nonvertical
lines meet at most once. The field only labels the mask;
the product arithmetic can be over any ring.

Fix a basis of F_q over F_3. At each step select one
unused coordinate, with nonzero direction xi, and
partition the active slope-abscissa pairs into 3-by-3
blocks in that coordinate. Within each block let
a_i=a_0+i xi, x_i=x_0+i xi for i=0,1,2 and select the
six pairs (a_i,x_i) and (a_i,x_(i+1)). For every y_0
in F_q set

    y_(i+1)=y_i+a_i xi,   b_i=y_i-a_i x_i.

This closes after three steps because the sum of the a_i
vanishes in characteristic three. The rows (a_i,b_i) and
columns (x_i,y_i) therefore form the required six-cycle.
As y_0 runs through the whole field each edge on the
six chosen slope-abscissa pairs occurs exactly once:
each y_i, hence each b_i, is a translate of y_0. The
remaining slope-abscissa pairs have x digit equal to
a digit plus two in the selected coordinate. Fix these
relations while processing successive coordinates. At the
end, the remaining pairs form a bijection of slopes with
abscissae and induce a perfect matching of the original
incidence graph.

The count is (q^3-q^2)/6 edge-disjoint six-cycles,
with q^2 edges left over. It is optimal **as a packing**:
at every vertex an even number of incident edges can
belong to cycles, so the odd degree q leaves at least one
edge at every vertex, or at least q^2 edges globally.
No claim says the resulting arithmetic count is optimal
among all simultaneous algorithms for the whole mask.

For even contracted width k, independently pair the k
coordinates and apply the eleven-product formula on
each selected cycle. Compute the matching edges
classically. The exact ordered multiplication count is

    k q^3 - k(q^3-q^2)/12.

Literal rectangular partitions require k q^3 by the
C4-free argument. The saving approaches 1/12 of that
baseline. Odd k uses the same rule with one remaining
coordinate computed classically, saving
floor(k/2)(q^3-q^2)/6. No coefficients depend on q.

## Exact replay

    set -o pipefail
    shasum -a 256 -c SHA256SUMS
    python3 -B verify_cycle_v2.py | cmp - verified-v2.json

The replay compares all 216 ordered Brent coefficients
against the six-entry target, runs three noncommuting
2-by-2 block trials, and verifies every cycle edge and
the leftover matching for q=3,9,27. The q=27 case
verifies the entire 19,683-edge construction and gives
36,207 products at contracted width two. Files not in
the manifest are provisional discovery work only.
