# Exact affine-incidence masked multiplication by shared path corrections

**Theorem.** For q=3^h let the output of multiplying a q²-by-2 array by a
2-by-q² array be required exactly on the incidences y=ax+b between finite
lines (a,b) and points (x,y) over F_q. There are deterministic, ordinary
exact bilinear algorithms with signed-ternary coefficient vectors using

    5q³/3 + O(q^(3−1/34))

data multiplications, over every associative unital ring, including
noncommutative rings. The incidence-label arithmetic is in F_q and is
independent of the data ring. The matched isolated-cycle construction at
the pinned revision uses 11q³/6 + q²/6. Thus the savings tend to 1/11 of
that exact product count. These are counts of unrestricted scalar
products in linear forms in the chosen ring; they are not statements
about dense MM, exponent omega, runtime, or a lower bound against all
exact algorithms for the mask.

## 1. Signed exact tape with errors on one nonedge

In a length-three path, write A(row leaf)=(a,b), A(row center)=(c,d),
B(col first)=(u,v), B(col remote)=(w,x). These eight letters denote data,
not incidence coordinates. The three desired outputs L,M,R are au+bv,
cu+dv,cw+dx in this order. Use the five ordered products

    P0 = (−a+b+c)(v+w−x)
    P1 = (−a+c)(−u−v−w+x)
    P2 = (a−b−c−d)(v−x)
    P3 = cu
    P4 = dv.

Uncorrected L=P0+P1+P3, M=P3+P4, R=P0+P2+P4 additionally have the errors
+b(w−x), 0, −(a−b)w respectively. Correct with the two ordered products
H0=b(w−x), H1=(a−b)w. Their inputs are only the leaf row and remote
column. H0 fans out with coefficient −1 to every L output and H1 with
+1 to every R output among the paths with exactly those ordered endpoints.
No symmetry of the data-ring multiplication is used. Each output
belongs to just one path, so fanout never creates coefficients other
than ±1 in an output factor. Even numerical values of the endpoint
coordinates are irrelevant to the formula. Thus m edge-disjoint paths
with the same ordered endpoints cost 5m+2, and disjoint sets of outputs
from separate such banks can be written together into one algorithm.

## 2. Petals, disjoint types and exact count

Write distinct labels alpha,beta for the leaf line. For nu≠0 let its
remote point be (alpha,alpha²+beta+nu), a nonincidence. For every s≠0 use
center line (alpha+s,beta+nu−s alpha). It goes through the remote point
and meets the leaf at first point of abscissa alpha−nu/s. The paths at
s and −s form a simple 6-cycle (distinct two center lines, two first
points and one remote point). Both corrections depend only on this leaf
and remote, so every such cycle at fixed nu and fixed leaf shares them.

For an incidence (line,point), its signed type is [x−slope] with
[u]={u,−u}; type 0 is treated separately. Define t=nu/s. In order, the
three path edges have *unsymmetrized* types −t,−s−t,−s; replacing s by
−s negates all three. For every fixed s and edge position, varying the
leaf over all q² (alpha,beta) gives each edge of this unsymmetrized type
once. For positions 2 and 3 the line coordinates are sent to
(alpha+s,beta+nu−s alpha), an invertible affine map; for position 1 the
line is unchanged. Given the line and type, the point is unique. It
follows that disjoint triples of distinct nonzero signed types
{[s],[t],[s+t]} cover disjoint outputs, with full coverage on every type
claimed. No output is counted more than once, even across different nu.

Let N be the total number of packed triples, R the remaining signed
types, T the number of correction-bank labels used (counting rounds
rather than distinct labels only makes the bound weaker), and
3N=(q−1)/2−|R|. There are Nq² six-cycles or 2Nq² paths; use two
multiplications per remaining output. Therefore an exact count when
charging one bank per round is

    10Nq² + 2Tq² + 2(q³−6Nq²)
    = 2q³−2Nq²+2Tq²
    = 5q³/3 + q²/3 + 2q²|R|/3 + 2Tq².

This partitions every one of the q³ incidences. Width k extends by
independent width-two channel pairs and an ordinary single channel if
odd. In particular for even k the count is k/2 times this expression.

## 3. Uniform number of packing rounds

Within a fixed nu, the map [s] ↔ [nu/s] is an involution. Its nonfixed
pairs are disjoint. Retain the pairs for which the third signed type
[s+nu/s] is in R and distinct from both pair coordinates. The third
coordinate is well-defined and injective on the retained pairs:
if the two sums agree up to sign, negate both roots of one pair if
needed, then both are roots of the same quadratic with product nu.
So the conflict graph of the triples has degree at most 3. Each of its
two pair coordinates can occur as the third coordinate of at most
one other triple, and its third coordinate can occur in at most one
other pair. A deterministic greedy independent set retains at least
one fourth of the triples.

Let S=union_(r in R) r, which is symmetric and excludes 0. Suppose
|S|≥epsilon q. Choose d≤h such that the cap-set upper bound in
F₃^d is <epsilon 3^d/2. For a uniform random affine d-flat, the
expected density of S on it is at least epsilon, and at least an
epsilon/2 fraction of flats have density ≥epsilon/2. Each such flat
contains a proper three-term arithmetic progression in S. Every
proper progression is a full 3-point affine line in characteristic
3. The probability it lies in the flat is exactly
3^d(3^d−1)/(q(q−1)): it suffices to contain two specified distinct
points, and all ordered distinct pairs are equally likely by affine
symmetry. Dividing the probability lower bound by this probability
shows at least epsilon q(q−1)/(2·3^d(3^d−1)) distinct proper
progressions. The upper bound on cap sets used here is the
Ellenberg–Gijswijt bound 3 κ^d with
κ≤(1+2/3+(2/3)²)/(2/3)^(2/3)<14/5.

For each proper progression choose a deterministic unordered pair
{x,y} of its elements. Its third is −x−y. These three have distinct
nonzero signed classes: two distinct members could have the same
class only if they were negatives, forcing third element 0. The
pair creates a candidate at nu=xy, with third signed type [x+y].
A fixed (nu,unordered root-class pair) has at most eight preimages:
choose signs and order for the root-class pair; the third element is
then determined. Consequently some nu has ≥epsilon q/[16·3^d
(3^d−1)] available candidates, and one round retains at least
epsilon q/[64·3^d(3^d−1)]. At each round at least that many triples
have disjoint signed types. Iteration terminates at 2|R|<epsilon q
in O(3^(2d)/epsilon) rounds, uniformly in q for fixed epsilon. For
large q an earlier used nu need not be reconsidered if a maximal
disjoint set of its candidates was already used; allowing repetitions
does not invalidate the count.

Quantitative choice: set epsilon=q^(−1/34) and
d=ceil(log(6/epsilon)/log(15/14))+1. This achieves the strict cap-set
threshold. Since 15^16>3·14^16, we have
3^d=O(epsilon^(−16))=O(q^(16/34)), so d≤h for sufficiently large q.
Then T=O(epsilon^(−33))=O(q^(33/34)). Both R and T error terms in
the exact count are O(q^(3−1/34)); finitely many smaller q are
absorbed by the universal constant. A deterministic planner can scan
O(q²) pairs of labels per iteration, pick a most populated candidate
set, and greedily choose a disjoint pack. It uses
O(q^(3−1/34)) field operations plus sorting/storage overhead and
writing the O(q³) gate schedule. Setup, additions, and multiplication
of ring elements are separate measures.

## 4. Replay and priority boundaries

Run: PYTHONDONTWRITEBYTECODE=1 python3 replay_exact_shared_error.py.
The standard-library replay expands all 48 ordered coefficients of
the local identity over Z. It checks the complete output partition
through q=81: all 531441 incidences, with 472392 distinct ones
assigned to paths at q=81. At q=27 it actually assembles all 19683
outputs on noncommutative 2-by-2 integer blocks. At q=243 it checks
a section b=0 and the exact schedule count (not a complete enumeration
of all output assignments). The theorem itself proves the full
partition by the affine bijection for all q. Ledger:

    q       shared correction construction   pinned isolated-cycle count
    27                     36450                        36207
    81                    918540                       975402
    243                 24800580                     26316171

The q=27 control is allowed to be faster; use min with pinned there.
The schedules are greedy examples, not optimal counts. The rectangle
baseline is exactly 2q³ in this literal disjoint-cover model: the
incidence graph is C4-free, every covered rectangle is a star, and
its width-two flattening has rank twice the number of edges. This is
not an unconditional lower bound on algorithms mixing rectangles.

Matched source: Zer0codestuff/fast-matrix-multiplication, commit
458fcf82dcc4d3cf482bd939202715054240e3f7, file
astra-research/branches/ultra-five-square-lifting/integral-lita/synchronized-pencils/cycle-mask-review/README.md
(read through the designated read-only GitHub source). The primitive
five-term *approximate* path is Bini, Capovani, Lotti and Romani,
https://doi.org/10.1016/0020-0190(79)90113-3, and partial multiplication
has been studied at least since Schönhage,
https://doi.org/10.1137/0210032. The cap-set input is Ellenberg and
Gijswijt, https://arxiv.org/abs/1605.09223. The BCLR Laurent witness
saved in this branch splits into two ordinary five-term path charts,
so is not claimed new as a local border-rank result. The claimed
delta is the exact specialization's two *common terminal corrections*,
and their use to improve the same affine mask across all 3^h. Targeted
prior-art searches (affine incidence + C4-free/selected-or-masked
outputs + cycle/path packing/bilinear complexity, and primary BCLR/
Schönhage) did not locate this global construction. This does not
assert an exhaustive literature priority result, nor compare with
generic sparse-input SpGEMM, arbitrary output masks or border rank.

Two independent audit targets: (i) expand the ordered local tape and
re-derive all three affine routing bijections, verifying that global
fanout cannot double-count or alter a sign; (ii) check the cap-set flat
sampling, bounded map fibers to nu, degree-three conflict bound, and
dependence of T on epsilon and q.
