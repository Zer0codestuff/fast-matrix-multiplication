# One-sided sparse Pan: exact signed formulas beyond complete fine pairs

Take h≥4 and n=4h. On each of the three physical axes choose neither,
one, or both fine phases for a one-coordinate augmentation. There
are 64 charts, with physical dimensions n plus (0,1,2) on each axis.
These are literal exact {-1,0,+1} coefficient tapes for ordinary,
ordered matrix multiplication over any associative ring. For
example the following augmentation profiles have counts R_0+Δ,
where R_0=(64h³+204h²+320h)/3 is the previous zero-total square
family and the six bits order axis 0/1/2, fine phase 0/1 per axis.

| Bits | Shape | Additional products Δ |
|---|---|---:|
| 100000 | (n+1,n,n) | 8h²+2h+2 |
| 110000 | (n+2,n,n) | 16h²+4h+4 |
| 101001 | (n+1,n+1,n+1) | 24h²+38h+21 |
| 111111 | (n+2,n+2,n+2) | 48h²+86h+54 |
| 011111 | (n+1,n+2,n+2) | 40h²+68h+39 |

## 1. Sparse one-sided augmentation

Use the old 2h+2 signed coarse labels p_0,…,p_h with weight +1
and m_0,…,m_h with weight -1, with W diagonal and total S=0.
Let u_i=e_{p_i}+e_{m_i}, v_i=e_{p_i}+e_{m_0}.
The two coefficient charts for a fine phase are:

* On an unextended axis, E columns u_i,v_i and P rows
  -(e_{m_i}+e_{p_0})^T,u_i^T as before.
* On an extended axis, E columns u_i,v_i,z with
  z=e_{p_0}+e_{m_0}, and P rows -e_{m_i}^T,u_i^T,e_{p_0}^T.
  That is, change the P column at p_0 from the vector with -1
  on the old u_i positions to the sole new coordinate.

Direct pairing gives PWE=I and w^T E=0 in both charts.
The weighted P marginal Pw vanishes in the old chart; in the
extended chart it is exactly 1 on all u_i and on z, zero on
all v_i. This is one control vector, not h+1 independent ones.
Its coefficient entries remain ternary. It is important not to
append the dense all-ones vector to E: the latter chart is valid
but causes quadratic coefficient clashes on distinct triangles.

For leg s in Z/3, let X_s^*(i,j;f,g)=E_{s,f}[i] X_s(f,g) P_{s+1,g}[j].
For each fixed f,g the weighted right marginal Y_s(i;f,g) is
E_{s,f}[i] X_s(f,g) times the vector Pw of axis s+1, fine g.
The weighted left marginal is zero. Contraction of the weighted
three-leg native trace gives the physical trace for all axis widths
by PWE=I, even when the sizes of the fine phases differ.

## 2. Compensated raw and repeated aggregates

In the 72 signed monomials of verify_zero_stencil.py, two distinct
arcs give one endpoint appearing only once. If it is the source,
its weighted sum is zero. If it is the sink, both other factors use
one identical arc i→j and the singleton factor uses j→k. Summing
k therefore produces a missing weighted right marginal Y_s(j;f,g).
There are precisely 24 surviving monomials in the two phases
(counterterms recorded with opposite sign in margin.py:survivor).
The third-arc sector remains the exact desired eight fine traces;
all one-arc values vanish by S=0. No new assumptions are made
about commutativity, fields, or weights in a coefficient ring.

For a fixed ordered pair (i,j), abbreviate X_(fg)=X^*(i,j;f,g)
in each leg, D_f^+=X_(0f)+X_(1f), D_f^-=X_(1f)-X_(0f).
For each singleton leg and its fine labels (f,g), the four
entries per leg below express the 24 raw surviving monomials
using just 12 signed products (two terms grouped into D):

| Singleton (leg) | Other factors in A,B,C order | Sign |
|---|---|---|
| A | Y_A(j;f,g), X_(fg), D_f^+ | -1 |
| B | D_f^+, Y_B(j;f,g), X_(fg) | (-1)^(f+g+1) |
| C | X_(fg), D_f^-, Y_C(j;f,g) | (-1)^f |

All carry outer sign w_i w_j. Each active flag gives exactly two
rows before zero deletion on a fixed pair. The two addends of D
lie in disjoint fine blocks, and Y is ternary. Keeping the same
A→B→C leg ordering is essential.

For symmetric repeated labels, put D_i=X^*(i,i), S_ij=X^*(i,j)+X^*(j,i)
at the fixed diagonal fine phase. One now has
Σ_(j≠i) w_j S_ij = -2 w_i D_i + Y_i.
Thus the old repeated rewrite and +2w_i D_i^⊗3 remain valid
provided one adds Σ_s (D_i,D_i,Y_i) with Y_i in leg s. Indeed the
two-D, one-S terms are precisely those in which the old identity
uses this weighted sum. The cyclic orbit argument omits the
all-equal term then inserts the +9w_i D_i^⊗3 compensation before
this rewrite. Same-sign repeated pairs can still absorb the two
w_i S^⊗3 copies into any two repeated terms. We take the least
actual ternary layer count among those exact choices and the
unmerged choice, rather than assuming disjointness in every chart.

When at most one axis is extended (one or both fine phases), the
old anchor-cycle cancellation persists with one small change.
For the arc m_0→p_0, the accompanying r→m_0 factor is zero, and
p_0→r can survive only in the extended source leg. Every other
factor is then independent of r. A full mixed sum cancels by
S=0 and the right marginal of the *following*, unextended axis.
For symmetric distinct cycles, restrict r to ordinary labels.
Its missing anchors leave -X^*(p_0,p_0) in that sole varying
leg; the sign w_{m_0}w_{p_0}=-1 gives the +1 replacement used
above, while the other legs contain X^*(m_0,p_0). The cancelling
mixed anchor placements are disjoint, including repeated labels.
No such cancellation is assumed when two or three axes are
extended.

## 3. Uniform count and exact replay

Expand any integer factor into its signed magnitude layers, taking
every Cartesian product. This is an identity without division;
the emitted word has exactly the stated number of active ternary
products. To count for arbitrary h, use the action permuting
ordinary pairs (p_i,m_i) simultaneously. A tuple using k ordinary
indices occurs (h)_k times with canonical first occurrences.
The coarsest stencil has three labels; coefficient magnitudes in
any form are determined by the row and column fine phases, their
coordinate kind (u_i/v_i/z), and each physical pair-label's
equality to one of the at most three coarse labels. The entire
outside class is represented by a fourth ordinary label, also
for the 1-on-all-u_i marginal. Every k≥0 cohort is therefore
computed exactly at h=4, then multiplied by (h)_k. Divide the
*counts* by 3 (symmetric cyclic) or 2 (unordered repeated) when
needed. The resulting 64 ledgers are in orbit-ledger.json, with
brute coefficient counts for all 64 h=4 flags and exact
ordered coefficient expansions for the seven representative
h=4 fixtures in sparse-ghost-4.log.

The large materialized words have independent expanded-integer
checks in replay.cpp, which reads no chart, stencil or orbit
data: it expands all actual coefficient occurrences, cancels
signed coefficients exactly, checks every wanted monomial
individually, and rejects any spurious one. Thus it verifies
the entire coefficient array by sparse support rather than
looping over its many identically zero coordinates. Reproduce:

    python3 orbits.py > orbit-ledger.json
    python3 materialize.py 14 101001 test.fmm.gz
    c++ -O3 -std=c++17 replay.cpp -o replay.run
    gzip -dc test.fmm.gz | ./replay.run

For a large tape and low memory one can specify the shard count
and a shard index, e.g. replay.run 4 0 through replay.run 4 3.
Each checks its exclusive residue class on the first input
coordinate. Output factors are in cyclic trace order; transpose
them for the usual matrix output. The ordered coefficient
check, not a random test, licenses any associative ring.

## 4. Matched finite controls, not an unrestricted exponent claim

Use the pinned public Perminov ZT catalogue at
https://github.com/dronperminov/FastMatrixMultiplication/tree/8e63d7055ba069f383fd67d16b3e4ac46bfc4828/schemes/results/ZT ,
augmented by the local verified strict 6³/153 and 8³/336 and the
entire previous strict-square Pan portfolios. Close ordinary axis
sums, all oriented divisor Kroneckers and padding through side
96. Also close balanced support-adaptive block compositions for
29 exact public/standard outers (all pinned ZT files in the scope
2≤each axis≤8, rank≤64, plus standard signed Strassen if absent),
170 distinct oriented support patterns, including the same closure
after each of 99,014/31,648/2,499/103/0 direct updates. Every outer
coefficient is checked over Z before the adaptive pricing. This is
a measured arithmetic upper-bound portfolio; it is not an
exhaustive search over all possible ternary formulas, profiles or
gauges. The raw focus table is in adaptive-control96.json.

  format        previous    this tape     reduction
  37³             26,017       24,327        1,690
  56×56×57        76,496       74,958        1,538
  56×56×58        78,187       76,556        1,631
  57³             82,937       78,617        4,320
  58³             88,360       84,026        4,334
  93×94×94       333,041      320,751       12,290

The 64 choices give 153 strict improvements among 200 sorted format
cells for 4≤h≤23 against this matched finite prior. The six displayed
physical examples include the largest percentage (37³, about 6.50%)
and largest absolute saving in the finite scan. Other cells have
the uniform proof/ledger, not individual physical archives.

Neither the measured square nor the rectangular cyclic exponent
beats the previous verified strict 56-cube exponent 2.783144…
in this family. Pan 1980 and Pan 1982, and Schwartz-Zwecher
(https://arxiv.org/abs/2508.01748), have stronger nominal
broader-coefficient formulas; this has not matched their strict
physical coefficient model or proved any absolute priority.
No statement about global rank, ω, additions, or running time.
