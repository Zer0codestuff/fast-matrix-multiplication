# A growing-width affine mask with leading-one products and near-output arithmetic

**Scope correction / easy stronger baseline.** The subpolynomial-product-
surplus corollary below does not require the reanchored Fourier compiler.
With the stipulated small chart \(V\) one can evaluate (5) directly:
it references at most \(4(w-1)(\ell-1)+(w-1)(w-2)(\ell-1)^2\)
literal bank keys per output, giving \(O(Ew^2\ell^2)\) total additions
over **every** associative data ring with exactly the same ordered
product budget. The older signed RS tape gives a similar immediate
small-chart corollary. Do not treat this note as a new near-output
compiler solely from the polylog-growing-width headline. The
reanchored route proved below does give a better dependence on
\(\ell\) and is retained as a starting point for the unsolved
simultaneous polynomial surplus and near-output work at width \(>2\).
At width two, the separate audited compiler genuinely uses a
polynomial-size match and polynomial surplus.

Take the one-coordinate affine incidence mask \(y=ax+b\) on
\(Q^2\) lines and \(Q^2\) points, \(Q=3^m\), with \(E=Q^3\)
required outputs. Fix any \(A,L>0\). For all sufficiently
large \(m\), every integer width \(1\le w\le(\log Q)^A\)
admits an exact circuit with
\[
   E\bigl(1+O_{A,L}((\log Q)^{-L})\bigr)
   \quad\text{ordered data-times-data products},
   \qquad
   O_{A,L,h}\bigl(E(\log Q)^{3A+L+c}\bigr)
   \quad\text{total scalar work}.
\]
Here \(c=1\) if 3 is invertible, and \(c=v_3(h)+1\) if
the unital associative data ring has fixed positive
characteristic \(h\) divisible by 3. Equivalently it holds
over every field and all rings in those two classes. Scalar
operations count fixed central scaling, addition and
subtraction; ordered products in the bank and tape remain
products in the original ring. The finite circuit is
nonuniform in the built mask and its fixed constants. No
claim is made for runtime of constructing the circuit or
coefficient bit complexity. The width-one case is direct.

More generally if \(w=Q^{o(1)}\), there is a uniform
choice of circuits for that width sequence with \(E(1+o(1))\)
products and \(Q^{3+o(1)}\) total arithmetic in the same
data scopes. This is not a claimed near-output total-cost
theorem at a fixed positive polynomial width exponent.

## 1. Spread tapes and their exact crossings

Use the audited ternary RR geometry and product palette
from [ordinary divisors](RR-ORDINARY-DIVISORS-AND-GENUS-OVERSHOOT.md)
§§1–2 and [packed roles](RR-PRODUCT-PALETTE-AND-PACKED-ROLES.md)
§2. Their geometric parameters do not depend on the code
dimension \(d\) except for the weighted bank. Use
\(n=\lfloor4.3m/165\rfloor\) and \(d=2s\) with
\(\ell=3^s\) the least power of 3 at least
\(w(\log Q)^L\). Thus \(d=O_{A,L}(\log\log Q)\),
\(\ell<3w(\log Q)^L\). For the subpolynomial variant
take \(\ell\) the least such power above
\(w\exp(\sqrt{\log Q})\), hence \(d=o(m)\). The
\(2s\)-dimensional \(\mathbb F_3\) code is injectively
lifted to the label field, its image \(V\) has \(\ell^2\)
elements. Identify \(V\) linearly with
\((\mathbb F_{3^s})^2\) over \(\mathbb F_3\) and take
\(w-1\) distinct members of its usual line spread
\(\{(u,cu):u\in\mathbb F_{3^s}\}\) plus the vertical
one. Denote the selected subgroups by \(L_j\), \(j<w-1\);
their pairwise intersections are exactly \(\{0\}\).
They are only additive subgroups of \(V\) in the label
field; no field-multiplicative preservation of this
identification is used. Write \(S_j=L_j\setminus\{0\}\).

Write \(g_v\) for the displacement (1) in the
[width-two compiler](RR-WIDTH2-LINEAR-COMPILER.md).
It satisfies \((g_v)_u=g_{v+u}\), preserves its type,
and partitioned physical positions. Write \(A_j(g_v)\)
and \(B_j(g_v)\) for lane j at the respective physical
vertex (not independent storage per \(g_v\)). At lane
\(j<w-1\) use the shared product of the sums of
\(A_j,B_j\) on each \(L_j\)-coset of each match. Each
lane j pays exactly \(E/\ell\) shared products. Put
\(U_j(g)=\sum_{u\in S_j}A_j(g_u)\) and
\(W_j(g)=\sum_{u\in S_j}B_j(g_u)\).
With \(f=w-1\), one private gate at g is
\[
           \Big(\sum_j U_j(g)+A_f(g)\Big)
           \Big(\sum_j W_j(g)-B_f(g)\Big).
\]
Subtract it from the sum of the \(w-1\) shared products
for g. Ordered expansion yields the desired width-w
output plus
\[
 \sum_j[A_jW_j+U_jB_j+U_jB_f-A_fW_j]
                         -\sum_{j\ne j'} U_j W_{j'}.            \tag{5}
\]
Every pair in (5) has distinct physical match positions:
the first four sums have exactly one at g, while in the
last sum \(S_j\cap S_{j'}=\varnothing\).
Thus all corrections use the ordinary off-diagonal bank.
They are **not** all anchored at the original output.
The strictly anchored lower bound for width three is
consistent with this tape.

The bank pays once per literal physical row, physical
column and ordered pair of lanes. Each such pair can use
the same allowed type/offset superset as §1 of the width-two
compiler. Since \(d=o(m)\), its relative weight is at most
\(O(3^d(29/81)^n)=Q^{-.02436\ldots+o(1)}\).
For definiteness the per-lane-pair price is \(O(EQ^{-.023})\).
The \(w^2\) bank channels and sharing cost therefore give
\(E[1+(w-1)/\ell+O(w^2Q^{-.023})]\) products, with the
stated bounds. The choice of spread within the chart
changes neither that bank price nor its physical factors.
One coset sum costs \(\ell-1\) additions; over each lane
there are \(E/\ell\) such sums, so constructing them and
all adjusted private inputs costs \(O(Ew)\) altogether.

## 2. Turning (5) into polylogarithmically many anchored jobs

A job uses two fixed ordered lanes, one anchored side and
a fixed finite offset list \(D\subset V\setminus\{0\}\).
For example with right anchor it produces
\(\sum_{\delta\in D}A_j(g_\delta)B_{j'}(g)\).
Section 2 of the width-two compiler proves routing
equivariance for **any such list**, since reanchoring and
the two vertex normalizations preserve the relative label.
Its equations (3)–(4) apply with values of the specified
literal bank lane pair. The prior proof only used the list
\(V\setminus0\) to define the fixed coefficients, not for
additive transforms. All shifts of outputs are predetermined
wire indices.

The first four terms per j in (5) give \(4(w-1)\) ordinary
jobs. For the last sum fix ordered j,j' and \(v\in S_{j'}\).
Run a right-anchored job at a general g' with offsets
\(D=S_j-v\) (\(0\notin D\)). Read its result at \(g'=g_v\)
and subtract from g. Then its contribution is literally
\[
                  \sum_{u\in S_j}A_j((g_v)_{u-v})B_{j'}(g_v)
                = \sum_{u\in S_j}A_j(g_u)B_{j'}(g_v).
\]
For a fixed \(v\), \(g\mapsto g_v\) is a permutation of
the same type fibre, inverse \(g\mapsto g_{-v}\). Thus
running anchored jobs at *all* g' does not add any fake
outputs or per-job data tables for a different operator.
Distinct jobs may reuse bank keys: they do not get newly
charged products. Every original mixed term has unique
\((j,j',v,u)\), including its sign. There are exactly
\(4(w-1)+(w-1)(w-2)(\ell-1)\) prescribed jobs if expanded
in this straightforward way.

## 3. Complete cost, prior comparison, and replay

For each job, the bank orbit width is
\(R=O(|M|Q^{-.023})\) and \(|M|=Q^{\theta+o(1)}\),
\(\theta=6(4.3/165)\). Hence the asymmetric dense slack is
even larger than in width two. Per job use the two-sided
anchored compiler, or the [primary ring correction](RR-WIDTH2-PRIMARY-CONVOLUTION.md)
when 3 divides the fixed data characteristic. Each costs
\(O(E(\log Q)^c)\), with the fixed dense first factor
introducing no ordered product. Repeating bank transforms
for each independent job is included in this bound;
pretransform reuse is optional. Physical outputs are then
combined at \(O(1)\) additions per job and output. Total
cost \(O(Ew^2\ell(\log Q)^c)\) proves both displayed
regimes. Unlike the width-two compiler, this keeps all
widths up to any fixed polylogarithm, not only a fixed
number of lanes. It does not show that the extra linear
work beats the classical operation count at growing
width: the saving again concerns ordered products while
retaining a near-output-size arithmetic exponent.

The affine physical rectangles still consist only of stars,
so direct dense tiling/Uznanski, which does help the vector
and tensor-power families, does not give this polylog-width
circuit and leading product count on the same one-shot
mask. The fixed side thin theorem is invoked inside a
bank linear operator, not on the original sparse inputs.
Selected-entry and output-sparse comparisons, including
[Alman–Vassilevska Williams](https://arxiv.org/abs/2610.06783)
and [Karingula–Lovett](https://arxiv.org/abs/2610.15663),
are as in the width-two note: their stated time bounds
are not leading-one ordered bilinear bounds over the data
rings here. These are concrete reduction attempts, not a
claim of comprehensive bibliographic priority.

Replay `python3 replay_rr_spread_reanchored_width.py`:
labels GF(9), all four 3-point spread subgroups, width 5,
data \(M_2(\mathbb F_7)\). It checks 40 anchored jobs, 29,160
job outputs, 58,320 reanchored bank uses, 34,992 mixed lane
uses by an independent oracle in the original chart, and
all 729 ordered physical outputs. The deliberately tiny
fixture has more than \(E\) shared products and provides
exact identity checks only, not finite/asymptotic savings.
