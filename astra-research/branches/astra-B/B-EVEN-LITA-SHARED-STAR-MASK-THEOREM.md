# Simultaneous even-LITA stars, including lower and boundary prices

Use the unadapted native trace of the stock even LITA 2d-square
identity, d≥4. Set L=d−1, let r_h=e_h+e_(d+h), and write

    μ = Σ_j(e_j−e_(d+j)) / (2(d−2)).

Choose a star row h from 1,…,d−2. For each real j≠h the following
three distinct ordinary-edge slots are supported on these rays:

| prototype leg | factor support | number |
|---|---|---:|
| `a+c` and `−a−c` | r_h⊗(e_j−e_h) | 2 |
| `b+d` | r_h⊗(e_h−e_(d+j)) | 1 |

The adjusted formulas for `a+c` and `b+d` cancel the column offsets:
`a+c=X0(h,j)+X2(h,j)−ρ_h`, `b+d=X1(h,j)+X3(h,j)+ρ_h`, with
`ρ_h=X0(h,h)+X2(h,h)`. The two occurrences of the first factor
are in ordinary-edge cyclic prototypes 2,3 (0-based). Prototype
3 is suppressed only if `π` is identically zero; expanding
`π(h,j)` gives `X0(h,h)+X1(h,j)+X2(j,h)+X3(j,j)−3Γ`, and only
(h,j)=(0,1) is zero in this chart. We avoid h=0.

In the first two boundary prototypes the third factors are the
identical `b+d` and `a+c` on the synthetic column. Formula for the
signed synthetic entry gives exactly `r_h⊗(μ+e_h)` and
`r_h⊗(μ−e_h)`. This is a genuine two-term extra cohort per star.
Each indicated row ray appears once per prototype and the three
tensor phases use distinct cyclic slots, so these tagged savings
can all be added as long as their gauges fit the shared axes.

For k distinct chosen star rows S and a zero rectangle of width w
with k≤w≤2d (k≤d−2), use a column space based at L:

- **w≤d−1:** choose w ordinary j≠L including S, use the rays
  `e_j−e_L`. All upper pairs for j within this list plus L give
  2kw products.
- **w=d:** use the whole upper-difference space and `μ−e_L`;
  the upper pairs plus one boundary give k(2d−1).
- **d+1≤w<2d:** use the full upper differences, `e_L, μ`, and
  q=w−d−1 differences `e_L−e_(d+j)` on distinct lower labels.
  The two boundary slots are covered, and the lower slots are
  covered except at j=h. Pick q labels minimizing overlap with S.
  This deletes at least `k(w+d−1)−max(0,k+q−d)` products.
- **w=2d:** every indicated factor fits, with k(3d−1) deletions.

The row rays overlap cleanly with preceding-column directions:
`r_h·(e_j−e_L)=δ_hj`, `r_h·μ=r_h·e_L=0` (h≠L), and
`r_h·(e_L−e_(d+j))=−δ_hj`. In particular for narrow W the
pairing rank is |S∩W| and for the wider choices it is already
full |S|. General prescribed exact row and col slot allocations
are compatible iff the actual overlap is that rank, by the basis
construction in `E35_even_gauge_control_materialize.py`. For a
shared physical high-coordinate block containing both masks, can
choose its row/col subspaces nested using prefix labels (some
available coordinates in either rectangle may be unused). This
lets one charge row and column concessions jointly on any subset
of the three legs of an adaptive outer term.

This is an exact family of masked tensor upper bounds, not a
statement about optimal masked rank. The d8 W=7 explicit three-leg
control removed 84/2,228 products with zero in all 16,777,216 Brent
equations and three exact blocks. Its gauges and artifacts are in
`16x16x16_B-E35-THREE-DEFECT-TRIPLE-STARS-df8969b91b-even-optimized-certificate.json`.

## Expanded row capacity and further exact controls

The auxiliary upper difference reference can be 0 (independent of
where the even stencil pins its synthetic lift). Then take any
k≤d−1 labels among 1,…,d−1, with no change in prices. For width
w≥d−1 even all d row stars can fit. In that case subtract exactly
one from the guaranteed per-leg price because the already-absent
Γ anchor's (0,1) edge suppresses the `−a−c` slot. When w=d−1
and all d rows are chosen, the shared pairing with the upper
difference space has rank d−1; at w≥d the added `μ−e_0` or
`e_0` restores rank d. These variants are directly selectable in
`materialize_even_LITA_star_masks.py`.

- d8, 2×8 / 2×10 / 2×15: **2,120** products, exactly 30+34+44
  disjoint omissions from 2,228, all 16,777,216 Brent and three
  blocks exact. `16x16x16_m2120_Q_B-EVEN-LITA-SHARED-STARS-981f1709b4-certificate.json`.
- d8, 8×7 / 7×8 / 6×15: **1,855** products, precisely 373
  removals (119+106+148, disjoint), beating the guaranteed
  1,884 from the stated cohorts. This is a more heavily mocked
  coordinate profile, not a rank algorithm for the full cube.
  `16x16x16_m1855_Q_B-EVEN-LITA-SHARED-STARS-ad09632227-certificate.json`
  has the explicit three compatible rational bases, all Brent
  coefficients and three exact blocks. Extra declines beyond the
  stated guarantee are fixture-specific unless separately proved.

## Cross-star and reverse-boundary expansion, all phases

The third factor of ordinary prototype 1 (zero-based) simplifies
using the same exact forms. Let P=a+c, Q=b+d, and u_i=Q_ii:

    Q_ji + P_ij + u_i = (r_i+r_j) ⊗ (e_j−e_(d+i)).

Thus any i covered in the chosen lower set V and any j≠i in the
same star set S create an extra omission (when the full ordinary
upper-difference space is available), in a new prototype. The gain
is (k−1)|S∩V|, except that the suppressed Γ edge (i,j)=(0,1)
is excluded. The old lower cohort loses |S∩V|, so together the
coefficient of |S∩V| is k−2. For k≥3 now choose V to **maximize**
its overlap with S; for k=1 minimize it; k=2 is indifferent. If
k=d and w<2d, V can exclude 0 with no loss of maximal overlap,
avoiding an extra already-dead Γ slot. At w=2d all ordered pairs
in S are eligible except that one Γ edge.

Also the fourth boundary prototype's third factor is the unshifted
reverse `a'+c'` on (D,h), since the preliminary shifts cancel. It is

    (1/(d−2)) Σ_(i≠h) r_i ⊗ (e_h−e_i).

Its row support is exactly the d−1 star rays excluding h and its
column support is the whole upper-difference space. Thus if
w≥d−1 it adds d omissions for k=d, one for k=d−1, and zero
otherwise, disjoint from the two forward boundary slots and all
ordinary edges. Both new prototypes rotate into distinct slots in
all phases, so their counts add under the previous pairing test.

Use `rebate()` in `scout_even_LITA_shared_star_outer.py` for the
expanded piecewise ledger. On the *same* 8×7 / 7×8 / 6×15 holes
as the old 1,855 witness, the expanded lower-label chart gives
**1,847**, with precisely 119+106+156 disjoint omissions from
2,228 as predicted by the expanded formula. Digest bceff1f4…53c9,
all 16,777,216 Brent coefficients and three exact blocks zero;
`16x16x16_m1847_Q_B-EVEN-LITA-SHARED-STARS-ad09632227-certificate.json`.

## Full-product hierarchy with a masked internal leaf

`36x47x45_m35689_Q_B-E35-even-shared-stars-outer-hierarchy.json`
proves an exact rational 35,689-product algorithm for the **whole**
36×47×45 matrix product. The comparator calibrated on the same
Strassen stencil and the capped archived routes was 35,764 (−75),
not a literature-global record claim. Widths `[24,12]/[24,23]/
[21,24]` give the first leaf two holes, B=1×3 and C=3×12, with all
three shared directions compatible. Its exact physical price is
6,401 vs 6,476, all 191,102,976 Brent equations plus three blocks.
All six other leaves independently satisfy full exact coefficient
checks; `B-EVEN-36x47x45-STAR-EXACT-INVENTORY.json` lists them and
their checks. The outer verifier checks all 64 stencil entries,
exact hole deflection/support, and 4,860 integrated noncommuting
outputs. Branch D independently reproduced the routing and counts.

The pilot full-price sweep has 154,890 Strassen/Winograd
placements on 3,066 formats, 105 strict relative to the archived
comparator, max 185 (a forecast until its own exact hierarchy is
replayed). `B-EVEN-LITA-SHARED-STAR-MASK-OUTER-cap96-expanded2.json`.

## Boundary-vs-lower trade and the larger fully replayed hierarchy

For widths at least d, the remaining directions after the d−1
upper differences need not be reserved for boundaries. Choose
b∈{0,1,2} forward boundary directions and q=w−(d−1)−b lower
directions. Every such slot has the same k base rebate before
cross-star bonuses; up to the Γ exceptions the difference is
(k−2)|S∩V|. In particular with w=d and k≥3, choose a single
lower slot indexed by a selected star rather than one boundary:
this gains k−2 extra terms. A zero-sum flag (b=0) cannot have
pairing rank d against all d next-axis stars, so retain a boundary
choice or spare physical coordinate when that shared rank is
required. `E35_even_star_tradeoff.py` chooses the exact ledger.
The three-mask d8 control (5×8 / 4×9 / 3×10) is exactly 2,028,
all 200 charged tags physically omitted and verified.

This expands the top scout into a complete exact **54×71×67 /
108,743** hierarchy, 188 below 108,931 in the compared capped
family. `54x71x67_m108743_Q_B-E35-even-shared-stars-tradeoff-outer-hierarchy.json`
contains the seven exact leaves and 64 stencil entries; 10,854
noncommuting integrated outputs pass. The physically masked first
leaf is 36³/r19,460, with 188 omissions, 2,176,782,336 full Brent
checks and three exact blocks. D independently checked the original
supports and paired-basis images of all 188 charged directions.
The 18×31×35/10,108 and 18×31×36/10,216 adaptive leaves were
materialized/verified; the 31×35×36/18,589 block sum pulls back
2,301,288 coefficient entries to its three independently verified
leaf solvers. No claim is made about a global record.

## Ferrers flags, exact three-leg generalization

Suppose each leg has k≤d−1 masked star rows with nested column
prefixes w_h and choose h=1,…,k (in their physical flag order)
with w_h≥h, reference 0. Put the upper differences `u_j=e_j−e_0`
first (j=1,…,d−1), followed by an arbitrary ordering of distinct
lower differences `v_j=e_0−e_(d+j)`. The paired next-axis row
ray r_h evaluates these as `δ_hj` and `−δ_hj`; any later lower
pivot with the same label can be replaced by `u_j+v_j` after the
upper pivot. This lower-triangular column basis operation preserves
every prefix flag. Each selected row thus pairs only at the first
occurrence assigned to its physical row slot, and all other chosen
columns act as kernel directions. Complete the row evaluations and
kernel as before. This constructs all three flags simultaneously
as long as each paired axis agrees on the first-pivot coordinate;
with local high/tail coordinates ordered deepest first, the natural
physical choices `r_h→slot h−1` and column prefixes meet this
condition automatically.

No need to replace a nested mask by one inscribed rectangle. The
per-leg guaranteed rebate is the sum of: 2min(w_h,d−1) per row;
one for each available lower v_j with j≠h on that row; and one
for each cross ordered pair (i,j) with i≠j when v_i is present
in both rows (since all upper u_j then precede it). The previously
proved reverse boundary term can also be added when all d−1
nonreference rows participate and every w_h≥d−1. Proof remains
slot-disjoint across phases. The three 16³ profiles `[12,9,7]`,
`[11,10,8]`, `[14,11,6]` give exact debts 49+51+51 and **2,077**
products. Under the same masks the best *single-rectangle price*
per leg only guarantees 2,104 in total (rebates 42+46+36): not a
lower bound for other masked methods. All 16,777,216 exact Brent
coefficients and three blocks pass in
`16x16x16_m2077_Q_B-EVEN-STAR-FERRERS-FLAGS-b703a8713b-certificate.json`.
