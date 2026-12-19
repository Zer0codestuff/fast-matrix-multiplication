# Oblique subproduct rigidity and genuinely three-dimensional compositions

**Verified positive algorithms:** see [the row-decoded constructions](coded-evidence/README.md) for explicit 3×8×9 at 160 and 28×42×58 at 30,831. These use row-dependent decoding, outside the single-sandwich model studied below.

All statements about numerical **prices** below use the included fixed rational
menu, not the unknown tensor rank of each size. No new 312-product algorithm,
absolute rank lower bound, or asymptotic improvement is claimed.

## A sharp obstruction on 7 × 7 × 9

Charge every independent, proper submatrix-multiplication call by its shape's
entry in `small_prices.tsv`. A call can use independent arbitrary linear changes
of basis and rectangular sandwich maps on **each** of its three inputs in trace
form. The calls may overlap or cancel, and their coefficients may be signed.
No common computation between two distinct calls is refunded.

* On 7 × 7 × 9, the minimum is **320**, attained by a 7 × 7 × 5 call (176)
  and a 7 × 7 × 4 call (144). **Every optimum is this split in some basis of
  the 9-dimensional index space.** This is 7 more products than the unsplit
  313 identity in the same menu.
* On 9 × 9 × 9 the minimum is **511** (8 × 9 × 9: 430, then 1 × 9 × 9: 81)
  against the standalone price 486. On 7³, 5³ and 4³ the proper-call minima
  are 251, 98 and 52, against whole-call prices 246, 93 and 48.
* These bounds do **not** preclude a cheaper subformat algorithm, general maps
  on matrix entries that do not factor as sandwiches, or an algorithm sharing
  individual bilinear products across calls.

### Why a table of shapes certifies arbitrary changes of basis

Write the coefficient of A[i,j] B[j',k] C[k',i'] as
δ(i,i') δ(j,j') δ(k,k'). Group the six indices into three pairs. This
regrouping identifies the target with the identity operator on U⊗V⊗W,
of dimension N=mnp. Under the same regrouping a single subproduct, with
separate left/right linear maps on each matrix, becomes a Kronecker product
X⊗Y⊗Z; X,Y,Z are the compositions of the two neighboring index maps.
Their ranks a,b,c are at most the billed dimensions. Cropping monotonicity of
the given menu allows us to charge the attained shape (a,b,c) in a lower
bound. Omit zero calls. A nonzero scalar can be included in any one factor.

Write r(q) for the menu price, |q| for volume, t for the target shape. The
operator images must span the whole N-dimensional space, so their total
volume is at least N, even if they overlap and cancel in the identity. Mark
an image of shape q with least r(q)/|q|. For budget B, necessarily
r(q)N ≤ B|q|. For any remaining image of shape p, r(p)|q| ≥ r(q)|p|.
The two factor subspaces along axis j meet in dimension at least
max(0,p[j]+q[j]−t[j]). The tensor product of these three intersections
belongs to the intersection of the images. Modulo the marked image, this
second image can therefore contribute at most

    g(p;q) = |p| − ∏_j max(0,p[j]+q[j]−t[j])

dimensions. This argument uses linear algebra, not a simultaneous basis for
the subspaces; it remains valid over any field with appropriate prices.

Now minimize the cost of obtaining at least N−|q| extra dimensions with
unrestricted copies of the permitted (gain,price) pairs. This is a relaxation:
it forgets all intersections except with the marked image. Its lower bound
is computed by L(0)=0, L(h)=min_p[r(p)+L(max(0,h−g(p;q)))] over positive
gains. `oblique.py` independently tests the bound by maximizing dimension at
fixed budget rather than minimizing expense at fixed dimension. It enumerates
the full anchored shape menu; neither DP assumes a number of terms or special
gauges. See `oblique_certificate.json` for bounds and surviving anchor shapes.

### Rigidity at equality

At budget 320 the only possible minimum-density anchor on 7×7×9 has actual
shape (7,7,5). Its image is U⊗V⊗W₅. In the quotient U⊗V⊗(W/W₅) the remaining
images still span. They have total budget at most 144. The same covering
certificate at target (7,7,4) says its proper-image cover requires at least
147, even without requiring an operator identity. Therefore one of the
remaining images maps onto the entire quotient and costs at least 144. There
is no budget for a third call; the only compatible actual size of the second
image is (7,7,4), since (7,7,5) costs 176. The two full-space images are
complementary, U⊗V⊗W₅ and U⊗V⊗W₄. Two summands whose sum is the identity
and whose images are complementary are the corresponding projections. Thus,
after choosing a basis for W₅⊕W₄, the calls induce precisely the two usual
complementary index projections. This classifies the induced operators, not
the internal factorizations used to implement each subproduct.

### Small replay

```
python3 -B oblique.py > /tmp/oblique-check.json
cmp oblique_certificate.json /tmp/oblique-check.json
```

The 165-row scalar price menu for sides ≤9 is extracted from `matched.tsv`
with `awk '$1<=9 && $2<=9 && $3<=9 {print $1,$2,$3,$4}'`. No external
software, source fetch or prebuilt binary is needed for either DP. The
older `exact_boxes.py` and `independent_boxes.py` cover disjoint coordinate
partitions only and are not needed for the stronger oblique result.

## Positive evidence: a three-dimensional five-box topology

Cut (m,n,p) at (x,y,z). In the eight binary-index cells, take a pair along
x at y=z=0, a pair along y at x=0,z=1, and a pair along z at x=y=1.
Add the two remaining cells. Every potential plane cut would divide at least
one box. The corresponding shape multiset is

    (m,y,z), (x,n,p−z), (m−x,n−y,p), (x,n−y,z), (m−x,y,p−z).

Thus any independently available rational ranks for these five shapes sum
to an upper bound, without a border-rank argument. For instance, at
(29,39,50), (x,y,z)=(20,30,30), the costs are 11769 + 7898 + 2320 + 3061
+ 3061 = **28109**, versus 28130 in the matched closure. This is a
**composition of menu entries**; this directory does not contain explicit
factors for all quoted leaves or a full 28109-row audit. The 3061 terms are
the (9,20,30) Orly catalogue entry. The 7898 leaf splits into 3914 + 3984;
2320 splits into 720 + 40². The other main leaf is the owner's explicit
(29,30,30) price-11769 decomposition. No global record inference is made.

Over all target dimensions up to 64 the 1,452,971,520 parameter tests give
38 winners on the first input, only seven on the stronger input. Largest
matched improvement is 21 products, not the weaker comparator's 49. The
seven explicit coarse identities can be checked by `verify_recipes.py`.
The strengthened costs combine prior cap96 tables listed in `matched.py`,
the local rank-64 table, specific archived entries, and ordinary closure
(splits, crops, Kronecker products) at cap96. It is not an exhaustive audit
of every construction or publication. For screening, `line_cover.cpp`
separately excludes any proper disjoint coordinate-box tiling below the
matched cost on 9,716 / 45,759 nontrivial shapes (versus 3,553 by density
alone); this is not used to certify the oblique statements above.

Full larger replay in this directory (not needed for the small theorem):

```
c++ -std=c++17 -O3 ../astra-D/audit_E_close.cpp -o close_local
python3 -B matched.py
c++ -std=c++17 -O3 skew_scan.cpp -o skew_scan
./skew_scan matched.tsv > matched_skew.tsv
python3 -B verify_recipes.py
```

### Border of the same structured model

The proof of the lower bounds used only that the reshuffled sum has full
image. Consequently **every** reshuffled sum of proper calls billed below
320 at 7×7×9 is singular, not just unequal to the identity. Its determinant
vanishes identically; singular matrices form a Zariski-closed set. The same
budget obstruction therefore survives even a limiting family of such oblique
sums over the algebraic closure (and analogously at 9³ below 511). The
prices are still those of the fixed menu: this is not a lower bound for
unrestricted border rank or for subcalls charged their unknown border ranks.
A full-rank limit is impossible even if coefficients blow up. This extends
the lower bound; no uniqueness of a limiting parametrization is asserted.

## Exact rank deficit at the headline budget

At a total price of **313**, the largest possible rank of the reshuffled
7×7×9 operator in this same proper-oblique-call model is **431 out of 441**.
This is sharper than saying only that the determinant vanishes. It also
holds for limits because all 432-row minors then vanish. To attain 431,
use the (7,7,8) call at price 274 for a 392-dimensional slab, plus 39
independent (1,1,1) calls on different coordinates of the residual
49-dimensional slab. The resulting operator is a diagonal projection.

For the upper bound, suppose rank 432 were possible and mark a minimum-
price-per-volume summand as above; use 432 in place of N in the density
filter. The quotient span/budget test, including the requirement that a
particular additional shape can occur at least once, leaves only these
possibilities (up to exchanging the first two axes):

* Anchor (6,6,6), price 153. Remaining budget 160. Only (3,6,3), (6,3,3)
  at 40 and (6,6,3) at 80 remain possible. Enlarge the marked image by
  extending its third factor to all nine dimensions. This 324-dimensional
  superspace already contains the anchor. Each 40-cost call adds at most
  24 dimensions outside; the 80-cost call adds at most 33. Total rank is
  at most 324+4·24=420.
* Anchor (6,7,5), price 150. Remaining budget 163. Only the two 40-cost
  shapes above and (6,7,4)/(7,6,4) at 123 remain possible. Their individual
  gains modulo the anchor are at most 54 and 168 respectively. To cover
  222 additional dimensions at this budget requires **one of each price**.
  Extend the anchor's third factor to all nine dimensions. This 378-
  dimensional superspace allows gains at most 18 from the 40-cost call
  and 28 from the 123-cost call, giving total rank at most 424.

`flags.py` checks the forced-one lists with integer budget DPs over all
proper shapes, then can repeat the pruning for any anchor superspace that
expands a subset of its factor spaces. `flags.json` includes the certificate
for each price from 300 to 320; in 300–313 the exact attainable rank is
budget+118. For 314–319 we give ranges where the first certificate does
not close, not exact maxima. `rank_profile.py` supplies the constructive
slicing DP. All prices and rank tests are over integer tables.

### Complete 46-budget frontier and one-step jump

A stronger finite check closes **all** the previously bracketed budgets.
At a price of 319, the maximal reshuffled rank is exactly **437**, and
at 320 it jumps to **441**. For every integer B from **274 through 319**,
the exact maximum is **B+118**. (The ranges in the previous paragraph
describe the earlier, weaker checker.) In particular this is a computed
finite model with an attained rank at every stated price, not extrapolation.

For the 319 upper bound, suppose 438-dimensional span were possible.
For each admissible least-density anchor, form all seven proper product
superspaces obtained by keeping each anchor factor or expanding it to the
whole ambient factor. For each remaining shape store its seven maximal
quotient gains and its table fee. Forcing one occurrence removes shapes
that cannot meet even one necessary budget/dimension inequality. A suffix
unbounded-knapsack budget bound then prunes an exhaustive nonnegative
multiplicity search through the survivors. No tuple of multiplicities meets
the simultaneous seven gain requirements and budget (`multiset.py`,
`multiset.json`); the sole relaxation is optimistic, so emptiness proves
impossibility. There are also zero surviving multisets at thresholds B+119
individually for B=313 through 318.

The extension down to 274 uses one elementary monotonicity fact, so it
does not require more search. Any deficient matrix T can be raised one
rank by adding a single rank-one map uφ, where u is outside im(T) and φ
is nonzero on ker(T). Here u and φ can each be chosen as pure physical-
index tensors (pure tensors and pure covectors span the full spaces).
Their product is a legal, independent (1,1,1) call of price one. Hence
R(B+1)≥min(R(B)+1,441). Apply this repeatedly backwards from R(319)=437
to get R(B)≤B+118. For B≥274 the 7×7×8 slab plus B−274 distinct scalar
tail cells attains that upper bound. These upper bounds hold also for
limits in the same model by determinantal closedness.

A shorter independent verification of the full 46-budget frontier is
`python3 -B verify_319.py`. It needs only `small_prices.tsv`; it does not
import either search engine. At budget 319, the one-quotient test for rank
438 leaves only (6,6,6), (6,7,5), and its transpose. Add just the quotient
by the larger subspace that extends the anchor's third factor to all nine
dimensions. Conditioned on attaining the first quotient's necessary gain,
a two-coordinate budget DP gives maximum simultaneous second gain **102
versus the 114 required** for (6,6,6), and **53 versus 60** for (6,7,5) and
its transpose. This replaces seven-constraint multiset enumeration in the
upper-bound proof.

At **9³**, the same passage from minimum full-rank budget to a complete
frontier is especially short. The proper-call minimum for full rank is 511;
the scalar rank-extension lemma bounds rank by B+218. A rank-430-cost
8×9×9 slab spans 648 coordinates. Append B−430 singletons in the 81-cell
tail: the maximum is therefore exactly **B+218** for 430≤B≤511. At the
standalone 486 budget the largest proper-model rank is **704/729**.

### Independent small-price provenance

`verify_menu.py` does not use any of the closure engines. On the local pinned
Perminov snapshot, every side-≤9 price with smallest side ≥2 matches its
`ranks.Q` entry except (7,7,9) itself, priced at the independently known
313. Sizes with one dimension equal to one are charged their exact volume
by a matrix-flattening lower bound and the naive algorithm. The script
checks all 165 entries and records the external snapshot hash. In particular
the (4,7,7) and (5,7,7) witnesses are listed as integer ternary; (7,7,8)=274
and (8,9,9)=430 are listed in the rational menu (not the same integer price).
As throughout, the table is a price menu rather than true minimum ranks.

## An actual oblique-versus-coordinate separation under integer prices

Keep the same target and independently charged proper products but switch
to the pinned integer (`Z`) or ternary-integer (`ZT`) leaf-price column.
The proper full-rank minimum remains 320: lower by dominance of the rational
menu, upper by the same two known ternary leaves. At budget **313** the
largest reshuffled rank is **427** in both menus: buy the 278-price 7×7×8
slab and 35 scalars. At threshold 428 the necessary seven-quotient tests
and exact multiplicity enumeration leave 357 shape multisets at this
budget; none can meet the following stronger necessary condition. For
any mixed superspace formed by choosing each of its three factors from
any of the chosen image factors (or the full space), the dimension of
that superspace plus the sum of maximal quotient gains must reach the
threshold. If a box itself supplied a chosen factor, its overlap along
that axis is its entire corresponding factor, not merely the Grassmann
lower bound. Apply this bound to every surviving multiset.

At prices **318 and 319**, the sharp oblique ranks are **434 and 435**.
The maximizing integer construction at 318 uses three calls at prices
150, 45, 123, with shapes (6,7,5), (2,7,4), (6,7,4) respectively. Use
the entire middle index for each. On the first index choose respectively
{0,1,2,3,4,5}, {0,6}, {1,2,3,4,5,6}. On the last index choose respectively
span(e0,...,e4), span(e5,...,e8), and span(e0+e5,...,e3+e8).
For each chosen factor basis matrix X, use the integer map XXᵀ. The three
Kronecker terms are positive semidefinite over the reals and sum to an
integer operator. The seven first-axis coordinate slices have last-axis
ranks (9,9,9,9,9,9,8); the full middle factor gives 7·62=434. One scalar
on the missing e4 direction of the last first-axis slice yields 435.
These ranks also hold over the rationals. A numerical rank proxy is not
used: `integer_frontier.py` checks the nine-dimensional blocks by exact
rational elimination. The calls have ternary leaf prices; the resulting
expanded algorithm is not asserted to have ternary coefficients.

At budget 319 and target rank 435, 1,905 necessary multiset candidates
survive the one-anchor tests and only four survive mixed superspaces. In
three of their boxes the common factor along one axis is all seven;
the others have first-axis sizes (6,2,6) or (6,3,5) after reorientation,
and third-axis sizes (5,4,4). The fourth box is a scalar. The volumes sum
to 435 in each case, so obtaining 435 needs disjoint images. With
coordinate-supported image spaces every pair of first-axis sets must
intersect, because each pair of those sizes sums to more than seven.
The three third-axis coordinate sets must therefore be mutually disjoint,
impossible since 5+4+4>9. **Thus there is a strict, attained advantage
of oblique calls over all coordinate-supported calls**, not merely over a
specific slicing heuristic. This separation is for maximal reshuffled
operator rank at a fixed budget, not for faster complete multiplication,
approximation error or running time. See `integer_certificate.json`.

For the stronger exact row-decoding construction and 58 composition-level
witnesses see [coded-evidence](coded-evidence/README.md). Even allowing
unequal B encodings and arbitrary assignments of their useful widths to
physical rows, the directly row-selected decoder model does not improve the
headline target: `weighted.cpp` exhausts all residual-demand multisets and
positive decrements. The three orientations of 7×7×9 cost 320, 320, and
325, respectively, and 9³ costs 511. This test assumes each job selects a
shared set of whole input rows, uses the whole contracted index, and encodes
only the other axis; it is not a bound for unrestricted output decoding
of arbitrary input transforms.
