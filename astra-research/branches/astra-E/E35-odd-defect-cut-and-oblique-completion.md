# E35: odd LITA's defect yields two exact rectangular families

Let `r_odd(2d+1)=(8d³+54d²+76d+9)/3`, d≥4, justified for every d by E34. All ranks below are exact rational upper bounds. Native adapted coordinates are the 2d ordinary coordinates plus one defect coordinate X. We obtain

- `(2d, 2d+1, 2d+1)`: rank at most `r_odd − 2d(d+2) − 1`.
- `(2d, 2d, 2d+1)`: rank at most `r_odd − 4d(d+1) − 3d − 1`.

These are new cuts/oblique completions, not just relaxing the odd-source guard. Complete certificates and comparisons below. The constructive proof is independent of the sampled search that found the pivot pattern.

## Why the defect cuts save quadratically

The odd source's extra physical upper coordinate is index d. In its construction the row weight vector e has entries 1 except at this coordinate, where w=2−d=−t. In the adapted changes of basis P,Q, `P^T Q=tI`, and `Pᵀe=t·e_X`. Indeed even P sends the all-ones vector to only its last colour-0 coordinate; appending the weighted extra row cancels this coordinate, leaving exactly t in the defect slot. Any source column-defect form is `e` times a column linear form, hence entirely supported on the adapted row X. Removing X along the A-row dimension deletes exactly the targeted 2d(d+1) column-correction tags where A carries the defect (slots 0 and 3 of each ordered off-diagonal vertex pair). No row completion on the opposite factor can spoil these zeros.

On the C side, an upstream coefficient matrix supported on physical column d becomes supported only on adapted column X: `Qᵀe_d` has entries zero except X because `P e_X=−e_d` and `PᵀQ=tI`. Two orthogonal tag families of size d each have that property. They are boundary slot18 at i, with C proportional to `Y₀(i,D)+Y₂(i,D)=X₀(i,D)+X₂(i,D)` and D=d the extra logical vertex; and column-correction slot1 on (D,j), carried by the raw left defect at D. The two d families are not among the targeted A-row zeros. Thus the literal one-cut projection already gives `r_odd−2d(d+2)`.

## Completion replacing those 2d column zeros with 2d+1

Keep A's removed X row zero and fill C's unused X column by arbitrary linear forms in the retained C inputs. For each target factor, let λ denote its coefficient row on C's unused column. The base determinant condition is easiest in the unadapted coefficient coordinates: test a source factor on a matrix `u·eᵀ`. This gives the raw coefficient λ up to multiplication by the invertible adapted P matrix. Write upper and lower raw row entries of u as A_i,B_i, where B_D=0, set s_i=A_i+B_i for i<D and T=(∑_{i<D}s_i)/w. In this evaluation `X_b(i,j)=(-1)^column_colour · (A_i or B_i)` for every j including D, even the completed absent lower column, since the signed row sum of e is w. Thus gamma=0, ordinary `a_j=−A_j`, `b_j=−B_j`, and `a_D=(T−A_D)/2`, `b_D=(T+A_D)/2`.

Choose these C factors as the pivots:

1. `d−2` edge `(0,j)` slot1 terms, j=1,…,d−2; their C forms are `−Y₂(0,j)−Y₃(0,j)`, with λ proportional to s_j.
2. Edge `(0,1)` slot2, with C form `Y₁(0,1)+Y₃(0,1)`, λ proportional to s_0.
3. Boundary vertex-0 slot16, with C form proportional to `−Y₂(0,D)−Y₃(0,D)`, λ proportional to T.
4. Colour-0 cube `(0,1,D)`, with λ proportional to `(A_D+T)/2`.

These d+1 forms are independent: s_0,…,s_(d−2) are disjoint row sums, T includes the remaining s_(d−1) with nonzero coefficient, and A_D is a new row coordinate. Therefore the exact linear completion that kills all selected factors exists for every d≥4. The corresponding column-correction slot5 terms on `(0,j)` for j=1,…,d−2 and j=D are automatically zero (same C forms up to factors). Finally, edge `(0,d−1)` slot4 is zero as well: its C form is `Y₂(0,d−1)+Y₃(0,d−1)+Y₂(0,0)+gamma`. The weighted row sum of `Y₂+Y₃` is zero by closing, all intermediate j and D were killed, and `Y₃(0,0)=gamma`. This leaves exactly the stated targeted `d+1+(d−1)+1=2d+1` additional zeros, disjoint from the A-row count.

## Two consecutive cuts

Rotate that completion to cut X from B's row and fill A's X column. A's row X is already absent, so impose the independent d constraints excluding the cube. Indeed in the raw λ test absence of A's X row means `eᵀu=w(T+A_D)=0`; only the last coordinate in the previous independent list is lost. Count 4d(d+1) distinct column-correction tags from two removed rows. In the first completion's `2d+1` tags, `d−1` are already among those killed by the second removed row (they carry the defect in B); the second completion's `2d` tags are distinct from these structural row drops (they carry the defect in C where appropriate). Of their remaining tags the two completions overlap at just edge `(0,1)` slot1. So the extra count is `(d+2)+2d−1=3d+1`. The previously completed C factor is unchanged by the second axis action.

## Exact witnesses and scope

- Direct one-cut d16 `(32,33,33)/15,363`, and oblique one-cut **15,362**: full exact 1,214,383,104 Brent equations zero; three block trials; completion in `32x33x33_m15362_Q_odd_LITA_defect_completion.txt.gz`.
- Two-cut d16 **(32,32,33)/14,802**: full exact 1,141,899,264 equations zero; three block trials; SHA `704c21942a282c2cb649792e40c723623d4f5b01ab162e4953adbb54b0da27d9`. Same format prior scoped cap64 closure 15,204, saving 402. The one-cut format prior 15,939, saving 577. These are comparison scopes, not record claims.
- Defect-only d16 with one cut has all three pair maps independent (3-mark quotient 1,927× full rank modulo 65,521 and exact orbit-normalized rows), so no further single-leg dependency before moving to the oblique family.

`E35_odd_successive_defect_completions.py` builds and verifies the selected coefficient systems, and exports native sparse FMMQ1 witnesses. `E35_odd_LITA_defect_crop.py` produces the direct cases and the Boolean counts by raw source family. `E35-first-shapes-pre-E35-QZ-closure-cap64.json` gives the named baseline.

## Improved star completions and independent gamma

A stronger target set keeps a whole column-defect cohort and sets the vertex form `ell0=Y₂(0,0)+gamma` to zero, instead of killing the cube. Use edge `(0,j)` slot1 for j=1,…,d−2 and boundary `(0,)` slot16 as before. On the unused-column test `u·eᵀ`, `ell0` has λ=s_0 and the C defect on logical column D has λ proportional to `w(T+A_D)`, so the d+1 pivot λ rows remain independent. The C defect on D is the common C factor on d products (column `(D,j)`, slot1). `ell0=0` kills two vertex-0 products, and lets each killed edge form `F_j=Y₂(0,j)+Y₃(0,j)` now also kill the shifted edge slot4 `F_j+ell0`. Each j thus kills edge slots1 and4 and its column correction slot5. Since `Y₃(0,0)=gamma`, we have `F_0=ell0=0`; weighted row closure then gives `F_(d−1)=0` as well. Boundary slot16 sets `F_D=0` and also kills the corresponding column slot5. Targets total `d+2+3(d−1)+2=4d+1`, apart from collisions with the six old gamma-zero tags addressed below.

For two cuts, after A's row X is missing the d pivots other than the C defect are independent as before. The same star kills `3d+1` terms on the rotated leg (without needing a new C defect constraint); duplicates with the first cut lie only in the d column correction tags whose defect is structurally killed by B's row cut. All other edge/vertex/boundary slots differ by cyclic rotation. Thus the intended extra count is `(4d+1)−d+(3d+1)=6d+2`. If all three cuts are taken, all column-correction tags are structural; each rotated star contributes `2d+1` edge/vertex/boundary tags and these are disjoint, giving `6d+3` extra (this square upper bound remains worse than even LITA by `2d−4`).

With pinned gamma `(0,1)` one edge-slot4 tag per new completion was already zero in another phase, so one must not double count it. The source identity in fact permits **independent arbitrary gamma shifts in all three modes**. Exact certificate `E34-extended-odd-LITA-orbit-samples-d11-33-formal-gamma.json`: add an independent formal extra coordinate in each input to gamma; 23 distinct d values, 101,197 orbital coefficient rows each, zero violations with the enlarged variables. Degree ≤22 for rows containing a gamma coordinate on the same polynomial grid used by E34. Explanation: any Y's gamma coefficient is `(+,−,−,+)G`, and a weighted row/column sum changes by `±2G` since sum weights=2. Defects, q, and all column-correction forms are unchanged. In the center the forms h,u,v,x,y,z,w,plus,minus are unaffected, while p0,p1 get `∓3G`, p2 zero; the final center scalar thus gives degree ≤5 on a gamma coefficient. Boundary heptad affected factors have gamma coefficients ±3G before the one weight, and the other factors are degree ≤8 (total ≤21 plus 1 for the one vertex orbit). The boundary cubes have degree ≤6 in a gamma-containing factor, the triangle terms ≤5, edge terms only parameter pi changes (degree 4), and vertex changes are only k0,k3 by 3tG (degree 5). Including the at-most-three-label orbit normalization leaves the maximal degree ≤22. Non-gamma rows are exactly E34. This proves independence of each substituted gamma coefficient as a fully trilinear identity, not merely for shared numerical choices.

Choose gamma based on `(2,3)` in each input and perform the completions on star 0, as above. The original six absent terms now belong to edge `(2,3)` and cannot overlap the new star targets. Therefore uniformly for d≥4:

- `(2d,2d+1,2d+1)`: rank at most `r_odd−2d(d+1)−4d−1`.
- `(2d,2d,2d+1)`: rank at most `r_odd−4d(d+1)−6d−2`.

These supersede the smaller savings above. D33 two-cut rank **14,753** (SHA `2eb7f2511ea310fe86c4352f8bce353c0a76b574b0fbee70bcae66c8966002d9`), D47 two-cut rank **40,205** (SHA `c802062a36e8eb1f56347c32ab3abeb58856f5989d1169053b17b4b09b4cff10`). Source count, selected rows, and exact artifacts exported by `E35_odd_successive_defect_completions.py N 01 vertex fresh-gamma`.
