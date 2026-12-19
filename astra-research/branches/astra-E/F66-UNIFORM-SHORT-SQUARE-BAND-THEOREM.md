# Uniform rank-one star masks in the short×short leg of strong E35

Over Q fix d≥5. Take the E35 strong two-consecutive-defect construction with first two paired dimensions 2d, long dimension 2d+1, fresh gamma anchor (2,3) on each input and defect fill star at 0. Its source count is

`R₂(d)=Rodd(2d+1)−4d(d+1)−6d−2`.

Cyclically orient the leaf as `(2d+1,2d,2d)` so its short×short B leg is the original A. A rectangular band of k B rows and w B columns is prescribed zero, with `1≤k≤d−4`. The following are exact constructive upper bounds on the **masked leaf** (not the full matrix multiplication rank of that shape):

- If `k≤w≤d−1`, delete at least `k(3w−1)` source products.
- If `d≤w≤2d`, delete at least `k(3d+1)` source products. If `w≥d+1` choose a row set including the anchor h=3, and delete one more.
- If `w<k`, the first statement applies to any w of the k masked rows, obtaining `w(3w−1)` deletions; remaining zero rows do not invalidate that algorithm.

## Why

Write `L=d−1` and let `e_j` denote real adapted standard coordinates. Choose k star labels h from `{3,…,d−2}`, including 3 when desired. These independent row rays are `r_h=e_d−e_(d+h)`. The E35 strong A-factor cohort at each h has the following exact supports in adapted coordinates; a line `r_h⊗V` means coefficient vectors supported within that row ray and column subspace:

| tag cohort | B coefficient support | amount |
|---|---|---:|
| edge(h,j), slots 0 and 3; column(h,j), slot 4; real j≠h,L | `r_h ⊗ span(e_(d+j),e_(d+h))` | 3 per j |
| same real j=L | `r_h ⊗ span(e_d,…,e_(2d−1))` | 3 |
| vert(h), slots 1 and 3 | `r_h ⊗ span(e_(d+h))` | 2 |
| boundary(h), slot 15; column(h,D), slot 4 | `r_h ⊗ span(e_d,…,e_(2d−1))` | 2 |
| only h=3: tri(0,2,3), barred slot1 | `r_3 ⊗` one column ray | 1 |

The `F66_uniform_short_square_band_proof.py` symbolic chart specializes the earlier reviewed E37/E38 adapted coefficient formulas to no row cut and checks exactly that every coefficient outside each support is zero and the two row coefficients are opposites. It enumerates the cohort h=3 and generic h, j=0,1,2,3,L and two ordinary labels (one equal to each distinguished regular vertex and one different). Physical row/column orbit labels allow a further two free generic labels; any equality pattern absent at a small integer d is omitted. All **14,580 coefficient rows** pass over Q(m), `m=d−5`, no integer pole. These are precisely the already identified distinct A-only E38 cohorts; all listed deletions are disjoint from E35's counted original losses and from each other across selected star rows.

For `w≤d−1`, pick w real labels distinct from L and containing the chosen h labels. Use their lower coordinates for the column subspace. Every h provides `3(w−1)+2` dead products. For `w≥d`, choose the whole d-dimensional lower column subspace, giving `3(d−1)+2+2=3d+1` per h. The additional bar-triangle ray can be included if there is at least one more masked column. Using any GL mapping the independent row rays to the stipulated k masked rows, and moving the chosen column subspace into the stipulated w columns by the dual basis choice, preserves the complete matrix product identity before imposing the band. This gives exact masked correctness over Q. The diagram does not require the physical mask to be adjacent columns. No claim is made about maximal number of deletions for a different source or a general masked rank lower bound.

At d=11,w=10 the bound is 29 per row; the independently verified physical two-row instance attains 58. The separate wider-mask numeric certificates use a different equivalent local gauge/source and obtain 43 and 79 for `w=20,k=1,2` respectively; they are stronger in that fixture than the conservative uniform 35 and 69. The one-row numeric maxima are certified only for separable changes of basis of that fixed source. See F52/F57/F59 and F65 archives for the exact physical examples.
