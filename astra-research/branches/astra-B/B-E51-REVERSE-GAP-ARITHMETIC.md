# E51 reverse-gap chart, cheaper arithmetic, and one additional Γ product drop

## Scope

Use the single E35 defect on axis0, then choose any `3∈K⊆{3,…,d−2}` of size k (`d≥5`). The geometry is `(2d−k,2d+1,2d+1)`. The preceding E51 portfolio from branch E gives `Rodd−2d²−6d−k(8d+k)−2 C(k,3)`, all over Q. That source uses the real outgoing `edge(h,i),slot0` zero and its identical A `column(h,i),slot4` consequence, incoming π for eligible exterior i, reverse π(h,1), and the unchanged selected C proof. This branch supplies a direct streamed arithmetic translation and an additional Γ duplicate.

## Exact reverse-gap chart

Let `L=d−1, t=d−2` and use full A physical row coordinates. Define raw increments `P_hj,Q_hj` from the upper/lower column action on deleted physical row h, relative increments `Pbar_hj=P_hj−P_hh`, `Qbar_hj=Q_hj−Q_hh`, and `D_h=P_hh−Q_hh`. Put `G=3δΓ`. Listed q signals are original sheared A factors (before hidden-row increment). z_hi is outgoing edge(h,i),slot0; πin/out below are the A π slots4/11. Then:

```
D_h = q_pi(1,h) − q_pi(h,1) + z_h1,
Pbar_h0 = −G − q_cube(2,h,0),
Pbar_hi = q_pi(i,h) − D_h − G  for external nonzero i, except (h,i)=(3,2),
Pbar_32 = −D_3 − G,
Pbar_hj = −G − q_cube(1,h,j) − Pbar_j1  for h, j selected and distinct,
Qbar_hi = Pbar_hi + D_h − D_i + z_hi  for all i!=h, D_i=0 outside K,
P_hh = q_column(h,0,slot2) − Pbar_h0,
x_h = P_hh − G − q_cube(1,h,Dsynthetic) + (Σ_h D_h)/(2t).
```

The diagonal bars are zero. Derivations: outgoing edge δ is `D_h+Pbar_hi−Qbar_hi−D_i`; incoming π δ is `−D_h−Pbar_hi−G`; outgoing reverse π δ is `D_h−Qbar_h1−G`; unbarred cube is the ordinary cycle of Y0, with δ `G+Pbar_hi+[Pbar_i1 when selected]`; G from raw anchor is `Q33−P32`. The synthetic cube derivative is `G−P_hh+x_h−ΣD/(2t)`. The column derivative is `−P_h0`. Physical reconstruction is old E40 O(kd), with `u_i=Pbar_hi−Pbar_hL, u_L=P_hh+Pbar_hL−x_h, v_i=D_h+Pbar_hi−Qbar_hi` and last lower coordinate `D_h+Pbar_hL−Qbar_hL+Σ_(i<L)v_i`, plus x_h. `compile_E51_arithmetic.py` checks this against independent exact elimination on every affected real scalar coefficient. A high balance must be exploited **after** this all-direction fill, not imposed on the unrestricted A ghost DAG.

## Uniform extra −1 for Γ

Keep the original Γ anchor (2,3). On (2,0),
```
π_A(2,0)=X1(2,0)+X2(0,2)+X3(0,0)+X0(2,2)−3Γ.
```
None of the four raw terms varies on the selected hidden rows, so its derivative is `−G` exactly, whereas on the old unbarred cube(1,2,L) the three Y0 terms each vary by `δΓ` (all row labels unselected). Thus replacing the old single-cube pivot by the (2,0) A π equation sets `G=q_pi(2,0)` and leaves every other chart equation intact. Both π slots4/11 are identical and outside the previous masks: old source gamma omissions are on (2,3), E35 row0 edge cohorts are outgoing from 0, C shear masks incoming selected, and pure cubic identities touch only selected labels. At most one old cube is restored, two products vanish; **one more product saved uniformly**.

## Arithmetic

For mixed triples, A outgoing high-only signed pair forest saves 1,3 with one/two selected tails. C incoming double pairs save 3,5 with one/two selected heads. On wholly selected triples, pivot the barred A cube: its simple directed Y3 cycle makes all edge patch aggregations O(k²), and high-pair balance gives a compact A forest of at most 5 local additions. C drops that cube from its balanced cube graph, costing 8 local additions. B needs only seven raw targets: the exact signed one-arc-difference Steiner optimization of `B-STEINER-ONE-CUBE-OMITTED.json` gives 13 local gates for each phase, versus 14 by deleting the leaf of the 15-gate tree. This is optimal only in its stated local grammar. Count upper bound with these choices:

```
linear ≤ r + 90 C(d,3) − 38 C(k,3)
           − 2[4 k C(d−k,2) + 8 C(k,2)(d−k)] + O(d²).
```

At k=d−4, this is `(33/7)r+O(d²)` for the E51 construction, not a practical comparison against classical computation. All per-arc differences and row prefix sums are global O(d²) precomputations. B/C alternate DAGs are coefficientwise matched; the compiler's complete emitted circuit has exact dense replay. A locally shorter B DAG can have a small different total after adjoint coefficient factorization, so a cost-aware implementation retains both options (at k3 the seven-target fixture measured two gates worse, despite its uniform local bound).

Concrete n33 k3: reference 14,936 / 119,850 linears; same rank new 118,087; plus Γ swap **14,935 / 118,076**. Each archive tested all 997,359,561 Brent coefficient equalities and three independent noncommuting blocks. k12 portfolio with seven-target plan: 13,211 / 101,377, exact dense. Matched E45-cap64 reference includes E51 already: 547 of 45,760 shapes improve for one-product Γ increment, including 85 native, 568 saved in aggregate. Target 52×62×62: 86,723→86,716. `B-E51-PI-GAMMA-CLOSURE-cap64.json` gives full restricted source list and witnesses.

Exact coefficient envelope, which is not an observed numerical accuracy assertion: for any output x, sum `|weight| l1(A) l1(B) |C_x|`; both factor gauge and gcd normalization cancel. Comparing the reference with Γ swap, maximum decreases about **25.35%**, median 17.60%, mean 21.66%. Every per-output value is in `B-E51-EXACT-COEFFICIENT-GROWTH.json`; no timing or finite-precision error measurement was used.

## Separate two-axis ordinary inner crop (negative against E43)

`compile_E51_combined_cuts.py` starts from Γ-E51, restricts A's inner physical lower columns `d+j`, j∈S_B⊆K, and uses the full B hidden ordinary rows. After crop, selected hidden A rows could retain nonzero `−(a_j+b_j)` in those columns. For each `j∈S_B`, replace the reverse π(j,1) with virtual pivot `a_j+b_j=0`, whose derivative is `−D_j`. This restores at most two old products per j and forces both actual incoming A sign pairs identically zero after projecting the observable columns. Complete B with unbarred selected-pair and synthetic anchor2, exterior-zero arc anchor L, and old barred anchor1; these avoid A product-pivot collisions. Complete both pure cubic moves. Uniformly accounted side cohorts: ℓ(2d−k−1) edge, ℓ(2d−k) column, 2ℓ boundary; the current exact fixtures have exactly these additional cohorts. Total construction bound `R_E51-pi − ℓ(7d−3k−1) − 2C(ℓ,3)` at `(2d−k,2d+1−ℓ,2d+1)`.

This explicit chart is dominated by E43 with second cut ℓ−1 on the identical shape: rank difference `2d²−dk−3d+4k+ℓ+1>0` (substitute `d=k+4+z`, `k=ℓ+x`, `ℓ=1+y`, all nonnegative). This compares certified construction bounds, not a lower bound over alternative gauges. Exact fixtures 17×19×21/4,091, 29×30×33/14,627, 20×21×33/11,870 all have independently verified Brent files. No frontier claim and no publication.

## Two-exterior extension (same formula, two more possible cuts)

Allow arbitrary `3∈K⊆{1,…,d−2}`. Keep the two real exterior anchors 0 and L, move only A's raw Γ anchor to `(L,3)`, and use the actual Γ pivot π(L,0). The C and B raw anchors are unchanged. Obtain each D from paired incoming π(0,h), using **slot11** because slot4 was already killed by E35, and reverse π(h,0) via slots4/11. One has `D_h=qπ(0,h)−qπ(h,0)+z_h0`. On every other exterior i, use incoming π(i,h) except when (h,i)=(3,L), whose bar is `−D3−G` from the Γ equation. Use anchor0 for all selected-pair and synthetic unbarred cubes. The same directed affine row solve then holds with bar recursions using `Pbar_j0` instead of `Pbar_j1`. Outgoing high and its duplicate column pivots are unchanged. The virtual fixed incoming-0 slot is already masked, and no counting assumes it is a second new zero. There are exactly `k(2d+1)` pivots and `k(2d−k−1)` extra algebraic twins; C zero count unchanged because the **relocated** A γ slots no longer overlap any chosen-to-chosen C mask. Consequently precisely the same Γ-improved bound applies while k≤d−2, instead of d−4.

Exact d5 k3: 7×11×11/701. Exact d16 k14: 18×33×33/12,614 at 96,256 linears, 462 pivots. These new endpoint geometries do not beat the matched E45 cap64 closure: 0/45,760; at 18×33×33 existing reference rank 10,289. `B-E51-TWO-EXTERIOR-CLOSURE-cap64.json` and the independent archive logs beside both fixtures. This is a geometric extension and verified witness, not a rank-frontier claim. A denied extension through the singular last real vertex L must be treated separately; C loses the paired-column identity at L itself under that crop, while ordinary columns can still remain balanced.

Extra verification on the original Γ improvement: d23 k3, 43×47×47/40,793 and 307,509 linears, compared with prior E51 40,794 and 311,671. Main Γ closure with matched E48 first stage plus E45/E49 fixedpoint afterward: 544/45,760 shapes, 83 native, 564 aggregate savings; identical replay guards for both sides. Branch D independently row-reduced the Γ pivot change for d=5,7,10,16 including nonprefix cut sets and literal equality of the two factors. `B-E51-GAMMA-AFFINE-COHORTS-n33-k3.json` is a distinct Γ-gauge cohort check across 144 legal (i,j) paths, not a proof of absolute rank optimum. The default π(2,0) is exact minimum raw factor coefficient norm among these paths (norm 12, next entries norm 14).
