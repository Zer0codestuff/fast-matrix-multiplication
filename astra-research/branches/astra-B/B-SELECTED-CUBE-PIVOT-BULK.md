# Nonlocal selected cube-pivot bulk: exact but not a scoped rank frontier

The E43 double-fill geometry is `(2d−k,2d−ℓ,2d+1)` with `S1⊆S0`, |S0|=k and |S1|=ℓ. Both cubic moves can select the pure cubes themselves: A removes the barred cube and B then removes the unbarred one. The A edge correction takes the same B⊗C relation divided by the signed A coefficient −1; the outgoing and incoming Y3 sums plus (k−2) times the direct arc minus twice its reciprocal arc give all its prefix corrections in O(k²). The exact compiler checks all relevant pair rows and all output factors. On wholly S1 oriented triangles with six remaining terms, A/B/C local additions are 3/9/7; combined double-max uniform linears `≤(25/6)r+O(d²)` for the **local** version before replacing its selected bulk. For single/double cuts, outgoing high-only arcs also permit partial signed forest gains and the other compact pure A charts need at most six local add gates, versus the previous eleven.

## Selected bulk decomposition

On (e=(i,j)) inside (S_1) set (a_e=Y_0^A+Y_2^A), (f_e=Y_0^B+Y_2^B), (g_e=Y_1^B+Y_3^B), (x_e=Y_0^C), (y_e=Y_2^C). In A and C the two signed pairs hold on selected incoming columns. In B use vertex potentials `u_i=Y0(1,i), v_i=Y0(i,1), x_i^B=Y3(1,i), y_i^B=Y3(i,1)`; the unbarred and barred B pivots `cube(1,i,j)` enforce (Y_0^B(i,j)=−u_i−v_j) and (Y_3^B(i,j)=−x_i^B−y_j^B). The selected cube-pivot residual block equals

```
tr(A F C0) − tr(A G C1) + five rank-one rebates per directed arc.
```

All matrices on S1 have zero diagonal. The three possible A signals in the rebate are (a_{ij}), (sum_{z≠i,j}a_{jz}), and (sum_{z≠i,j}a_{zi}). At a fixed A signal the residual B/C coefficient matrices have ranks 3, 1, 1. This is obtained by finite tensor expansion, gathering by the fixed directed arc: among the noncyclic monomials at most one signal depends on the third vertex once the proper arc is fixed. The structural orientation sum is invariant under cyclic relabeling; passing from one orientation per cyclic orbit to all ordered distinct triples divides its three positional representatives by 3. Thus the normalized core color matrix is `diag(1,−1)`, reverse orientation pattern zero. Symbolic entries and replay in `B_selected_cube_pivot_bulk.py`, `B-SELECTED-CUBE-PIVOT-BULK.json`. Branch D separately established the same identity by direct coefficient expansion without using our abstract compilation.

Define (p_i=y_i^B-v_i, q_j=x_j^B-u_j) and (z=(m−2)(f_{ij}+q_j)+sum_{h≠i,j}p_h), where (m=ℓ). Then the five rebates are:

```
a_ij (z + Σ_{h≠i,j} g_jh) x_ij
a_ij (z − Σ_{h≠i,j} f_jh) y_ij
a_ij p_i Σ_{h≠i,j} (x_hi+y_hi)
(Σ_{h≠i,j} a_jh) (g_ij+q_j) (x_ij+y_ij)
(Σ_{h≠i,j} a_hi) (f_ij+g_ij) x_ij
```

Field cost ≤ `min(2 R_Q(m,m,m), R_Q(m,m,2m))+5m(m−1)` replacing `12 C(m,3)` products. The rectangular option uses `Bcat=[F G]`, `Cstack=[C0;−C1]`; modular fingerprint evaluation only avoids expanding provably nonzero forms and all alleged zeros are checked exactly in Q. The concrete m12 inner 1,920 is the independently verified Kronecker of Smirnov `(3,3,6)/40` and rational DPS `(4,4,4)/48` from the exact pinned local source. Ordinary m14 uses even LITA 1,586 in each square.

## Trim and fused-color crop

Replace only the barred cube `(2,h,1)` in each full B physical row's pivot chart by `p_h=0`. With G prescribed by the common π and the incoming π(i=1,h) still a pivot, its unshifted factor `q_pi` gives

```
δ p_h=Qbar_h1−q_pi(1,h)+G;
Qbar_h1=q_pi(1,h)−G−q_point,h.
```

The gap equation determines `D_h=Qbar_h1+G−q_gap,h` for h≠3; D3 remains the old special cube. The rest of the triangular solve stands. Actual p_h and all B potential cubes are verified coefficientwise. This restores at most m old products but deletes the third rebate on every arc, saving an additional **m(m−2)** relative to the preceding bulk recipe. The exact native m6 smoke is 3,487→3,463 with 16,941,456 independent equations and three noncommuting blocks, all exact; both m6 counts are intentionally above the old local 3,337, which is why this is a correctness test only.

One may then restrict the original B input by deleting the real lower adapted columns `d+h`, h∈S1, and the dual output rows in C. The precomputed full ghost maps are simply restricted as linear maps. For real selected i,j the raw-coordinate identity `f_ij+g_ij=raw B(i,d+j)` now sets g=−f. The core is one trace `tr(A F (C0+C1))`, the first two rebates combine, the fifth vanishes, and the trimmed third stays zero. The fourth remains, now multiplied by `−f+q`. Thus the crop `(2d−k,2d−ℓ,2d+1−ℓ)` has upper bound `R_E43 + ℓ − 12 C(ℓ,3) + R_Q(ℓ,ℓ,ℓ) + 2ℓ(ℓ−1)`, minus any separately verified side zero factors. Exact m6 archive `14x14x15_m3283_Q_E40-pi-piA-incoming-clean-cube-pivots-selected-bulk-trim-color-crop.txt.gz`, 8,643,600 coefficient equations and three noncommuting blocks all exact. Not claimed globally stronger.

## Finite exact comparisons and evidence

- 22×22×37, r15,291 instead of local 15,577, all 320,696,464 Brent equalities and three noncommuting block trials. Relatively expensive linear tape; no arithmetic or global rank superiority claim.
- 20×20×33, r11,269 instead of local 11,329, all 174,240,000 Brent equalities and three block trials. This uses the shared-left rectangular version.
- E45 matched adaptive closure at cap64 (`B-SELECTED-BULK-ADAPTIVE-cap64.json`): **no** global improvements among 45,760 shapes; on 22×22×37, adaptive reference 9,302. Stronger matched E48/E49 test logged separately. Relative wins are relative only to the same E43 native topology.
- `B-ODD-ARITHMETIC-MATCHED-cap80-b4.json.gz` is a different experiment: new balanced/compact fixed-rank palette compiler in the same arithmetic grammar saves in 87/88,560 shapes before any norm/runtimes comparison. Largest listed normalized saving 4,384 (physical factor 16), e.g. 232×268×308 direct scalar arithmetic 27,280,608→27,210,464 with exact witness-tree replay.
- Independent common factor group scan at m6 after cube pivots found full pair matrices in every nontrivial exact common-factor group: A/B/C 170/36/203 respectively, all full mod65521, hence over Q. Not a general barrier for more global regrouping.

Reproduce the double-cut recipe with `compile_E39_AB_double.py --uniform-cuts n K0 K1 --clean --fast --pi --pi-A=incoming --cubic --second-cubic --compact-A-cubic --cube-pivots --bulk-selected --archive` and optional `--bulk-inner-rect`, `--bulk-trim`, `--bulk-color-crop`. Keep exact `.verify.log` files beside the archives. Nothing is published or transferred off the Mac.
