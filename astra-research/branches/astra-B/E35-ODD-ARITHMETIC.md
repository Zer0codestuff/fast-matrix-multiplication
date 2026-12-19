# Odd defect completion, exact linear maps and arithmetic

The bilinear rank formulas are E's E35 family. Branch B compiles those identities and gives a new uniform sparse expression for the completion rather than solving a linear system separately for every size.

## Explicit uniform completion

Write N=2d+1, d≥4. Use adapted coordinates numbered 0,…,2d, with last coordinate X=2d, ordinary L=d−1, T=2d−1. For a selected deleted output-column direction, in the opposite factor's physical matrix A the missing X column is filled with f:

```
f[0] = −A[0,0] − A[0,L]
f[i] = −A[i,i] − A[i,L] + A[d,d+i] − A[d+i,d+i],   1 ≤ i < L
f[L] = A[d,T] − sum(A[i,i] for i=0,…,T−1)
f[i] = 0,                                          d ≤ i ≤ 2d.
```

This works in a single-cut or successive one/two/three-cut construction; when the X row is already absent, just omit its zero. The expressions use exactly 6d−6 nonzero coefficients and at most **5d−6 additions per completion**, no nonunit scales. `E35-ODD-EXPLICIT-FILL-CHECKS.json` independently compares it with the original selected-row solver on all three cut lengths at eight sizes (N=9 through 67, selected). Rank changes are the already established E35 pivot counts; the explicit fill does not introduce a different rank claim.

### Why the formula works for all d

Use the normalized odd duality P′=P/(d−2), P′ᵀQ=I, and write A_i for row i after filling. For j<L the upper row of Q at j selects H_j(R)=R_j+R_L+R_X and the lower row subtracts J_j(R)=R_(d+j). At j=L use H_L(R)=R_L+R_X and J_L(R)=R_T−sum(R_i for d≤i<T). The two relevant lower rows of P′ are −(e_d+e_T) at logical vertex 0 and −e_T at vertex L. The upper row is e_j+e_(d+j)+e_T at j<L, and e_L−sum(e_j for j<L)+e_T at L. Thus F_j := Y₂(0,j)+Y₃(0,j) is the corresponding signed X sum, less a_j+b_j = X₃(j,j)−X₀(j,j).

For j<L, cancellation gives exactly F_j = A[j,j]+A[j,L]+f[j]+A[d+j,d+j]−A[d,d+j]. This is zero, including j=0 where the two lower entries coincide. At L one gets F_L = −J_L(A_d) + H_L(A_L−sum(A_i for i<L)). Substituting f[0],…,f[L−1] gives the displayed f[L]. The closing weighted row sum is zero: a_j+b_j have weighted sum zero, and signed X terms have weighted sum zero by the missing raw column construction. Consequently F_D=0 at the extra logical vertex D=d as well. Finally the relevant defect form on logical column D is just A[X,X] in the normalized adapted basis, since eᵀP′=e_Xᵀ and the Q row at D is −(d−2)e_Xᵀ. This vanishes with f[X]=0. These equalities imply the E35 star deletions (with the independently permitted fresh gamma anchor at 2,3).

## Compiler

`compile_E35_odd_steiner.py` realizes prep maps using explicit completion, normalized coordinates, the 15-add directed cube template, and a shared synthetic weight. `optimize_E35_odd_adjoint.py` additionally transfers terminal scalar gauges and tests the alternatives on a factored output adjoint. The exact tensor identity comes from the fixed source formula and exact coordinate/linear substitutions; each concrete choice is also checked with rational dense values against classical multiplication. One unit per addition/subtraction or multiplication by a fixed scalar other than sign; copying and sign flips are free. Bilinear product counts are separate. No wall-time comparison.

For d=16, two cuts, the 32×32×33/14,753 rank seed costs 133,291 literal linears, 121,943 with normalized/deferred Steiner, and 121,303 after the factored adjoint. This is a save of 11,988 linears at unchanged rank, against the same rank identity compiled literally. Each optimized choice has 3,168 exact dense outputs. For d=25, the source 50×51×51/52,152 seed supplies an arithmetic improvement to the 4×4-rank48 × odd-E35 composition independently of the unsuccessful E33/E32 hybrid rank comparison.

## Uniform cubic saving (one, two or three defect cuts)

For each d≥4 with the supported star completions, this construction gives

```
linear ≤ r + 90 C(d,3) + O(d²) = 7r − d(d−1)(d−2) + O(d²) = (53/8)r + O(d²).
```

This is a constructive asymptotic upper bound in the scalar linear-gate model, not an optimality statement. The `O(d²)` is uniform across the three cut lengths. Here is why no hidden cubic preprocessing is used:

* The compatible real directed triangle forms (all three names in `0..d−1`) are precisely the even-source 8-target family in each orientation. Their coefficients and relative signs are unchanged by the odd adapted basis and by the completions, which only change the values in the arc table. The checked 15-edge Steiner tree therefore yields 15 adds per orientation, hence 30 per unordered triple in each map. To verify the tree independently, run `python3 -B e12_cube_steiner.py`; its per-edge differences are cached by `(directed arc, pair of signed colours)`. This secondary table uses O(d²) gates, not one gate per triangle.
* Every triangle involving the extra logical vertex D has only two free ordinary names. These and the edge, boundary, vertex, center and column-defect families have O(d²) terms in total. Once the indexed tables exist, all their recipes have bounded local lengths. Nonunit weights from the real triangles are absent; all scalars on the synthetic part may conservatively be charged inside its O(d²) allowance.
* The tables are O(d²): the adapted P′ and Q have O(d) nonzeros, and applying either to every dimension of the input costs O(d²). Raw missing-column sums and the weighted defect sums each have O(d) sums of length O(d). The coordinates and gamma have O(d²) entries with O(1) updates per entry; row and column sums repeat only once per row/column. The three oblique fills cost ≤3(5d−6) additions altogether. At no point must one emit a dense symbolic solve or a dense per-triangle linear form.
* Transposing the output map adds `r−area_out` to its addition count; charge ≤r. Sign flips and copying remain free. Finally, the odd-cut ranks satisfy `r=16 C(d,3)+O(d²)`, yielding the equivalent displayed asymptotic forms. If a smaller rank seed is discovered, the exact leading argument still applies as long as it retains this indexed real triangle palette.
