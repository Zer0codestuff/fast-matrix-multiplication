# One more E20 cut by completing a free boundary column

Let (d\ge13), (m=d-6), (N=2d), and (R=(N^3+9N^2+17N+12)/3). On the native E20 orientation ((N-5,N,N-1)) with (R-48d-4) products, set the physical A row ((0,0)) identically zero. Its complementary C column is free in the trace and may be filled by *any* linear function of the retained C entries. This yields product format ((N-6,N,N-1)).

The verified fill (all 44 coefficient orbits are in E20-BOUNDARY-COMPLETION-QM.json) has the following exact effects:

* (59+8m) distinct source products have a zero factor. There are 67 vanishing orbits and 7,844 exact coefficient checks.
* In (12+4m) disjoint surviving pairs, both the A and completed C factors are proportional. Each pair combines into one product by summing weighted B forms. There are 16 distinct pair orbits and 3,382 exact proportionality checks; the computed ratios in the orbit gauge are all ±1. The proof checks orbit sizes and disjointness. No poles occur in the proof for integer (m\ge7).

The resulting rank upper bound is
```
r = R − 60d − 3     (format (2d−6,2d,2d−1), d≥13).
```
It saves (12d-1) compared with E20 before trimming and **(3d-14)** relative to the prior C27 mixed formula for the same shape. This is a fixed-scope comparison, not a rank lower bound or an exponent change.

## Constructive uniform linear cost

A scalar sign or alias is free; count a rational nonunit scale or add/sub once. The fill has 37 fixed and 7 ordinary coefficient orbits; exactly 11 fixed and 2 ordinary ones need nonunit scales. Every one of its (11+2m) output rows is nonempty. Thus naive sparse realization costs at most
```
(37+7m) − (11+2m) + (11+2m) = 37+7m = 7d−5.
```
The unchanged coordinates are aliases. The transposed fill adds at most (N-1=2d-1) more additions by live-DAG transposition.

Keep the old E20 batch linear combinations. Feed zero to the old output slot of every deleted term and every merged-away second term. If pair (i,j) has (A_j=aA_i), (C'_j=cC'_i) after restriction, replace B slot (i) by (B_i+(w_j/w_i)acB_j), preserving its old product weight. This costs at most two new linear gates per pair, even without appealing to sign cancellation in a particular compiler gauge. The old weighted E20 output adjoint then composes with the transposed fill. With the uniform E20 budget, this proves:
```
ℓ ≤ 7r − d³ + 42d² + 897d − 78.
```
This is an exact count bound over Q, asymptotically (53/8)r+O(d²), not a runtime prediction. The fill denominators are supported on (2(d-2)), already allowed by E20's localization; the verified signs in the source orbit gauge introduce no new allowed-prime restrictions.

## Reproduction on the Mac

1. E20 circuit proof remains in E20-SUB-SEVEN-CIRCUIT.md. The completion was discovered by preserving old zero/merger constraints and selecting more terms on the remaining completion degrees of freedom. Exact numerical reconstruction: `python3 -B complete_fmm_crop.py 19 0 1 1 --structure=E20-COMPLETION-STRUCTURE-d19.json --fill-map=CROP-COMPLETION-E20-d19-COORDINATES.json --catalog=32x38x37_m21699_Q_E20_boundary_completion.txt.gz`.
2. Run `SYMPY_GROUND_TYPES=flint ../../../.local/env/bin/python -B certify_e20_boundary_completion.py`. It reads the pinned E20 Q(m) source oracle, expands the proposed fill by equality orbits, and verifies all zero and proportionality identities symbolically; there is no interpolation assumption. Concrete d19 coordinates propose the formulas; the residual proof is over Q(m).
3. `./verify_ref.run 32x38x37_m21699_Q_E20_boundary_completion.txt.gz` independently checks 2,024,280,064 integer-cleared coefficient equations, zero violations, and three noncommutative block trials. Uncompressed SHA-256 `ba8a63951be9abf435141ece8914ad6d1ad4fa5effbe3e0282e77bd83885fe4d`.
4. The fully compiled d19 circuit has 21,699 products and 163,945 linears; the same concrete constructor at d=13,14,24,27,33 gives respectively 7,255/58,250, 8,989/71,179, 42,609/313,285, 59,923/435,557, and 107,295/766,960. Each independently checks two dense rational multiplications. Detailed arithmetic is in CROP-COMPLETION-E20-d*.json.

All artifacts are local. Nothing was uploaded or published.

## Combining E's subsequent extra pair kernels

E proves two more sparse, compatible B-factor eliminations over Q(m). In the proof gauge the original product weights are included in A, but the implementation can keep them in the old output adjoint. Inverting the pivot block on boundary(f1,8) and boundary(f1,11) gives 30 fixed and 10 one-vertex updates, with only coefficients ±1. Of these, the two updates involving both pivots use ±(P₀+P₁), precomputed once. Additional arithmetic: at most **10m+31 adds, zero scales**. The combined uniform bound is
```
r = R−60d−5,        ℓ ≤ 7r−d³+42d²+907d−93.
```
The exact ledger is B60-E-SPARSE-UNIFORM-COST.json, replay audit_B60_E_sparse_cost.py. The d19 concrete witness costs 21,697 products and 164,092 linears.

For the four d19 pair pivots, a literal compiler used 194,302 linears, retaining all 21,695 products. The same weighted terms now evaluate in **166,732 linears**: extend the existing 15-gate template through both dense cubic updates (572 directed cubes in each phase), then factor the remaining updates through reused signals on the existing DAG. An offset may pass through a unique-consumer add gate unchanged into either of its children, or through a scale after dividing the offset by that scalar. Greedy shared-key cover picks one compatible descent for each changed root and recomputes only that path. This final step reduced 14,013 B and 7,556 C leftover form updates to 693 and 519 shared shifted signals, respectively. All three costs implement the same weighted tensor terms (uncompressed SHA-256 `33d7414654ededcf119538cd0c5061c51cdb9a0a71f557ca2021be37fbd70e8f`) and each passed 3,552 exact dense output checks. Files B60-E-PAIR-COMPILED-d19-cumulative4-lift-fold.json and compile_e20_b60_pair_pivots.py. This four-pivot ledger is concrete, not yet a full uniform quantitative constant.

All five native improvements over the independent cap64 rank closure were extracted and checked directly: **41,341,004,480 coefficient equations**, zero violations, fifteen noncommutative block trials. E20-BOUNDARY-COMPLETION-ALL-COEFFICIENTS.jsonl and E20-BOUNDARY-COMPLETION-RANK-CLOSURE-64.json. The same source scope and cap128 give 33 improvements (5 native, 28 derived), summing to 1,474 products. The B60 d19 witness was a convenient complete check but does not itself beat the cap64 rank closure. The b=1 physical arithmetic experiment and the rank closure are distinct comparisons.

### Uniform rank-four composition and arithmetic

E's four compatible Q(m) dependencies give (r=R-60d-7) on the same shape. Their source is E20-B1-symbolic-compatibility.json in branch E, with the three B pivots and the one C pivot specified explicitly. The exact arithmetic check in audit_B60_E_dense_uniform_cost.py gives
```
ℓ ≤ 7r − d³ + 42d² + 1054d − 146,
```
using the ordinary-layout direct maps and the deferred synthetic weight. The conventional unweighted-transpose method, with old product weights paid beforehand, instead gives (7r-d^3+46d^2+1034d-176). Both retain the (53r/8+O(d^2)) leading term.

1. For all-ordinary triangles and cubes the two dense pivots act by the raw colour shift ((+,-,-,+)P/3), independently of the vertex names and triangle direction. A single beta table per leg with (m) adjusted columns implements the shift before the fused raw Y computation; the five two-colour arc values in the Steiner template stay unchanged. Thus the original 15 per-cycle gates still suffice, including for the originally affected twisted terms. The four raw row and four column aggregates are restored by indexed corrections of magnitude ((m-1)P/3).
2. On ordinary–ordinary edges the only changed slots are the ones generated using (pi,t_0,t_3). A fixed adjustment to (g_pi) and two indexed Hoffset corrections per leg supply their exact remaining changes. Mode B has residual shifts ((-2/3,4/3)P) for the corresponding Hoffsets and C has ((7/3,7/3)P). No per-edge extra gate is needed for either dense relation.
3. For each degree-2 triangle with a fixed anchor, its one ordinary–ordinary arc has already gained the appropriate beta shift. Assign the remaining pivot offset to one of the two arcs touching its fixed anchor. To prove sharing, distinguish candidate tables by fixed anchor, direction, colour, old E20/C pivot-shift coefficients, and the new vector of exact multipliers; they still depend on only one ordinary endpoint. A finite bipartite vertex cover verifies that 28 such tables suffice per phase for all 56 residual orbits. For a degree-1 triangle, the fixed–fixed arc can be shifted before any ordinary choices; 188 fixed tables in B and 48 in C cover the 291 and 96 relevant orbits. All other low-degree changes are charged directly, and the finitely many distinct pivot combinations are prepared before use. This leaves an explicit **165m+849** overhead.
4. The naive E20 budget is (7r_0-d^3+46d^2+780d-23). B60's fill, B merges and transpose dimension change add at most (5d-29) to this unoptimized budget. Save another four reverse additions for the four final pivots. For deferred weights, synthetic degree-1 triangles now use their fixed–fixed arc, and degree-2 ones use the same adjusted ordinary Y count and at most four new tables indexed by one ordinary vertex. Old dedicated synthetic triangle sums still have three arc inputs; route the weight to the arc frontier before combining with any other contributions. Count at most (4m+72) **additional** synthetic frontier scales, preserving the old credit (4d^2-16d+18) otherwise. Together these exact ledgers give the two displayed bounds. No local linear count is claimed to be a global optimum.

### Tighter four-pivot compiler by exact physical shifts

The dense updates have a simpler uniform implementation. In a direct factor map (F=(f_i)), write the desired pivot coefficients as
[
  alpha_i=f_i(x)+ho_i.
]
The symbolic support-constrained solver in certify_B60_physical_shift.py verifies this decomposition on 1,232 B and 1,231 C term orbits, with **no** residual of degree 2 or 3. B's (x) uses 38 fixed and three one-index input orbits; C's (x) uses 20 fixed coordinates. See B60-E-PHYSICAL-SHIFT-QM.json. This proof uses Q(m) residuals, not interpolation or dense numerical tests.

* B: shift the old physical input by (xP_0), computing the original dense pivot (P_0) in 18 linears. The two sparse pivots evaluate to zero on (x), so use their existing values from the shifted B map. Fold 39 residual one-vertex triangle orbits into their fixed–fixed edges. This side takes at most (7m+299) additional linears.
* C: compute the augmented direct map (v,z\mapsto Fv+ho z) with one formal coordinate (z). Its adjoint produces the ordinary output (u) and a residual accumulator (h) together, retaining the deferred synthetic weight. Finalize by (u+P^mathsf{T}(langle x,uangle+h)). This holds even when (I+xP) is singular. The 38 residual one-vertex triangle orbits use fixed–fixed edge tables; there are only 73 extra synthetic stops. This side needs at most (21m+425) additional linears.

Thus the four pivots have combined overhead at most (28m+724), and the strongest current simple uniform count is
```
r = R−60d−7,    ℓ ≤ 7r−d³+42d²+925d+506.
```
Replay with audit_B60_E_physical_uniform_cost.py (ledger B60-E-PHYSICAL-UNIFORM-COST-AUX.json). The concrete d19 realization has **21,695 products +164,248 linears** and passes 3,552 exact rational output checks; the direct rank certificate was independently verified on all 2,024,280,064 coefficient equations. These are counts, not execution-time measurements. Compared with 21,699 products/163,945 linears, four products are saved for 303 additional linears. The firm rank comparison against the same pinned cap128 closure is 33 affected formats and a summed reduction of 1,606 (five native, 28 composed); the two comparisons must not be conflated.
