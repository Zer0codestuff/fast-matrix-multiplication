# The final E20 rank family keeps the sub-7r construction

For d≥13, m=d−6, shape **(2d−5,2d,2d−1)** in the native orientation, and the known final E20 rank
```
r = R_LITA(2d) − 48d − 4 = (8d³+36d²−110d)/3,
```
the exact circuit needs no more than
```
7r − d³ + 42d² + 796d − 41
```
linear operations, asymptotically (53/8)r+O(d²), with the same bilinear products. There is no new rank claim, no claim of optimality and no numerical-runtime interpretation. The coefficient uses the E12 cube template and the following exact additive transport to the independently certified E20 tensor identity.

## A2, C17 and E16

A2 removes coordinate (colour 0, fixed vertex 2) on role 2. Because its partial cut uses no ordinary output colour, the only fill outputs are twelve fixed-coordinate column entries on the middle factor. Specialize the exact inverse in Q(m) from the certified partial cut. Each output is a sparse combination of fixed-fixed inputs and common single-index sums. The symbolic support scan requests two such sums of length m, no ordinary-offdiagonal sums; its total is **2m+160**, including all nonunit scales. E12-A2-FILL-PLAN.json pins the full sparse rational-function plan. The other affected factor simply inserts the zero column/row appropriate to its orientation.

All eight E16 relations add a raw factor with coefficient ±1 in the middle map: six fixed merges and two transported ordinary merges, at most **2m+6** new adds. The fixed C17 patch is applied on the A2 projection, where the fourth output is zero. Its required inputs are the originally budgeted five fixed vertex-2 boundary forms; conservatively reserve **15** linears before the transposition adjustment, enough for all localized sums, doubled B input and weight gauges. The final third transpose has r_A2 outputs instead of r_E12, and (2d−5)(2d−1) inputs instead of (2d−5)2d. The difference in the number of additions is (r_A2−r_E12)+(2d−5)=−5d−1. This gives
```
c_A2 ≤ c_E12 − d + 156 = 7r_A2 − d³ + 42d² + 714d − 8.
```
The sparse E12 source budget was already allowed to build all ordinary base terms; keeping the pivot signals for eliminated outputs does not add a per-term charge beyond that allowance.

## Global pivots without quadratic updates

The small fixed pivot (D), marked pivots P8 and P11, and dense fixed pivot D20 have respectively 18, 35, 36 and 436 orbit tags. **None names three ordinary vertices**, so no E20 relation touches the cubic template. All modifications are in the middle input map. D and both marked relations have coefficients ±1. The dense list uses at most 32 distinct cached absolute multipliers of its fixed pivot.

* Degree 2 triangles or cubes: each has a fixed vertex and two ordinary vertices. Put the dense fixed multiple on the directed edge leaving the fixed vertex. Put each marked-pivot update on the fixed–ordinary edge whose ordinary endpoint is its marker. This pays one shifted edge table of size m per affected (orbit, pivot), at most 10 dense and four for each marked family. All three original Y summands still take two adds; if several shifts share an edge they are prepared as a single cumulative table. Choosing the edge leaving the fixed vertex for the dense shift also fixes the directed role under cyclic rotations.
* Degree 2 directed edges: the only changed slots are 1 and 6. On the middle map they are respectively the terms with unhalved weighted row sums R3(j) and R0(j); replace these by R3(j)−P8(j), and R0(j)+P11(j)+κD20. The dense coefficient κ=(4m+20)/(m²+8m+16) is already in the 32-value cache. This takes at most 3m extra adds for the two index tables; no per-directed-pair cost.
* Degree 1 triangles or cubes: for the 100 fixed-pivot updates (4 small, 96 dense), the directed edge joining the two fixed endpoints can be shifted before all m copies are made, at most **100 fixed adds**. Each marked correction can be placed on either fixed–ordinary edge of its triangle. For each of the two marks, enumerate its 22 orbit requirements as edges of a bipartite graph: the choices are fixed→ordinary or ordinary→fixed tables, keyed by fixed vertex, signed colour and fixed coefficient. Exact matching and cover in E20-SHARED-UPDATE-BUDGET.json give two tables for each mark, only **4m** adds for all 44 marked requirements. Fixed and marked corrections are on disjoint edges for this degree.
* Remaining low degrees: 315 fixed-degree additions and (189−100−44)m=45m degree-1 additions bound the original explicit updates after removing the shared triangle cases.

Overall: 315+45m+100+4m+18m+3m+32 = **70m+447** total for the new update maps. In transposition the extra r_A2−r=2m+2 eliminated inputs reduce that by a further 2m+2. Adding 68m+445 to c_A2 and rewriting in terms of r gives the stated polynomial. The original deferred weight grouping on the output map continues to use the same synthetic-triangle identities: these new E20 updates operate only in the second input factor.

## Checkpoints

```
python3 -B audit_e12_cubic.py
python3 -B audit_e20_shared_updates.py
python3 -B e12_circuit.py 13 --variant=e20
python3 -B e12_circuit.py 24 --variant=e20
python3 -B e12_circuit.py 27 --variant=e20
```
The extra A2 fill specializes from a machine-generated Q(m) plan; regenerate with `SYMPY_GROUND_TYPES=flint ../../../.local/env/bin/python -B export_e12_a2_plan.py`. The finite E20 cover is verified independently of the compiler by `audit_e20_shared_updates.py`, whose histograms check that no cubic tag is hidden in the update profile. At d24 there are **42,896 products and 320,562 linear operations** in the concrete emitted circuit; all 42,896 products agree, term by term under a separate dense exact contraction, with branch E's pinned orbit-native E20 archive; 6,063 dense exact output comparisons also pass. At d13 it has 7,410 products and 62,095 linear operations, with 1,575 exact output comparisons. The guaranteed corresponding upper bounds are 329,703 and 67,078 linears. This is a guarantee on circuit size, not equal-time tiled-library performance.


## Independent d13 specialization

The two audited outside maps of the fixed E12 circuit can be aligned exactly with the corresponding E20 forms, after the A2 input-column restriction on the third map and the fixed C17 combinations. The phase-0 and phase-2 signals for all retained old tags use their known exact gauges; the middle phase uses the new structured compiler. On d13 this reduces the concrete E20 circuit from 62,095 to 57,010 linears at unchanged rank 7,410, with 22,230 exact coefficient-form identities. Gauge refinement gives 56,926, then a factored-weight adjoint (hold a common weight before reverse fan-in and multiply only when unequal weights meet) gives **56,785**; three exact dense comparisons verify the new adjoint, and its local linear identities preserve every coefficient of the preceding audited circuit. Against classical 4×4 leaves on the same shape this is a strict, small improvement: (13,650−7,410)·7−(56,785−13,125)=20 in block-cost units divided by 16. The exact proof is independent of performance in a particular arithmetic library. Reproduce with splice_e20_d13.py, audit_e20_portfolio.py, refine_e20_d13.py and e20_lane_adjoint.py; the selected certificate is REG512-E20-PORTFOLIO-TRACE-21x26x25.json.
