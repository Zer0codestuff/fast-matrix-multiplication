# E12 in standard basis: a uniform 7r + 64d² + 813d − 705 linear bound over Q

For d≥13, put m=d−6 and r=(8d³+36d²−83d−42)/3. The exact E12 family for ⟨2d−5,2d,2d⟩ retains the same r bilinear products and has a constructible upper bound of **7r+64d²+813d−705** additions, subtractions and nonunit rational scales in standard basis. Negation, ordering and aliases are free. This is a gate-count bound, not a runtime or bit-complexity claim. Three improvements apply to the construction in E12-PARAMETRIC-LINEAR-BOUND.md.

## 1. The five sparse equivariant fills cost 37m+550

Form the global and per-vertex coefficient differences as in the dense equivariant proof, but over Q(m), reducing rational functions before testing for zero or ±1. The exact symbolic replay enumerates support only once per invariant or moving coordinate type. There are deliberately no off-diagonal ordinary-ordinary aggregation requests, so no dense sums; the few requested invariant sums are linear in m. The five budgets are 6m+97, 3m+46, 9m+180, 9m+104 and 10m+123. Every moving-coordinate coefficient is ±1 when nonzero, so there is no nonunit scale per vertex. A rational function costed as a scale may become ±1 or zero at special admissible m; that can only improve this upper bound. See e12_symbolic_fill_budget.py and E12-SYMBOLIC-FILL-BUDGET.json.

## 2. Rank-update correction costs 280m+391, not quadratic

Let P be the fixed-edge pivot on phase 0, already evaluated in the unshifted circuit. Put C0(j)+P/3 and C1(j)−P/3 in place of C0 and C1 whenever both endpoints are ordinary and distinct. The corresponding change in the raw signed Y blocks (0,1,2,3) is (+1,−1,−1,+1)P/3. Substitution into the phase-0 formula gives exactly the desired four cubic orbit shifts; the two copies triangle and triangle_cube of each colour receive the correct opposite sign after returning to the E12 gauge. All other cubic orbits are unchanged. The fixed-edge pivot uses `pi` on a fixed edge and is unchanged.

This changes a full row or column of Y0 and Y3 by (m−1)P/3 for each ordinary centre; restore the original H sums by subtracting this cached multiple from each of the 4m affected row/column aggregates. Phase 0 uses g_T+7P/6 and g_pi+P/3 in its ordinary–ordinary edge formula; phase 2 uses g_T−P₂/2 with its distinct fixed pivot P₂. The ±1/3 base and these g adjustments are common, not replicated per pair.

Any triangle with two moving labels has at most one ordinary–ordinary edge, already shifted above; its remaining correction can be placed on either of the two fixed–ordinary edges. The coefficient is from a **fixed** exact rational function set, independent of the vertex assignment. Enumerating all affected formula types gives 64 requirements on paired candidates; a minimum vertex cover of the bipartite graph groups them into 28 one-index tables in phase 0 and four in phase 2. Eleven shared pivot multiples cover every degree ≥2 correction. Evaluate the original 375+242m degree-0/1 rank updates and two fixed merges directly; 2m adjusted column tables, 4m H corrections, 32m tables and the small shared set give ≤280m+391. The independent replay verifies all 144 degree ≥2 tag representatives over Q(m), including zero changes. See E12-SHIFTED-TABLE-BUDGET.json and E12-SHIFTED-TABLE-INDEPENDENT-AUDIT.json. For reproduction:
```
SYMPY_GROUND_TYPES=flint ../../../.local/env/bin/python -B e12_symbolic_fill_budget.py
SYMPY_GROUND_TYPES=flint ../../../.local/env/bin/python -B e12_shifted_table_budget.py
SYMPY_GROUND_TYPES=flint ../../../.local/env/bin/python -B verify_e12_shifted_arithmetic.py
```

## 3. Fused input basis and LITA Lift costs 20d²+62d+8 per leg

Use the actual block matrices P0=[[S,T],[0,−T]] and Q0=[[T,0],[T,−S]], with S equal to identity except for subtracting every earlier coordinate in the last row, and T=S⁻ᵀ. Let L=d−1 and let M's physical blocks be A,B,C,D. Synthetic inputs collapse to one physical column or row, because
```
Q0ᵗ [1;−1] = e_(1,L)
P0ᵗ [1; 1] = e_(0,L).
```
Each real→synthetic value is in P0 M[:,(1,L)]/(2(d−2)); each synthetic→real is in the appropriately signed Q0 M[(0,L),:]ᵗ/(2(d−2)), and the double synthetic corner is M[(0,L),(1,L)]/(4(d−2)²). Each length-2d transform takes 3d−2 adds. The two exceptional real rows and columns require ≤4d²+12d−8 adds: first form each exceptional row of P0 M and column of M Q0ᵗ, then apply the transforms to each of those four vectors. Their overlap may be computed twice.

For i,j<L write
```
K = C_ij + C_iL + C_Lj + C_LL
H = D_ij + D_Lj.
```
The raw signed X in four blocks is (A_ij+A_iL+K, B_ij+H−A_ij−A_iL−K, −K, K−H). In particular rho_i=A_ii+A_iL. Compute adjusted Y directly using
```
beta_j = C_Lj + C_LL + C0(j)
delta_j = D_Lj + C1(j) + C0(j)
F_i = A_iL − rho_i
U = C_ij + C_iL + beta_j
W = D_ij + delta_j
Y0 = A_ij + U + F_i
Y1 = B_ij − Y0 + W
Y2 = −U
Y3 = U − W.
```
Thus interior cost is 8 adds per pair. For the cubic shift above, change beta_j only (C0+C1 is invariant); adding up to one more table per ordinary column is already covered by the rank-update budget. The definition of g simplifies before division by 3 to (A00−A01+B01)+(D01−D11)+(C00−C01−C10+C11), eight additions including the joins. There are ≤7(d−1)+3 adds for real rho/C constants, 3d+1 adds and two scales for the three synthetic rho/C constants, and 5(d−1) adds for shared beta/delta/F/W0. There are 24d adds for adjusting the 4d exceptional (i,j) pairs. Including the exceptional raw transforms, synthetic raw transforms (6d−4 adds, 4d+1 scales) and g (eight adds, one scale), this yields exactly a ceiling of 12d²+45d. H preparation is still ≤8(d+1)² and u_i ≤d, giving 20d²+62d+8 per leg. The direct exact Fraction replay checks 10,424 adjusted values against independently constructed dense P0 M Q0ᵗ at d=4,5,8,13,16,25 and instruments the fused arithmetic. The counts attain the raw-adjusted ceiling on all six sizes.

The resulting budget is obtained by replacing the three old preparation polynomials 34d²+29d+21 with 20d²+62d+8. The rest of the original source costs, product scales and transposition overhead are unchanged. With classical b×b leaves, the arithmetical break-even is guaranteed for d≥53,22,16,13 at b=2,3,4,5 respectively. At d13 (the first certified E12 instance) this bound is 7,513 products and 73,271 linear, not better than the distinct branch-B locally optimized circuits there. `python3 -B e12_fused_basis.py` reproduces the exact tests and crossover as E12-FUSED-BASIS-BUDGET.json.

## 4. Local barrier on the 7r leading coefficient

For a single directed ordinary triangle, in each factor the eight natural forms (six twisted rotations and two colour cubes) are the eight divergence rows of a directed cube on twelve formal independent edge entries, after free signs. The transpose has twelve distinct two-entry forms, so requires at least twelve adds/subs, even allowing arbitrary nonzero scalings. Transposition changes the addition count by twelve minus eight; hence 16 direct adds is optimal, attained by summing each three-term form. The cube is connected with a sole dependence of eight nonzero coefficients; Kruskal rank is 7 in every factor. Kruskal's theorem (Linear Algebra Appl. 18 (1977), DOI 10.1016/0024-3795(77)90069-6) proves rank eight and uniqueness of the rank-eight projective decomposition for this individual formal tensor. Neither statement gives a global lower bound on E12 or ordinary matrix multiplication: physical coordinates can have linear dependencies after pinning/cutting, and distinct triangles share edges. See e12_triangle_local_audit.py and E12-ORDINARY-TRIANGLE-LOCAL-AUDIT.json.
