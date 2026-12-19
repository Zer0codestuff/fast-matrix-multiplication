# D33: independent audit of E38 cubic odd-LITA and B's compatible A-row fill

Scope: exact rational upper bounds, not tensor-rank lower bounds or claims of global records. Only local artifacts. Let d≥5, L=d−1, D=d, pick S={3}∪S₀ with S₀⊂{4,…,d−2}, k=|S|. For the case k=d−4 the bound concerns (d+4,2d,2d+1), not a new exponent.

## Baseline and uniform zero cohorts

E35's strong star is valid in the fresh (2,3)-gamma gauge, not by inserting six extra zeros into the old (0,1)-gamma formula. The old counts are independent of later shears. On the first cut, the d−2 edge tests, vertex test, and boundary test measure independent s_j, s₀, and T on the unused column space, plus one independent T+A_D defect test when the physical X row is still present. With the row already gone, T+A_D=0 and the other d tests are still independent. The explicit fill B gives the same vanishing F_j=Y₂(0,j)+Y₃(0,j) for *all* j. The second cut preserves C and its prior zeros; rotations in the two stars leave only the d defect-form tags entering a structural B row crop as duplicate. Thus the exact tagged prior deaths are 4d(d+1)+6d+2. The six old gamma tags on edge (2,3), slots 3,4,5,9,10,11, are already included in R_odd's active-source normalization, not counted again.

The new simultaneous shear sets physical adapted A row d+h to row d for h∈S and sets complementary physical adapted C columns d+h to zero, keeping all other rows/columns. This substitution preserves the multiplication tensor: each altered A row contracts with its identically zero companion C column. It suffices to do the one/two label arguments after all shears, with no interpolation in k.

- In A, the lower logical row h is minus physical lower adapted rows h and L; after copying it agrees with lower logical row 0. Hence for all j including D, F(h,j)=Y₂(h,j)+Y₃(h,j)=F(0,j)=0 for h∈S (the E35 fill). Since Y₃(h,h)=Γ, also ell_h=Y₂(h,h)+Γ=0. This immediately gives A edge (h,j) slots 0,3, column (h,j) slot4, vertex h slots1,3, and boundary h slot15.
- In C, put X_r for pre-gamma entries. For selected target j the removed column gives X₀+X₁=X₂+X₃=0 on each incoming logical arc. For the selected diagonal, in the normalized adapted basis write hc for the E35 filled X column of the physical matrix H. The upper and lower logical row operators at ordinary j<L sum to its physical upper row. Hence X₃(j,j)−X₀(j,j)=−(H[j,j]+H[j,L]+hc[j]). The explicit formula hc[j]=−H[j,j]−H[j,L]+H[d,d+j]−H[d+j,d+j] reduces to its first two terms because d+j is absent. Thus a_j+b_j=0 and both Y₀+Y₁ and Y₂+Y₃ vanish on all arcs entering j. In particular u_j=Y₁(j,j)+Γ and ell_j vanish. This gives C incoming edge (i,j) slots1,6; for both endpoints selected, slots4,11 as well. It also gives vertex j slots1,2,4,5 and boundary j slots23,27 (the two heptad recipes are −Y₂−Y₃, Y₀+Y₁ on (D,j)).
- The only additional A cohort depending on the gamma anchor is the barred triangle (h,2,3) for h∈{0}∪(S∖{3}). Indeed lower rows h and 3 coincide. Write T₂=X₃(2,2)−X₀(2,2); F(3,2)=0 gives X₂(3,2)+X₃(3,2)=T₂. Then the fresh definition 3Γ=X₀(2,2)+X₁(2,3)+X₂(3,2)+X₃(3,3) yields Y₁(2,3)−Y₃(3,2)=Γ. Moreover Y₂(3,h)=Y₂(h,h)=−Γ. Hence the barred factor is zero.

Per selected h, the ordinary singleton cohorts have 2(d−1)+[2(d−1)−1]+d+3+5=5d+3 distinct tags. The minus one excludes incoming edge (0,h) slot1, already counted in E35; the sum of five vertex tags counts shared slot1 once. Different selected h have no duplicate (even if ends of an edge are both selected their incoming/outgoing slot sets differ). Four extra edge tags per pair and the k fresh gamma triangles give k(5d+4)+4 binom(k,2). All remaining cohorts are disjoint from E35's rotations; the fresh gamma palette on (2,3) cannot hit their slot sets. This count requires a chosen S containing 3. Generic singleton and generic pair were 83 and 170 at d16, against 84 and 172 when 3 is included. This is a scope clarification, not a weakening of the existential rank bound.

## Cubic exact pair elimination

Independently expanded the source edge and triangle maps in `audit_E38_cubic_pair_independent.py`. On each of six directed arcs of a selected triple, take independent B coordinates B₀..B₃ and C coordinates C=(u,−u,v,−v). The two opposite cyclic orientations each give a 14-term ±1 relation. A direct Laurent-free integer coefficient expansion gives 48 distinct potential coefficients per relation, all exactly zero; the rational 48×14 coefficient matrix has rank exactly 13 in both orientations. Gauge effects from weighted projective factors are tracked separately in the concrete certificate. A barred triangle from each orientation is a valid pivot, normalized to +1. It is not in the protected gamma triangle cohort, which always uses unselected vertex 2. Supports are triangle/cube tags only of their own triple plus the corresponding edge tags; supports on other triples share only edges, and opposite cyclic orientations use different triangle tags. Perturbing A does not alter this B⊗C identity. Therefore 2 binom(k,3) pair eliminations add, with no assumption that the pair dependencies exhaust the kernel.

## B's extra physical A-row fill

Write P_hj for the transformed upper-half increment at a ghost A row h∈S, P_hD=0 and P_hj=0 for h∉S. Recover a physical increment by u_hj=P_hj−P_hL for j<L and u_hL=P_hL, with all lower coordinates zero. It is unobservable by the zero C columns and it leaves the E35 raw-column fill invariant because the latter samples only the lower half of an altered physical row. The normalized dual right/left bases yield
```
G = P_33 − P_32,
δY_c(i,j) = s_c · [G/3 + P_ij − P_jj],  s=(+1,−1,−1,+1).
```
All paired-sign edge/column/boundary rows and ell_h remain zero; the only additional constraints from protected triangles are P_30=P_32 and P_3h=P_hh−P_h2+P_32 for h∈S∖{3}. Directly adding the three δY₀'s on a cube gives the independently checked pivot triangular system:
1. cube (0,1,2) has increment G; set G=−q*, where q* is its original factor.
2. cube (0,h,D) has increment G−P_hh; set P_hh=G+q_hD.
3. For each uncut real j use cube (0,h,j), but (1,h,0) at j=0, skipping (3,0),(3,2). Its increment is G+P_hj−P_hh. Set P_hj=q_hD−q_hj, and recover P_30=P_32=q_3D using the two equations involving G and h=3.
4. For h∈S∖{3}, j∈S∖{h}, cube (0,h,j) has increment G+P_hj+P_j0−P_hh−P_jj. Set P_hj=G+q_hD+q_j0−q_hj when j≠3, and P_h3=G+q_hD−q_h3 because P_30=q_3D. For row 3, set P_3j=G+q_j2+q_3D, precisely its protection condition.

All q are unweighted; the synthetic weights are carried in another factor. There are exactly k(d−1) distinct pivots, all cubes with vertex 0, so they cannot intersect E35 (cubes not in its strong star), E38's zero cohorts (no cube), or any E38 cubic relation support (only edges and triples with selected labels). Thus the combined rigorous upper bound is
```
R_Q(2d−k,2d,2d+1)
≤ R_odd(2d+1)−4d(d+1)−6d−2−k(6d+3)−4 binom(k,2)−2 binom(k,3).
```

## Concrete exact and catalog comparison

- E cubic-only (29,32,33) in 14,487 active; independently replayed every 937,829,376 Brent coefficients, all zero, exact no-wrap residue bound 526,442,120,040,102, SHA `83cfc7f2dab92ea8ad4f586df2c5c9de91887d6bb21463ed91964406afcdc44a`.
- B+E combined (29,32,33) in **14,440 active**, not nominal 14,442. Independent expanded FMMQ checker verifies every 937,829,376 coefficients, all zero; clearing 4,817,289,568, exact no-wrap bound 525,157,128,741,980, SHA `9b71c07632a4d70d714cf14fb797100cc420392882d16ff9b54106e7e0da642b`. The two additional zero expanded terms are not yet charged to the general result.
- Conservative cap128 closure prior includes the earlier public/project sources, E35 strong E37 as well as E38 cubic alone and B's multirow alone, and E's exact orbit improvement 14,456. Across this prior, the combined uniform result yields 65 direct shape improvements and 3,407 lower closure cells (derived bounds, not independent decompositions). Scoped minimum operation exponent unchanged 2.7583139824 at (32,32,32)/14,180. Example (29,32,33) prior 14,444; (34,40,41) prior 26,443 → nominal combined 26,403, among largest direct gains (40) in this comparison. At k=d−4, e.g. (33,58,59) prior 53,067 vs combined 67,032; (67,126,127) prior 399,580 vs combined 628,984. The genuinely cubic saving improves this same local family's leading coefficient 8/3→7/3 in d³, not the better catalog bounds at these long rectangles.
- The work extends the previously reported odd-LITA stream, but with a new mechanism (two explicit pair syzygies per selected triple). Distinguish that mathematical novelty from subpercent same-format direct gains and no new scoped exponent. Audit recommendation: no separate immediate alert on numerical rank improvement alone, but include in a project update.

## D33a: one more guaranteed closure edge per non-anchor selected row

The extra zeros in the d16/k3 archive were A factors of edge (0,4) and edge (0,5), slot7. They are **uniform** and come from B's fill, not cubic elimination. For h∈S∖{3} put Q_j=Y₀(0,h)+Y₀(h,j)+Y₀(j,0). B kills every Q_j for j∉{0,h}, including j=D. Since Y₀(0,0)=Y₀(h,h)=Γ, both exceptions equal Y₀(0,h)+Y₀(h,0)+Γ. Their weights are both 1; all logical weights sum to 2. Hence
```
2Y₀(0,h) + Σ_j w_j Y₀(h,j) + Σ_j w_j Y₀(j,0)
 = Σ_j w_j Q_j
 = 2[Y₀(0,h)+Y₀(h,0)+Γ].
```
Consequently the weighted half-sum in A edge (0,h) slot7 is Y₀(h,0)+Γ, so its A factor vanishes. These k−1 distinct tags are not E35 star slots1,4 or their shifted slots, not the shear edge slots0,1,3,4,6,11, not B's cube pivots, and not in E's pair supports (which have no vertex 0). Thus subtract **another k−1** in the combined formula, and also in B-only if comparing that stronger standalone baseline. Concrete B+E archive d20/k6 has exactly five additional zero A factors and 26,398 active terms at (34,40,41).

The full local delta replay on E-only artifacts compared original specialized dependencies with the actual gauge/pivot-normalized pair recipe, then checked every changed retained factor against its old factor plus exact pivot updates. This verified the 29×32×33/14,487 archive (1,024 sparse affected coefficient rows, 26 updated survivors) and the independently certified 53×58×59/76,452 archive (11,184 sparse rows, 180 updated survivors). The physical recipes legitimately choose different pivot tags than the illustrative formal dependencies on the same supports.

Final cap128 with the new k−1 in both the standalone B comparator and B+E: 65 directly improved shape bounds, 3,444 derived cells; exponent unchanged 2.7583139824. (29,32,33) 14,442→14,440, (34,40,41) 26,438→26,398. At max k and d29, 53,067 prior vs 67,008 candidate, hence no large-cut advantage. The (34,40,41)/26,398 artifact independently passed **3,109,177,600** exact Brent coefficients, denominator clearing 12,559,958,496, rigorous no-wrap absolute bound 2,596,843,683,486,054, SHA `ba1cc23a8f04008b85397087ce740e441e70d12d92858f183b8ccde3faea8b96`. The catalog benchmark is internal scope only; no external publication.
