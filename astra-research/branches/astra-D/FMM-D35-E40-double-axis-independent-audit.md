# D35: E40 exact mixed-axis odd LITA, independent audit

Let d≥5, L=d−1, D=d; take 3∈S₁⊆S₀⊆{3,…,d−2}, k=|S₀| and ℓ=|S₁|. Third physical dimension is the **full odd 2d+1**. The E40 implementation also accepts a third input size 2d at an early guard but the full B pivot count does not apply to that cropped case.

## Exact family and independent tag accounting

Start from the strong E35 two-cut gauge, then apply the two simultaneous ordinary lower shears. A lower rows of S₀ are unobservable by the zero C columns; B lower rows of S₁ are unobservable by the zero A columns. The D33 A ghost completion in the upper half can first be regarded as a linear map on all A inputs and then restricted to zero the deleted complementary lower columns; its previous identities remain exact. It also never fills those lower columns. B ghost completion may fill its own odd synthetic column because that ghost row is still multiplied by an identically zero A column. C is unchanged after A's initial zero columns. The cubic B⊗C identities are formal for **arbitrary** B entries, therefore remain exact with the new B substitution. Their entire supports use vertices in S₀ (omitting anchor 0 and also 1,2), so they do not hit any new B pivot.

For each selected new incoming A column h∈S₁, both Y₀+Y₁ and Y₂+Y₃ vanish on all incoming arcs independently of the D33 A ghost fill: projected lower column makes X₀+X₁=X₂+X₃=0, E35 fill gives the a+b cancellation, and the D33 ghost perturbation has opposite color signs. Rotate the C-side cohort of D33 to the A side. The newly counted disjoint tags per h are:

- incoming edge (i,h) slot0: d−1−k, excluding old A outgoing i∈S₀ and inherited star i=0; incoming edge slot8: d−1;
- incoming column (i,h) slot1: d−1, excluding i=D (old E35 defect cohort); incoming column slot4: d−k, excluding i∈S₀ and i=0 but retaining i=D;
- vertex h slot0: one (other newly vanishing vertex slots 1,3,4 are already lost elsewhere); boundary h slots22 and26: two.

Total 4d−2k tags per h. Both endpoints in S₁ yield one more edge slot10 for each directed pair; companion slot3 was already counted among the original A-row zeros. Thus the exact additional crop count is ℓ(4d−2k)+ℓ(ℓ−1). None of these tags is counted in the B pivots below.

## Full B ghost rank ℓ(2d+1)

For each ghost row h∈S₁, use arbitrary ordinary transformed coefficients p_hj,q_hj and one defect-column coefficient z_h. Right-basis transform is invertible: upper physical entries for j<L are p_hj−p_hL and upper L is p_hL−z_h; lower physical entries for j<L are p_hj−q_hj and lower L is their sum including j=L; the physical synthetic entry is z_h. Thus all original 2d+1 degrees are represented.

The normalized left dual gives signs at logical row h. At ordinary vertices the increments in Y₀,Y₃ are respectively p_ij+g−p_jj and q_ij+g−q_jj (p,q zero on unselected rows); the other colors are their paired negatives. Here 3g=q_33−p_32. The synthetic displacement in the two gamma corrections is g+T/2 and −g+T/2 with T=(Σ_h(q_hh−p_hh))/(d−2). Checking the proposed pivot system in the homogeneous case:

1. Color-0 cube (1,2,L) sets 3g=0.
2. On each row h, color 0 and 1 cube families with an anchor 1 or 2 and unselected j give p_hj=p_hh, q_hj=q_hh. Both-selected cubes with anchor 1 then give the same equations using the already forced p_j1=p_jj and q_j1=q_jj. Thus both arrays are row-constant.
3. For h≠3, unbarred triangle (0,h,1) in B orientation (1,0,h) has increment p_h−q_h. At h=3 this increment is already zero because g=0. Therefore p=q and T=0.
4. Synthetic color-0 cube (1,h,D) gives z_h−p_h. Column (h,0) slot1 in B has form Y₂(h,0)−Y₂(h,h), increment −p_h. Thus every parameter vanishes, proving full rank.

The pivot list has precisely ℓ(2d+1) distinct tags. B's cube (2,h,0) has the *opposite cyclic orientation* from A's cube (0,h,2) on the same unordered triple. Every other possible A/B overlap is excluded by an anchor or by tag family. B pivots involve no wholly selected triple, so the two barred cubic eliminations per S₀ triple do not overlap.

Consequently, from D33's exact B+E bound (including k−1 closure edges), subtract another
```
ℓ(6d+1−2k)+ℓ(ℓ−1).
```

## Concrete independent replay

- E40 k=ℓ=1, d=16: (31,31,33) in 14,559 active over Q. All 1,005,714,369 Brent coefficients zero, clearing 4,817,289,568, rigorous signed absolute bound 803,090,306,869,060, SHA `2d1210788b4b3f4ece55fe0b78318fd9641f89b0048348d4797758a21f4b29fb`.
- E40 k=ℓ=3, d=16: E's 14,163-term tape does not yet include cubic pair eliminations. From its actual normalized physical B and C tapes, independent reconstructor generates two rank-13 exact rational pair kernels and tests 2,140 affected coefficient rows. It removes the two barred pivots in different directions. Final **(29,29,33) in 14,161 active over Q**, all 770,229,009 Brent coefficients zero, clearing 4,817,289,568, rigorous signed absolute bound 745,259,298,574,007, SHA `0630e21e4393d4a3f4558bf802f6f8832fb9389a5e3393382f481cc94627a798`. This is a materialized coexistence test, not a catalog record.

- E40 d23 k=ℓ=1 exact independently: (45,45,47) in 39,927 active; all 9,058,280,625 Brent coefficients zero, clearing 352,866,326,400, exact no-wrap abs bound 178,682,397,110,027,461, SHA `2e68213c245ea76c53e12fc236729ef2cbc2d5b7368d0fd71a75fabf1c9d26a7`.
- Independent cap128 rerun gives 25 improved direct bounds and 989 derived cells, unchanged scoped exponent 2.7583139824 at (32,32,32) in 14,180. The same-shape prior was 14,576 for (31,31,33), 39,951 for (45,45,47), and a much stronger 13,227 for the illustrative (29,29,33).

## E41/E's second cumulative cubic on the other leg

For each unordered triple wholly in S₁ (not merely S₀), both A and C satisfy the compressed color entries (a,−a,c,−c) on all oriented arcs, preserved by full A ghost fill. First apply E38's two B⊗C relations with A changes, including their edge updates. On the 14 pure triangle/cube survivors, the exact A⊗C pair space has rank 12: in each orientation the remaining seven columns have a single ±1 relation. This allows two more B-side cubic eliminations per such triple without touching edges. The various triplets share no pure pivots across triples, so subtract another 2 binom(ℓ,3) from the E40 formula.

Independently reconstructed the two physical A⊗C kernels from the d16 k=ℓ=3 14,161-term tape using exact 156 sparse affected coeff rows, then eliminated the two unbarred pivots. Result **(29,29,33) in 14,159 active over Q**, all 770,229,009 Brent coefficients zero, clearing 4,817,289,568, rigorous signed absolute bound 745,201,491,099,191, SHA `615d0137d5b68ddd1059b1e90115e313e7c7b1e697f46473cdde58472b630c0c`. This remains behind the prior 13,227 at that particular shape.

After both cubic rounds, tested entire ordinary pure-triangle/surviving-edge palettes exactly over a formal valid superset of factor coefficients. Every pair mode is full rank on 3, 4, 5, and 6 fully selected labels (ranks 36, 96, 200, 360). The test includes B's real color0/3 arc separability from cube(1,i,j) pivots: for selected starting i, these colors are sums of an i-dependent and j-dependent term. Extended crossed neighborhoods with 3 generic selected plus 1, 2, or 3 generic unselected labels (and valid analogous A color0 outgoing separability) also had full ranks 138, 312, 574 in all pair modes. This is a barrier in the stated formal coefficient models/finite checked neighborhoods, not a proof of no further pair relations in a specialized physical tensor, nor of local tensor-rank optimality.

Final physical anchored-patch barrier: on 1,439 actual active products of the 14,159 E41 tape with tag labels contained in {0,1,2,3,4,5,L,D}, every pair map has certified full rank 1,439 over Q. Exact singleton peeling certifies respectively 1,264, 980, 1,320 directions; mod65521 ranks of the remaining blocks are exactly 175, 459, 119. Unlike the exploratory F2 null probes, this gives a rigorous no further pair-only elimination **in that physical patch**. Full shape and all possible tensor-rank moves are not claimed. A formal local nonlinear scout tested 200,000 F2 transitions and roughly 2,000 each of Q two-dyad and three-dyad moves, without a rank reduction; this is experimental only.
