# Odd LITA double-axis shear with a complete row fill

## Statement and source scope

For d≥5, 1≤ℓ≤k≤d−4, define sets S1 ⊂ S0 ⊂ {3,…,d−2}, of sizes ℓ and k, with 3 in S1. From the strong E35 two-defect-cut recipe, apply the E38 shear to axes 0/1 using S0/S1. Use the already certified E38 A fill with k(d−1)+k−1 product drops (B and D), and the two cubic pair eliminations per fully selected triple (E). Then
    R_Q(2d−k,2d−ℓ,2d+1)
    ≤ Rodd(2d+1)−4d(d+1)−6d−2−k(6d+3)−2k(k−1)−2 C(k,3)−(k−1)
                     −ℓ(6d+1−2k)−ℓ(ℓ−1).
The B predecessor fill is full-dimension for the fixed deleted rows, not a proof of rank optimality. No worldwide comparison or exponent claim.

## Second axis product-zero cohorts

The A factor has its E35 star fill, and its lower physical rows i∈S0 copy lower row 0 under the basic shear. Dropping adapted lower column j∈S1 from A gives X0+X1=X2+X3=0 for that incoming column. Since F_j=Y2(0,j)+Y3(0,j)=0 by E35, also a_j+b_j=0. Thus Y0+Y1=Y2+Y3=0 on the entire incoming A column. The newly dead tags for each j have these counts after subtracting previous E35/E38 zeros:
* edge(i,j), slot0 and8, i≠j, excluding i=0 slot0 and i∈S0∖{j} slot0: 2d−2−k.
* column(i,j), slot1 and4, i≠j including D, excluding i=D slot1, i=0 slot4, and i∈S0∖{j} slot4: 2d−1−k.
* vertex(j), slot0 and boundary(j), slots22/26: 3.
* For each ordered distinct i,j∈S1, edge(i,j), slot10: its A form is Y0(j,i)+Y1(j,i)+Y2(i,j)+Y3(i,j)+ell_i+u_j. Every part is zero because i,j selected and the corresponding A rows have the copied lower row. This is ℓ(ℓ−1) disjoint additional zeros.
Together these are ℓ(4d−2k)+ℓ(ℓ−1). All use sums of opposite-sign colours or the unchanged diagonal ell/u. Therefore B's earlier A-only physical fill δY=s·(G/3+P_ij−P_jj) preserves these zeros. E38 cubic pair identities are B⊗C identities with arbitrary B colours, so a change of B's row fill does not invalidate them. Their only edge tags are slots2/7 and the triangle/cube tags stay entirely in S0.

## Complete B row fill

Third dimension still 2d+1, so ℓ deleted B rows admit ℓ(2d+1) adapted input functions. B has an E35 defect row deletion but no outgoing oblique X fill. In each deleted row h define p_hj, q_hj on real vertices j by the raw signed upper- and lower-column actions, and x_h its adapted X coefficient. These are 2d+1 independent coordinates. For j<L: p_j=u_j+u_L+x, q_j=p_j−u_(d+j); at L: p_L=u_L+x, q_L=p_L−u_T+sum_(j<L)u_(d+j), with L=d−1 and T=2d−1. Rows not selected have p=q=x=0. The independent linear pivot conditions below have zero homogeneous kernel, hence allow arbitrary prescribed RHS. Write G=q_33−p_32=3δΓ_B.
1. One unbarred cube (1,2,L) sets G. In both barred/unbarred colours select every real cube (1,h,j) for h∈S1, j≠h, using (2,h,j) when j=0 or1. Relative syntax is cyclic; rotate to the stored monotone representative. For j unselected these equations force (in the homogeneous kernel) p_hj=p_hh and q_hj=q_hh. For j selected, the terms p_j1−p_jj and q_j1−q_jj already vanish, hence the same conclusion for all real columns.
2. With h=3, G=0 then forces q_33=p_33. For each h≠3 the unbarred triangle (0,h,1) has B increment p_hh−q_hh once the cubes hold. Therefore p=q const rowwise. In particular all lower adapted increments vanish and δ(a_j+b_j)=0 everywhere.
3. Each unbarred synthetic cube (1,h,D) has increment x_h−p_hh under these equations, so sets x=p. The remaining shift is the exact colour-signed vertex potential δY_c(i,j)=(-1 or +1 according to c)·(λ_i−λ_j), where λ_h=p_hh on S1 and zero otherwise. The factor B of column(h,0),slot1 is Y2(h,0)−Y2(h,h); its increment is −λ_h. These ℓ extra pivots remove the potential. Hence the number of independent pivots is 1+2ℓ(d−1)+(ℓ−1)+ℓ+ℓ=ℓ(2d+1).

All B pivots are disjoint from E38 A pivots. A uses cubes containing vertex0, except B cube (2,h,0) also contains0 but has the opposite orientation to A cube(0,h,2) (and A's other anchor-0 cube using j=0 has vertex1, not2). All B cubic/triangular pivots contain an unselected anchor, and the column pivots have a separate type, so the E38 selected-only cubic identities keep their support. B full fill changes only the deleted raw B row embeddings; the corresponding A columns are zero. This proves correctness without relying on modular search. The earlier upper-only B fill used ℓd of these degrees, and the exact fixed-d relation search independently recovered the remaining d+1 per filled row at d16,ℓ=1.

## Evidence and comparisons

- E39 upper-only antecedent: E39_odd_double_AB_fill.py, 31×31×33/14,576 and 45×45×47/39,951 both fully verified. E39 strict cap128 comparison that already includes B+D E38 yields another 939 improved formats, 25 directly, top 99×123×124 556,852→553,888, unchanged tensor-power exponent. See compare_E39_double_AB_expanded_closure.py.
- E40 full B: E40_odd_double_AB_complete_fill.py; 31×31×33/14,559 in two different gauges, SHA 2d1210788b4b3f4ece55fe0b78318fd9641f89b0048348d4797758a21f4b29fb and 68c00f09e155bfbd92fe8d6c3e1837c4f5296e07178af94a9795321f419d6a0e. Both check every 1,005,714,369 Brent coefficients, all zero and 3 exact block trials. 45×45×47/39,927 SHA 2e68213c245ea76c53e12fc236729ef2cbc2d5b7368d0fd71a75fabf1c9d26a7 checked every 9,058,280,625 coefficient plus 3 blocks.
- At k=ℓ=3, d16 the full physical fills give 29×29×33/14,163 (144 pivots, 2 additional dependent zeros), before E38 cubic corrections; this geometry is already globally dominated in the named project closure and is not a claimed frontier point.
- compare_E40_complete_AB_expanded_closure.py measures the incremental benefit against E39 already included. Every artifact and verifier remains local.
