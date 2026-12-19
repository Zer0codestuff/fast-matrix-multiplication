# Odd one-defect shear with full row fills and paired product losses

For d≥5, let S={3}+k−1 labels from {4,…,d−2}, 1≤k≤d−4. Begin with E35's verified rational one-defect tensor (2d,2d+1,2d+1), rank at most Rodd−2d²−6d−1. For each h∈S choose the complementary shear which copies adapted lower A row 0 into adapted lower A row h, and kills C's adapted lower column h on the same axis. The first factor can instead use any linear copy, since its deviation from copying is paired with an identically zero C column.

### Structural zeros (C only)

The two opposite-sign colour sums vanish on every selected C incoming column, as in E38. The third-axis C factor is incident to axes 2 and 0, so its physical fill and these identities are unchanged when reverting E35's second cut on axis 1. Per selected column j the edge slots1,6, the vertex slots1,2,4,5 and boundary23/27 give 2d+3 new products. The column slots2,5 are its two opposite-sign sums on tags (i,j), i≠j including i=D. They give 2d−1 additional products (slot5 at i=0 is already dead). This last cohort was already absent after the second defect and hence did not count in E38. Each ordered pair of distinct selected vertices also kills outgoing edge slots4,11 on the C factor. Count k(4d+2)+2k(k−1), disjoint from subsequent pivots.

### A-row coordinates and full-rank pivot system

For each deleted adapted row h, write its homogeneous variation in independent adapted coordinates p_hj,q_hj for real vertices j and x_h for the additional outgoing column D. These are the same 2d+1 row coordinates as in E40's full B chart. Explicitly at j<L, p_j=u_j+u_L+x, q_j=p_j−u_(d+j); at L=d−1, p_L=u_L+x, q_L=p_L−u_(2d−1)+Σ_(j<L)u_(d+j). At unselected physical rows all p,q,x are zero. With G=δΓ=(q_33−p_32)/3,
    δY0(i,j)=p_ij+G−p_jj;     δY2=−δY0;
    δY3(i,j)=q_ij+G−q_jj;     δY1=−δY3
on real columns. For the homogeneous kernel of the pivot system:

1. Cube(1,2,L), unbarred, gives G=0. For every h∈S and real i≠h, outgoing edge(h,i), slot0 imposes δ(Y2+Y3)=q_hi−p_hi−q_ii+p_ii=0. Column(h,i), slot4 is the exact same A factor up to sign and known weight, hence also vanishes. These k(d−1) extra losses do not use up new row variables.
2. Keep unbarred cube (2,h,0) for i=0 and cube(1,h,i) for i∈S, i≠h. For each i∉S, i≠0 and (i,h)≠(2,3), use edge(i,h), slot4 instead of an unbarred cube. Its A π variation is −p_hi+q_hh−3G. The A forms in slots4 and11 are identical, hence k(d−k−1)−1 further losses. For (2,3) use no ordinary p pivot; G=0 and completion of the gap in the next step determine p_32.
3. For each h, including 3, add reversed edge(h,1), slot4. Its increment is −q_h1+p_hh−3G, and edge(h,1),0 gave q_h1=p_h1; edge(1,h),4 imposed p_h1=q_hh. Thus q_hh=p_hh. The reversed slot11 is another k dependent products. Now p_32=p_33 by G and all the inhomogeneous graph-coupled cube increments in the homogeneous kernel collapse: p_hi=q_hi=p_hh for every real column (use each row's known p_h1−p_hh=0 for coupled selected cube occurrences).
4. Unbarred synthetic cube(1,h,D) enforces x_h=p_hh; all differences δ(a_j+b_j)=0 and δΓ=0, so no additional δa_D term. Finally column(h,0),slot2 has A increment −p_hh. Therefore the homogeneous nullspace is zero and the k(2d+1) distinct prescribed affine equations can always be solved.

All raw chosen tags are live after the structural drops, and all extras use different output edges/columns from cubic pivot support. E38's simultaneous two exact B⊗C relations per fully selected triple stay valid because C incoming colours are paired, B colours arbitrary, and only A changed in the row fill. The relevant edge slots in those relations are2,7, distinct from all A edge inactivation slots above.

Collecting counts yields
  R_Q(2d−k,2d+1,2d+1) ≤ Rodd(2d+1)−2d²−6d−k(8d+k)−2 C(k,3).
For the earlier version with independent Q-colour cube pivots and triangle gaps, the coefficient was 7d+k; replacing with the linked edge/column pairs and reverse π gives precisely kd extra.

Reproduction: E51_single_defect_A_ghost.py N 3,4,… --cubic --archive --reverse-gap-portfolio. Uses branch B's exact row compiler and E38's local dyad identity. Numerical test provides the exact original weighted coefficients, distinct dependent zeros and factor output; exhaustive witness verifier next to files. The different greedy selection gives 29×33×33/14,978 (exactly verified 997,359,561 Brent and 3 block outputs), and the weakest first uniform portfolio gives 14,984. Strong final proof predicts 14,936, 40,794 and 51,329 at (d,k)=(16,3),(23,3),(25,4).
