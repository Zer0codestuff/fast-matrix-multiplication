# C1052. Pair the two Shitov defect tests: a neutral width direction prohibits threshold equality

Let the exact triangular perturbation from C1048 be \(M_X=X\otimes I_t+\Delta_X\), with cross from \(L\) to \(H\), disjoint extreme width spaces of dimensions \(l,h\), and neutral complementary space of dimension \(u=t-l-h\). Then its **ordinary** rank satisfies
\[
 R(M)\ \ge\ 3t+\left\lceil u/2\right\rceil .
\]
This covers all characteristics, no assumptions on \(\Delta\), and uses both defect domains, not an ordinary direct-sum additivity conjecture. Thus any threshold \(P=m\) hypothetical full-width-eight saturation via C1048 must have exactly two width blocks, with **no neutral Smith exponent** \(0<b_i<m\); together with C1050 small extremes, their sizes are only (3,5), (4,4), (5,3). This does not yet exclude those exact triangular cases or arcs \(P>m\).

## 1. Simultaneous right and left defect maps

Pass to an algebraic closure, choose a rank-one short A evaluating nonzero on each finite nonzero short factor of the given exact decomposition (always possible on the Segre), and normalize A and \(M_A\) as in C1050 to physical E11 plus only a bottom cross \(N:L\to H\) of rank q. Write \(M_X=W D_X B\) with W surjective, B injective, D diagonal, \(D_A\) invertible. Let
\[
 K_R=\ker W,\quad J_R=D_A B(\ker M_A),\quad
 K_L=\ker B^T,\quad J_L=D_A W^T(\ker M_A^T).
\]
The two quotients \(Q_R=K_R/J_R,\ Q_L=K_L/J_L\) each have dimension \(s=r-3t+q\). They pair perfectly via
\[
 (y,x)_A=y^T D_A^{-1}x .
\]
Indeed \(J_R\) is exactly the right radical: for \(x\in K_R\) annihilating \(K_L\) we have \(D_A^{-1}x\in\operatorname{im} B\), say \(D_A^{-1}x=Bv\), and then \(M_Av=W x=0\). The left radical is the same transpose.

The right defect domain V is the bottom physical copy of the width complement to L containing H. For \(v\in V\), write \(\phi(v)\) for its corresponding top vector and set
\[
 R_1=D_{12}Bv-D_A B\phi(v),\qquad R_2=D_{21}Bv.
\]
The left domain \(V'\) is bottom physical covectors on the dual width complement to H (annihilator of H, including L and the neutral widths). For \(w\in V'\) and top copy \(\phi(w)\),
\[
 L_1=D_{21}W^Tw-D_A W^T\phi(w),\qquad L_2=D_{12}W^Tw.
\]
All belong to the respective kernels: the perturbation vanishes on the selected input vectors and is annihilated by selected covectors, respectively. If the two right defect classes vanish on v, C1050's commutator cancellation places v in the image of \(\ker(N|_L)\) under the bottom part of \(\Delta_{21}\), so the right map \(V\to Q_R^2\) has rank ≥\(t-2l+q\). Transposing gives rank ≥\(t-2h+q\) on the left. If one RHS is negative the inequality remains true and can be sharpened to 0.

## 2. Cancellations yield a perfect comparison rank, not two independent bounds

Expanding the mixed pairings and commuting the diagonal \(D_{12},D_A^{-1},D_{21}\) gives the exact identity
\[
 (L_2(w),R_2(v))_A-(L_1(w),R_1(v))_A=w^Tv.
\]
Indeed the common term is \(w^T W D_{12}D_A^{-1}D_{21}B v\). The other three terms in \((L_1,R_1)_A\) are
\(-w^T M_{21}\phi(v)-\phi(w)^T M_{12}v+\phi(w)^T M_A\phi(v)=-w^T v\);
they use only safe physical inputs and/or their safe covectors. Thus the restriction of the perfect signed doubled pairing of \(Q_L^2,Q_R^2\) to the two defect images has rank exactly u, the rank of the natural pairing of V′ and V (only the neutral width contributes). In characteristic 2 the doubled sign is still a perfect pairing, and the same identity holds.

For subspaces in a perfect pairing space of dimension \(2s\), restriction of the pairing has rank at least sum of subspace dimensions minus \(2s\). Hence
\[
 u\ \ge (t-2l+q)+(t-2h+q)-2(r-3t+q)
      =8t-2l-2h-2r.
\]
Since \(u=t-l-h\), this rearranges to \(2r\ge 6t+u\), as claimed. In the boundary \(u=0,r=3t\), when both rank lower bounds are nonnegative, the two defect images are exact orthogonal complements and each attains its lower rank. For example (l,h)=(3,5), t8, an admissible q=2 pivot forces the transposed defect map on all three safe left widths identically zero; (4,4) forces both defect-image ranks exactly q. These are stronger constraints for a next search, not yet contradictions.
