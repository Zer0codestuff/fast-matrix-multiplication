# F842. Both positive original punctures force the second-generation paired profile (4,4)

Private candidate derived from F841 and the all-characteristic F756 formal lift. This rules out several profiles of an auxiliary consequence of putative width-eight border 24, not the full width-eight case. It applies when BOTH curvilinear length-four punctures of the original paired Quot are on their respective positive rulers. (These rulers are opposite axes.) Other original orientations are not constrained by this note.

## 1. Pure arm blocks and short torsion coniveau

At each such positive puncture all eight lifted extra directions of F827 lie on precisely the two full high widths of that side. The two sides use disjoint old width pairs. The arm tensor μ_0 thus literally splits its paired long legs into the remaining M4 plus two enlarged width-two blocks, one extra-input and the other extra-output. On a given extra-input block F, its extra residual image J_F⊂O_D² is pulled back from a full-rank image `J_F^1⊂O_{P¹}²` on its positive P¹, by F827 §4. Write J_F^1=O(−d_1)⊕O(−d_2). Its module is generated from O(−2)^16, hence 0≤d_i≤2 (a summand of smaller degree than -2 receives no such map). The eight independent residual maps correspond to eight elements in H⁰(J_F^1(2))²: the independence follows because the kernel of residual evaluation among full-width Hom maps consists exactly of native maps, which were divided out. Thus

    8 ≤ 2(6−d_1−d_2), so d_1+d_2≤2.

Denote the quotient T_F^1=O²/J_F^1, length d_1+d_2; T_F its pullback to D. The normalized coker of the forward arm is T_F (purely divisorial on D, possibly zero); its actual dual-side native coker is torsion-free, by F841 because this entire arm's normalized torsion-free residual A_F is zero. Likewise G contributes only the opposite torsion T_G, length≤2 on the other ruler. The other four native widths are entirely independent of both arms.

At hypothetical saturation for μ_0 choose again a proper paired-Quot point fixed by a torus scaling each arm as a whole and each remaining ordinary width separately (symmetry of this exact auxiliary tensor). As in F841 the two normalized active Quots satisfy

    E_L quotient of O_D^4⊕T_F,  E_R of O_D^4⊕T_G,
    rank E_L=rank E_R=2,
    total c1 = 8, ch₂(E_L)=−3 B_L, ch₂(E_R)=−3 A_R.

These are now split quotients by the stated characters, and the torsion-free parts over D of their ordinary-width components have determinant zero.

## 2. Equality of paired determinants with the arm components retained

This time equality of normalized bidegrees DOES hold: at each curve of D the ordinary widths have the F747 local lengths. At the forward arm, H_0 is the kernel of a quotient from the fixed forward target U^4 to a sheaf supported along curves in D, hence codimension ≥2 on X. Its abstract dual extends to all (U^4)^* by reflexivity. The induced dual image in the opposite ambient is exactly the native paired image (dualizing the native map), because the opposite native coker is torsion-free and always completely recovered. Thus there is zero paired gap on its own forward arm; the forward Ext¹ length from H_0 is exactly the length of the actual retained arm coker (Ext² of finite length over the special regular 2D local ring at a generic curve). The reverse arm interchanges the conclusions: it contributes no forward Ext¹ length and exactly its retained opposite quotient length to the paired gap. Together with the ordinary blocks, UCT and the identity of lengths M/ε and M[ε] for M=Ext¹(H,R) give equality of torsion cycles. Twisting does not alter curve multiplicities and the two normalized free determinants are zero by width splitting, so (A_L,B_L)=(A_R,B_R)=(A,B).

Let p,q be the total divisorial lengths on D of the retained T_F,T_G Quot components, respectively, measured along the first/second ruler family. Both are in [0,2]. They may also have punctual quotient components. Each actual T_F quotient U_F has nonnegative ch₂ on D: filter by the nilpotent powers of the base ruling parameter at each support point of T_F^1. Each successive layer is a quotient of a trivial bundle on the corresponding reduced P¹ ruling, so degree (including finite length) is nonnegative; that degree equals its ch₂ on D since the ruling self-intersection is zero. The same holds for U_G. The left ordinary component is a quotient of O_D^4 with c1=(A−p,B) and ch₂=−3B−ch₂(U_F), so F747 positivity gives

    B(A−p−3) >= ch₂(U_F) >= 0,
    A(B−q−3) >= ch₂(U_G) >= 0  (right).

Thus both A,B positive and at least 3. If A=3 then p=0 (B>0), and equality forces ch₂(U_F)=0. Since U_F then has only punctual support, it is zero. Same for B=3 on the opposite side.

## 3. Formal lift excludes A=3 or B=3 even with augmented arms

Suppose A=3, so B=5. The left ordinary kernel has rank two, c₂ of the dual zero and NO punctual defect. Its width splitting consists of one full ordinary width and one major O_D(−3,−5). The actual left special H_0 has the entire forward-arm **fixed target** U^4, since U_F is zero, plus the full ordinary width U². Take precisely these three full native-width targets as F_high. On the other arm (reverse G), the actual special image in the paired left direction is the native Q^4, because its coker is torsion-free and the native map is generically injective. The remaining low summands are the ordinary plain Q copies and the one major P with small quotient O_D(0,−5). Hom(Q,H_low) is supplied by the actual low source maps: identity on the native reverse image and old plain, and the usual Euler vanishing on the major. The native high source maps include the complete ordinary four-input maps of the two width pieces of the forward arm and the two inputs of the full ordinary width. Use just those as the F756 fixed tests; do not need to include extra forward-arm inputs among tests or low generators (their special images are already in F_high).

For a target Q, Ext¹(U,Q)=0. For the major, use the standard paired native width Q²→U² test of F756. Substituting b=5 gives initial twist O_D(−3,−5), tail O_D(−1,−3) in the Cartier restriction computation for Ext¹(i_*L,P); the same H⁰/H¹ vanishings give dimension 4 and equality with Hom(Q²,P). Thus Ext¹(U²,P)→Ext¹(Q²,P) injects, separately for ALL three high width labels, including the two whole forward arm widths. This works even if the native augmented arm is not surjective on every point: F756 requires an inclusion of F_high in H_0 and the stated high tests, not that every high test alone surject. Lifting F_high by F756 gives a forbidden nonzero Hom(U,generic direct-term image) for the second-generation arc. The symmetric argument excludes B=3.

Therefore in this both-positive subclass the second-generation ordinary/arm paired Quots MUST have (A,B)=(4,4) and p,q<=1 (so neither arm can retain its full available length if that length is 2). The arithmetic is characteristic free and the common bidegree is proved only AFTER the special whole-arm split. No contradiction to (4,4) is established. In particular do not promote this to an exclusion of both-positive original punctures.
