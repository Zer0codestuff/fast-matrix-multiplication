# F813. Koszul-compatible crossed companions: every short width through seven

Private extension of F812 and F765. Let T0=M_t be full ⟨2,2,t⟩ with short A dimension four. Add r independent input/output pairs (beta_j,s_j), each carrying nonzero a_j in A, and let each added input also cross into the two old outputs C_w of ONE assigned width w(j):

    T = M_t + sum_j beta_j (a_j s_j + U_j),       U_j ∈ A ⊗ C_w(j).

Call the cross admissible if there exists a global section v_j of the two old Q source copies in that width such that K_w(v_j) + U_j∧a_j=0. This is simply an exact linear condition over the base field; here U_j∧a_j denotes the cross wedge applied to the scalar kernel section a_j of Q. Example: a_j=a11, U_j=a12 c_w1, with v_j=a12 in the first physical input of width w. Zero crosses give the known scalar attachments. Arbitrarily many admissible pairs can use the same old width.

**Theorem.** For odd t, or t∈{2,4,6}, the geometric border rank of T is at least 3t+r+1 in every characteristic. For t≥8 even only the ordinary lower 3t+r is claimed. No matching upper for general nonzero crosses is asserted, and this is not general additivity. New part vs F812 is many crossings and the width-six exclusion despite the crossed high/major slots.

## 1. Paired saturation and exact class corrections for many crosses

Over X=P³ use the projected wedge as before. In old+new order write K=[K_M U;0 k], where k is the direct sum of the r scalar a_j wedges. Its generic rank is 6t+2r. The kernel of K is O^r, via the columns (v_j,a_j in its respective spectator); injectivity and exactness of this description follow from the scalar kernels and the sheaf injectivity of K_M. The component v_j may vanish, and the kernel need not be a subbundle at the finitely many centers [a_j]; no subbundle assertion there is made. Projection to scalar output gives

    0 → i_*O_D(3,0)^t → coker K → J_L=⊕_j I_[a_j](1) → 0.

Indeed the connecting map from ker k into coker K_M vanishes by admissibility. J_L is the actual torsion-free quotient.

For K'=K^*(1) the opposing triangular exact sequence is

    0 → ⊕_j I_[a_j](1) → coker K' → i_*O_D(0,3)^t → 0.

Evaluation on the r kernel columns gives coker K'→O(1)^r, with scalar submodule exactly the displayed sum of point ideals. Its image J_R is contained in O(1)^r and contains that sum, so J_R/J_L is a finite-length sheaf P (using the identical scalar term coordinates to identify J_L on these two sides). It is the torsion-free quotient because its rank already equals the generic coker rank r. Snake lemma gives

    0 → tors(coker K') → i_*O_D(0,3)^t → P → 0.

In particular P is on D as a scheme in this exact quotient; its dimension zero would suffice for the determinant comparison.

Under putative saturation, termwise image sums and their limits work as in F750 §§1–2. The generic rank 6t+2r remains attained at the vertical generic point, so the unit-minor argument gives the total reflexive paired identity even though the full map is rectangular in rank. On each special side the equal-rank surjection onto the torsion-free part of its limiting ambient Quot identifies that part canonically with J_L or J_R. The active torsion quotient on the left is thus a quotient of i_*L^t, and on the right a quotient of ker(i_*L'^t→P). Its right active class is the usual full-width class minus P, since the total termwise class subtracts the same r[Q/O] and J_R replaces J_L. Enlarge the normalized right active quotient by the missing P⊗L'^(-1): take the quotient of O_D^t by the same kernel that gave the right active object in ker(O_D^t→P⊗L'^(-1)). The enlarged right object is an actual quotient of O_D^t with exactly the usual full-width class.

Away from all centers, both J's are bundles and ker K is a subbundle. The genuine residual bundles F_red=ker(F→J_L), G_red=G/ker K have the injective reduced map with coker i_*L^t, and its swapped paired cokernel before attachment is i_*L'^t. The two special image sheaves lie in these residual ambients by equality of generic rank and torsion-freeness of the discarded quotients. Thus F747 §§3–4 apply at every curve with the same duality and normal twist, as in F812. Correcting by P does not change determinants. Consequently the full F747 normalized numerical constraints and positivity on the left and enlarged right hold, excluding t odd,2,4.

## 2. Torus-fixed left width six

For t=6 the left normalized kernel has locally free degree profile (3,3) with c2=0, by the usual equality in F747. The width torus assigns each spectator the weight of its assigned width (and dual weight on the opposite leg), acts trivially on X, and fixes the actual tensor with these crosses. On the active normalized left module O_D^6 it has distinct width characters. Take a fixed point in the proper paired Quot fiber and lift it to a genuine DVR arc exactly as in F756. The left normalized kernel splits into two full width slots and one O_D(-3,-3) major slot, all other three slots zero. This uses the full-width class already proved; the enlarged right need not be used in the formal lift.

Write U0=Λ²Q and V=Q to distinguish bundles from the crossings U_j. Let m_w be the number of spectators attached to one width. The actual special H0 sits inside F_red, which globally on that width is

    (U0)^2 ⊕ ⊕_(j at w) T_j,      T_j=im(a_j∧:Q→Λ²Q)≅Q/O.

The old width image injects into H0, and all actual scalar/cross maps do too. On a plain width the H0 summand is exactly its native image G_w^red, with exact resolution

    0 → O^(m_w) → Q^(2+m_w) → G_w^red → 0.

On a full high width the H0 summand is the whole displayed F_red width. On the major width it is P_w with 0→G_w^red→P_w→i_*O_D(0,-3)→0. All are actual direct width summands of the special H0 since the old and their attached sources have common character and the scalar torsion-free quotient is first removed. The target F_high of the formal lift is ONLY the two U0² old output blocks on the full high widths, and G_high is ONLY the two old Q² input blocks there. The native high map is exactly the original K_w; all added inputs, including those on high widths, are low sources.

## 3. Formal-lift tests even on crossed widths

The standard Euler cohomology used in F756 gives Hom(Q,O)=Ext¹(Q,O)=0, Hom(U0,Q)=Ext¹(U0,Q)=0, and Ext¹/²(U0,O)=0. Therefore for a plain G_w^red, all Hom(Q,G_w^red) are the 2+m_w canonical images of actual source maps, Hom(U0,G_w^red)=0, and Ext¹(U0,G_w^red)=0 by the above resolution. For T_j all Hom(Q,T_j) come from its scalar input, and Ext¹(U0,T_j)=0 by 0→O→Q→T_j→0. On a full high width any crossing leakage of that scalar source into U0² can be absorbed in Hom(Q,F_high), so these same sources plus j0 span the high Hom residuals. On the major width Hom(Q,i_*O_D(0,-3))=0; all Hom(Q,P_w) again come from its actual Q^(2+m_w) sources. This proves the full Hom spanning requirement of F756.

Only the Ext pullback test for P_w requires a computation. Both P_w and G_w^red are torsion-free over X. Restriction of the resolution of G_w^red to D stays exact because the latter has no divisor torsion. After twisting (-1,2), its O_D^m_w(-1,2) term is acyclic in H⁰/H¹, so h⁰(G_w^red|D(-1,2))=2(2+m_w) by the same Euler identity h⁰(Q_D(-1,2))=2. The restriction of 0→G_w^red→P_w→i_*O_D(0,-3)→0 gives

    0→O_D(-3,-3)→G_w^red|D(-1,2)→P_w|D(-1,2)→O_D(-1,-1)→0.

The end terms have the same H⁰/H¹ vanishings used in F756. Thus Ext¹_X(i_*L,P_w)=H⁰_D(P_w|D(-1,2)) has dimension 2(2+m_w); Cartier duality applies because P_w has no divisor torsion, without assuming its local freeness. Hom(U0,P_w)=0, since it vanishes both into G_w^red and into i_*O_D(0,-3) by the F756 Euler check. Applying Hom(-,P_w) to 0→Q²→U0²→i_*L→0, the term Hom(Q²,P_w) has the same dimension 2(2+m_w) and injects into Ext¹(i_*L,P_w); it is an isomorphism. Consequently Ext¹(U0²,P_w)→Ext¹(Q²,P_w) is injective. All other target Ext's vanished above or by rigidity of U0. This is the entire needed Ext pullback test.

The compatible iterative lift of j0:F_high→H0 from F756 now applies using precisely these fixed high/low input copies. But the genuine generic H is the direct sum of the 18+r term images Q/Oa, and Hom(F_high,Q/Oa)=0. The bounded DVR-torsion/Grothendieck-existence argument of F756 contradicts a nonzero lifted j0. This finishes width six without any assumption of source/spectator subbundle splitting at the point centers.
