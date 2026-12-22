# F831. Zero-overlap one-plus-one masks without physical rank-one assumptions

Private continuation of F821/F825, not a full width-eight lower. For full M_t=⟨2,2,t⟩ remove one B line and one C line whose natural 2-by-2 overlap S is ZERO. Each line can have physical matrix rank one OR two. Then geometric border is at least 3t−2 in every characteristic if t is odd or t∈{2,4,6,8}. For width eight this extends the exact-rank-one-mask lower 22 to *all* zero-overlap cuts (matching upper only recorded for the rank-one pair in F822). The rank-two rectangular spectator and width-eight dual formal transfer below should be independently audited.

## 1. Separate physical width supports

Put d_B=rank b,d_C=rank c ∈{1,2}, n=t−d_B−d_C. Since S=0 the width span of b is annihilated by every physical width covector of c. A common width basis therefore realizes disjoint masked components: full M_n plus a B-only cut on its d_B widths and a C-only cut on its d_C widths. The native projected Koszul generic rank is 6t−6 (each spectator has full smaller-side rank 6d−3), so putative equality is r=3t−3. Termwise saturation, flat paired Quot identity, and rank-equal recovery of the native torsion-free components apply as in F750/F821.

Let L=O_D(3,0), L'=O_D(0,3) in the F821 convention; first ruler is physical output, second physical input. The following table lists actual normalized torsion in the native left and swapped twisted right cokernels, i.e. divide their D-torsion by L or L' respectively:

    component           left torsion        right torsion
    ordinary width         O_D                  O_D
    B-only rank1           none               L'^−1 O_{ℓ_R} = O_{ℓ_R}
    C-only rank1          O_{ℓ_L}                none
    B-only rank2          O_D(0,−1)           O_D(0,1)
    C-only rank2          O_D(1,0)            O_D(−1,0)

For d=1 this is C1037/F821. The d=2 verification follows.

## 2. Rank-two B-only spectator sheaves

The full native two-width wedge is injective between old bundles Q^4→U^4 (U=Λ²Q). Restrict its source to the kernel of the old B cut, with quotient Q. Its new coker C_L fits an exact sequence

    0 → Q → C_L → i_*L² → 0.

The torsion in C_L is the kernel of the Cartier extension boundary L²→Q_D⊗N_D: locally lift an element of L², multiply by the reduced local equation z of D, and read the resulting element of Q/zQ. A zero boundary lets you choose a lift killed by z; any torsion lift is killed by z since Q is torsion-free. The same boundary is the projection onto the cut Q of the Tor kernel of the original full K restricted to D. At a rank-one center u⊗v the native kernel per width comes from physical source line u and the short projected direction u⊗(V/v); this is verified at x11, where the kernel is x12 in the first physical input and zero in the second, and extended by GL₂×GL₂. Thus the boundary coefficients in its two widths are the two independent physical evaluations b_1(u),b_2(u). Their row is a surjection L²→L(0,1) on D, followed by the common nowhere-zero short direction in Q_D⊗N_D. Its kernel is L(0,−1), the entire actual left torsion.

For the swapped twisted right coker, first quotient the native i_*L'^2 by the image of the removed U target. Its coker evaluation is the same two independent linear forms in u, times a common wedge projection nonzero at every point; the image is L'(0,−1), so the remaining right torsion is L'(0,1). This verifies exact global line sheaves, not just ranks on the generic D. In particular at the generic point of every curve the rank-two masked map is equivalent to unit coordinates, one z coordinate, and a free block, with no analogue of the extra rank-one spectator ruler drop. This follows either from the nonvanishing of the coefficient pair everywhere on D and elementary pivoting, or from the Tor/residual calculation: the residual normal divisor is reduced, and after eliminating the unit minors it is one simple z block with the rest free.

The left torsion-free component J_B consequently has class

    [J_B] = 4[U]−3[Q]−[i_*L(0,−1)]
          = (2[U]−[Q]) + [i_*L|_{ℓ_R}].

Here 2[U]−2[Q]=[i_*L] and ℓ_R has class (0,1). Interchanging sides gives the C-only version.

## 3. Chern ledger and equality of paired divisorial cycles

Write δ_B=d_B−1, δ_C=d_C−1. Subtract the actual torsion-free cokernel J_B or J_C from the corresponding limiting ambient Quot. The nice property is that the rank of the normalized active quotient is always (t−2)/2, regardless of δ. For δ_B=0 the left exact class is as F821, usual full M_(t−2) active class plus O_{ℓ_L}; for δ_B=1 subtract the further L|_{ℓ_R} as computed above. With c1(E_L)=(a_L,b_L),

    a_L+b_L=t−1−δ_B,       ch₂(E_L)=−3 b_L−3 δ_B.

The opposite formula is a_R+b_R=t−1−δ_C, ch₂(E_R)=−3 a_R−3δ_C. One sees it directly by twisting the classes on D: add O_{ℓ_L} (shifts a by one), and if δ_B subtract O_{ℓ_R} (shifts b down by one). Both curve sheaves have normalized ch₂=0 since their self intersection is zero. Odd t is already impossible.

Take the special Frobenius/width torus point as F821, assigning a common weight to the d_B widths of its B-only component and another common weight to the C-only component, and distinct weights to ordinary widths. The two special image/cokernel sheaves split into those summands. At the generic point of each curve compare the opposed torsion lengths using the UCT of F821: ordinary widths and rank-two spectator components each have only units, one regular z block, and free source or target blocks. The latter discarded blocks are free there and contribute neither Ext¹(H0) nor pairing gap; on the z block the argument is exactly the F747/F821 local argument. In the rank-one spectator at its own exceptional ruling use the (z,s) argument of F821 §§2. Thus total divisorial torsion lengths on D agree. On each ordinary width the normalized left/right free determinants are trivial; on a rank-one spectator the extra quotient is torsion on the exceptional ruler only. For each rank-two mask the two normalized line sheaves survive generically on exactly one of the opposing sides (the paired z block and the finite length of UCT gap force complementarity). In the B-mask the left line is (0,−1), right (0,1), so the difference of free first Chern classes from that block is (0,−1) either way. In the C-mask it is (1,0) either way. Therefore

    (a_L,b_L) − (a_R,b_R) = (δ_C,−δ_B).

Put a=a_L and b=b_R; then a+b=t−1.

## 4. Correct positivity for the nontrivial ambient line

On the left the actual E_L is a quotient of O_D^n, plus O(0,−1) if δ_B=1, plus the C-only term O_{ℓ_L} or O(1,0) depending on d_C. Present the latter as a quotient of O or O² (use the ruling Euler sequence for O(1,0)). This makes E_L a quotient of a bundle V_L consisting of trivial lines plus δ_B copies of O(0,−1). The dual is generically globally generated. Thus for the kernel S_L of this presentation, (S_L**)* has nonnegative c2 as in F747. Since c1(V_L)=(0,−δ_B) and ch₂(V_L)=0, with τ_L=length(S_L**/S_L),

    c₂(S_L*) = a_L(b_L+δ_B)+ch₂(E_L)−τ_L
              = (a−3)b−τ_L.

The analogous right choice gives a(b−3)−τ_R. The needed a,b≥0 follow directly from the torus splitting: free normalized contributions on the left have a=0 or +1 (never negative), and on the right have b=0 or +1; the torsion cycles are both effective. Thus a,b≥3, so all even t≤6 are excluded. This uses the enlarged Euler presentation; assuming E_L is a quotient of trivial lines could give a wrong inequality.

## 5. Width eight: the C-only spectator is an extra full high target

At width eight swap sides if needed to take a=3,b=4. Equality on the left forces S_L locally free with c2=0. It splits by mask/width labels because the Euler presentation of O(1,0) uses two trivial lines with the same width character. Using effective determinant of dual kernels (ambient dual generically generated), cross-term vanishing with total (3,4) means only one major block can have nonzero determinant, with total (3,4); every other block has zero determinant and bundle kernel, and is trivial (generic generators of a trivial determinant give a basis).

The C-only block is fully killed in the desired Quot (so the left actual H0 there is the **whole** target U or U³):

* For rank-one it cannot retain O_{ℓ_L} since kernel O(-1,0) would force a positive cross-term with b=4 elsewhere; nor a nonzero finite quotient by local freeness.
* For rank-two, if it retains its normalized O(1,0) line, the Euler kernel O(−1,0) again forces a positive cross-term. If it is major, its rank-two kernel in O² (the Euler presentation) is O ⊕ O(−3,−4) by the c2=0 split lemma of F820. It contains the Euler kernel O(−1,0), but any map from that line to O(−3,−4) is zero, so it would be contained in the constant O line of the kernel. The Euler image line varies with the first ruling, impossible. The kernel must therefore be rank two of determinant zero, hence the whole O² (constant full-rank injection); its quotient is zero.

The major block is therefore ordinary or B-only rank-two. In the latter case its presentation source is the line O(0,−1), so the left active kernel on that width is L(−3,−4)=O(0,−4), and the corresponding actual target P has the exact sequence 0→Q³→P→i_*O(0,−4)→0. (The Q³ is the injective single-B-cut native source.) An ordinary major similarly has Q². On each other B-only width the source is recovered as H0: in the rank-two case its kernel in the normalized O(0,−1) slot must vanish, since any remaining rank one would have positive b and nonzero determinant, forcing it to be major. The remaining ordinary widths are plain or full as usual.

Include the **entire** C-only target U^(2d_C−1) in F_high, as well as any full ordinary old width targets. Select their actual fixed sources for G_high; on the C mask this is Q^(2d_C). All other spatial blocks are low. The Hom spanning check is the same as F756: ordinary plain, B-only native recovered Q^k, and major P generate all their Hom(Q,·) via the actual native map because Hom(Q,i_*O(0,−4))=0; arbitrary maps into full high targets go through the inclusion. Ext¹(U,plain/high) vanishes. For the sole major, the F756 restriction test applies to 0→Q^k→P→i_*O(0,−4)→0 with k=2 or 3: its Tor ends are O(−3,−4),O(−1,−2) in the twist (−1,2), giving h⁰=2k; Hom(Q²,P)=2k and Hom(U²,P)=0. Thus the **full ordinary** width precomposition Ext test is injective.

For the high C-masked block, its actual K is the full d_C-width wedge followed by a fixed split quotient U^(2d_C)→U^(2d_C−1). Precomposing Ext with the latter is injective since split, then the ordinary full-width injectivity just proved applies to each width. This is a simpler proof of the F821 Čech test (even for d_C=1), and it never tries to discard the rectangular native kernel. Hence F756 iteration gives a nonzero formal U high lift into H, contradicting the generic sum of term images Q/Oa. This excludes saturation 21 at width eight, but not border22 in general or the full-width border24 hypothesis when all term pairs have zero overlap.
