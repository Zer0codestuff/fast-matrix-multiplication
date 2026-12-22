# All-characteristic width-four lower and the paired Quot constraints

The full unmasked tensor cannot have geometric border rank 12 at width four. The proof also gives the structural equality constraints needed for width six. It keeps both divisorial torsion and the difference between untwisted and twisted right-side quotients.

## 1. Set-up and the two exact class computations

Pass to an algebraic closure. Let X=P³ parameterize lines in the 4-dimensional short variable space A and Q its rank-three universal quotient. The projected degree-one Koszul map for the full width-t multiplication is

    K_0 : G=Q^(⊕2t) → F=(Λ²Q)^(⊕2t),

where independent fixed paired spaces label the factors. For width 1 the determinant is the reduced rank-one quadric D≅P¹×P¹ (the width-one check appended below); the corank on it is 1, and its cokernel line on D is L=O_D(3,0) in one ordering of the rulers. For completeness at l=u_0⊗v_0, the missing output wedge coordinate is u_0^*⊗((u_1⊗v_0)∧(u_1⊗v_1)), so its stabilizer character is the line L_u^*⊗(U/L_u)^2⊗det V, which is O_D(3,0); the corank and fiber description then hold on all of D by GL₂×GL₂ transitivity. Away from D it is invertible, and the cokernel is annihilated by the reduced equation by the adjugate. For general t this map is t identical blocks, so coker K_0=i_*L^t. The dual Koszul map K_0^* on twisting by det Q=O_X(1) is the same wedge construction with the two paired legs exchanged, up to a constant sign. The alternating wedge pairing Q×Λ²Q→det Q proves that identification. Thus

    coker(K_0^*(1)) = i_* O_D(0,3)^t,
    coker(K_0^*) = i_* O_D(−1,2)^t.

Assume geometric border rank 3t (anything smaller is excluded by the generic Koszul rank). Choose a DVR degeneration with t fixed, whose generic approximant has 3t rank-one terms and whose tensor limit is K_0. We may choose the DVR after base extension/normalization of a curve in the usual secant parameterization; its fraction and residue fields are used in the corresponding projective schemes. Since the limit Koszul map has nonzero determinant at a generic center, the generic approximant does too. Each generic rank-one term's image sheaf in F is a copy of Q/O·a_i, tensored with a fixed line in the paired output; this is the exact wedge image because the section a_i of Q is regular at its one zero, so the Koszul sequence is exact in this degree. The direct sum of all 3t images injects as a sheaf (generic dimensions saturate). The same holds for the dual wedge images after twisting by O_X(1).

Take flat limiting quotients of F and G^* by the term image sums on both sides, using the proper Quot of each fixed bundle, over the same DVR after any needed extension. Denote the two limits by i_*D_L and i_*D_R^raw; each is a quotient of the respective coker K_0 or coker K_0^* because the maps factor through the image sums generically and the limit quotients are flat. Thus D_L and D_R^raw are honest sheaves on the **reduced** quadric.

Define D_R=D_R^raw(1,1), so that the right side is the swapped ordinary wedge. The exact K-classes (not just through codimension two) of i_*D_L and i_*D_R are identical, by the twisted paired map above and the same exact one-term image class used on both sides:

    2t[Λ²Q]−3t([Q]−[O_X])
      = 3t[O_X]−5t[O_X(−1)]+2t[O_X(−2)].

The twist on the right is essential: directly replacing the actual dual one-term image class by [Q*]−[O] would drop a codimension-three term. Grothendieck–Riemann–Roch for i:D→X with normal O_D(2,2) gives, for D_L and D_R,

    rank = t/2 = r,  total degree of c1 = 5r,  ch2 = 0.

If t is odd this already contradicts integrality. Normalize the two quotients of the trivial rank-t bundle on D by putting

    E_L = D_L(−3,0),     E_R = D_R(0,−3) = D_R^raw(1,−2).

Writing c1(E_L)=(a_L,b_L) and c1(E_R)=(a_R,b_R), the numerical conclusions are a_L+b_L=a_R+b_R=t and

    ch2(E_L)=−3 b_L,     ch2(E_R)=−3 a_R.

Both E_L and E_R are globally generated as actual quotients of O_D^t, torsion allowed.

## 2. On the total space, the two image sheaves are paired duals

Let script X=P³ over the DVR. Write K:mathcal G→mathcal F for the varying Koszul map, H⊂mathcal F and H'⊂mathcal G^* for the kernels of the two flat Quot families. Then K(mathcal G)⊂H and K^*(mathcal F^*)⊂H' because this is true generically and the quotients have no DVR-parameter torsion. We claim, canonically as subobjects of mathcal G^*,

    H' = image( H^* → mathcal G^* ),                       (∗)

where the arrow is dual to mathcal G→H induced by K.

Both H and H' are reflexive on the regular total space. On the generic fiber the direct sum of the rank-two term image sheaves is reflexive (for example Q/O·a_i has the short free resolution and is locally free outside its one point; its dual twisted by O(1) is the same kind of wedge image). At any total point of codimension at least two on the special fiber, a flat quotient has depth at least one (the DVR parameter is a nonzerodivisor), so the kernel of its surjection from a free sheaf has depth at least two. This gives S2 and torsion-freeness. The map on the right of (∗) is an injection because K is generically invertible, so its image is reflexive too.

On the generic fiber away from the term center points, write K=U V through the direct sum of its term image sheaves, with U the inclusion of that abstract direct sum as H. The right term images are exactly the image of V^* from the dual of this direct sum: the individual maps to the image are surjective on dualizing the inclusions of the one-term subbundles, since those subbundles have constant rank away from their single center point. Thus (∗) holds at every horizontal point of codimension one. At the generic point of the special fiber, K remains invertible, so both sides are all of mathcal G^*. Reflexive subobjects of the same generic vector space on a normal scheme are determined by their codimension-one lattices. This proves (∗). No interchange of a general dual with specialization has been assumed.

## 3. At each curve of the quadric, the two divisorial torsion lengths coincide

Localize at the generic point of any irreducible curve on D, considered in the special fiber. The total local ring R is regular of dimension three, its parameter ε cuts the special regular local ring R0 of dimension two, and D is defined in R0 by a regular parameter x (its local ring here is a DVR). By reflexivity H has projective dimension at most one over R, and M=Ext¹_R(H,R) has finite length: a reflexive module is free on the punctured spectrum of a regular local ring of dimension three. Reduce a length-one free resolution of H (it has no ε torsion), and dualize it both before and after reduction. The universal coefficient exact sequences give

    0 → H^*/εH^* → (H_0)^* → M[ε] → 0,
    Ext¹_R0(H_0,R0) = M/εM.

The exact sequence 0→H_0→F→i_*D_L→0 implies Ext¹(H_0)=Ext²(i_*D_L). Here D_L, over the DVR of D, is its free part plus finite-length torsion. Ext² of the free part (over R0) vanishes; Ext² of a finite-length module over regular local dimension two is its local dual of equal length. Hence the length of the torsion of D_L equals length(M/εM).

Let S=H_0/im K_0, a torsion-free submodule of L^t on D, hence locally a free module over that DVR. Via (∗) and the ε-flat limiting quotients, H'_0 is the injected image of H^*/ε in G^*, inside the image of H_0^*. Put B'=image(H_0^*→G^*) without restricting to that smaller source. This second map is also injective since K_0 is generically invertible in X. Then B'/H'_0=M[ε]. The remaining quotient G^*/B' injects into Ext¹_R0(S,R0), by dualizing 0→G→H_0→S→0 and using that K_0 is injective as a sheaf map. Ext¹_R0(S,R0) is free over the DVR of D, so G^*/B' is torsion-free over D. The torsion of D_R^raw is consequently precisely B'/H'_0 and has length(M[ε]). The two lengths are equal, because multiplication by ε on the finite-length module M has kernel and cokernel of equal length. Twisting does not change these divisorial multiplicities.

## 4. Free-part determinants also coincide after normalization

In the notation of §3, S embeds in L^t=coker K_0, and let S^sat be its torsion-free-quotient saturation there. Locally at the generic point of each curve of D, S^sat is a direct summand of that free module over a DVR. The left free quotient is L^t/S^sat.

The right torsion-free quotient G^*/B' used above is **the image of**

    Ext¹_R0(L^t,R0) → Ext¹_R0(S,R0).

Indeed apply duality to the natural map of exact sequences 0→G→H_0→S→0 and 0→G→F→L^t→0; the map on their Ext¹ targets is induced by S↪L^t, with common G^*, and the image from G^* is G^*/B'. The map from G^* to Ext¹(L^t) is surjective because F is free. The local regular-immersion duality identifies these Ext¹ groups with the Hom-duals on D tensored by the normal line N_D=O_D(2,2). The image of restriction of all linear forms from L^t to S is exactly (S^sat)^*, embedded in S^*: every form on S^sat extends from the direct summand, and every restriction first extends to the saturation. After twisting down by the raw right line L^*⊗N_D=O_D(−1,2), the right free quotient is therefore (S^sat⊗L^(−1))^* in codimension one on D. Meanwhile the left free quotient after normalization is O_D^t/(S^sat⊗L^(−1)). Consequently the two normalized torsion-free quotients have the same first Chern class; the isomorphism of their determinant classes is induced by the displayed maps on the complement of codimension-two points and is not just a local numerical rank comparison.

Adding the divisorial torsion cycles shown equal in §3, we conclude

    c1(E_L) = c1(E_R) = (a,b),        a+b=t.

The normal twist matters here: identifying the untwisted right quotient with the left would be incorrect.

## 5. The decisive positivity contradiction

For either normalized actual quotient E=O_D^t/S with first Chern class (a,b), its kernel S is torsion-free, S** is a bundle, and S*=(S**)* is generically generated by the dual of the trivial bundle (surjectivity on global generators in a dense open is enough). Put τ=length(S**/S)≥0. Since [S]=t[O_D]−[E] and duality preserves ch2 of the bundle S**, its second Chern class is

    c2(S*) = a b + ch2(E) − τ.

Any generically globally generated vector bundle on P¹×P¹ has nonnegative second Chern class, **even if the generating sections fail along divisors**. Indeed saturate any nonzero section (chosen generically nonzero) to a line bundle O(A) inside the bundle with torsion-free quotient. The saturation is a line bundle by the depth lemma, and A is effective because the original section is nonzero. The quotient's reflexive hull is generically generated, with effective determinant B; induct on the rank, adding the nonnegative length of its punctual defect. The Chern formula adds A·B≥0 since effective divisors on P¹×P¹ have nonnegative bidegrees. This proves the claimed positivity and also a,b≥0 (apply generic generation to determinants of the torsion-free quotients and add their effective torsion cycles).

Apply this first with E_L and then E_R using their ch2 identities. Necessarily

    b(a−3) ≥ 0,          a(b−3) ≥ 0.

Since a+b=t>0, neither can be zero: if one were zero the other inequality would be strictly negative. Thus a,b≥3. Hence t≥6. For t=4 this contradicts saturation 12, giving geometric border rank at least 13 across characteristics. At t=6 the inequalities force a=b=3 with no analogous contradiction.

## Appendix: width-one determinant and fibers

At center u_0⊗v_0, use a=u_0v_1,b=u_1v_0,c=u_1v_1 in Q. The two input columns send q to the ordered outputs (0,b∧q) and (a∧q,c∧q); their joint rank is five, with the missing coordinate u_0*⊗(b∧c). Its stabilizer character is U_0*⊗(U/U_0)^2⊗det V, so O_D(3,0) in that ruler ordering. At center u_0v_0+u_1v_1 the first output equation is −c∧q_0+a∧q_1=0 and the second b∧q_0+c∧q_1=0, forcing both q's zero in any characteristic. These two forms exhaust the nonzero projective center orbits. The quadratically homogeneous determinant section has divisor exactly the reduced smooth quadric (degree comparison, also characteristic 2). The cokernel is killed by its equation by adjugate; cokernel fiber rank constant one on the reduced quadric, hence line bundle. With t copies the same conclusion holds blockwise.
