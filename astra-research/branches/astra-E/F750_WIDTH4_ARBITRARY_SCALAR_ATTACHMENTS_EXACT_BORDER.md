# F750. Exact width-four border rank with an arbitrary scalar payload

Private theorem candidate for quick independent check. Let A be the 4-dimensional short leg of the full M=⟨2,2,4⟩ tensor. For any m≥0 and arbitrary nonzero a_1,…,a_m∈A, extend the other two legs by disjoint basis vectors b_j,c_j and form
```
T = M + Σ_(j=1)^m a_j⊗b_j⊗c_j.
```
Then the geometric border rank of T is **13+m in every characteristic**. No independence or rank-one-as-2×2-matrix assumption is made on the a_j. In particular the ordinary three-leg direct sum of M with an independent tensor of size m has geometric border rank 13+m (map its added first-leg basis to arbitrary nonzero a_j for the lower). This is a concrete family, not a proof of additivity with a rank-one summand for arbitrary tensors. It states geometric border rank, not ordinary rank or exponent.

More generally if M=⟨2,2,t⟩, an equal-rank projected Koszul saturation of T at 3t+m needs t even and t≥6. This is +1 over the usual Koszul lower at odd t and t=2,4 even after the scalar terms are attached. For widths at which a known border upper 3t+1 exists it gives exact additivity in this family (with the upper's field scope). The width-four upper comes from the independent old integral Laurent tape plus m exact scalar products, F748/C982.

## 1. Both supported Quot classes survive after subtracting the spectators

Use X=P³ and Q as in F747. The total projected degree-one wedge K₀ is the direct sum of K_M and m scalar wedge maps Q→Λ²Q. It has generic rank 2(3t+m). Suppose border rank 3t+m and use the simultaneous flat Quot limits from a generic termwise approximation over one DVR. Individual term images and twisted dual images both have the exact K-class [Q]−[O] from F747. The box is rectangular at the sheaf level because scalar blocks have one extra unused input/output dimension; no invertibility of the full matrix will be assumed.

For a nonzero scalar first factor a_j, the section of Q has one regular zero at its center [a_j]. The Koszul sequence gives that the cokernel of scalar Q→Λ²Q is torsion-free (it is the image of the next wedge into det Q), with exact K-class [Λ²Q]−[Q]+[O]. The dual scalar wedge twisted by O(1) has the same property. Coker K₀ is therefore a direct sum S_out ⊕ i_*L^t, S_out torsion-free of rank m and L=O_D(3,0). There is an analogous dual decomposition using the appropriate twist.

The special limiting quotient of F has rank m and is a quotient of coker K₀. Its torsion-free quotient is reached by S_out alone and S_out surjects onto it with the same rank. An equal-rank surjection between torsion-free sheaves is an isomorphism, so S_out itself embeds as a section of that torsion-free quotient. Consequently the remaining quotient is i_*D_L, supported on the reduced quadric, and the kernel of coker K₀→limiting quotient is a subsheaf S of L^t alone. Subtract the exact spectator K-classes; one gets exactly the original active class in F747. Do the same for the dual twist. Therefore the normalized active D_L,D_R yield actual quotients E_L,E_R of O_D^t, each with a+b=t and ch₂(E_L)=−3b_L, ch₂(E_R)=−3a_R. This part is the exact-K version of the rank splitting from F717, simultaneous on both sides.

## 2. Reflexive equality of the total image pair without invertibility

Let H⊂F and H'⊂G* denote the torsion-free kernels of the flat limiting-quotient families on the total space over the DVR. The generic maps of the 3t+m terms each have rank2 and their direct sum image is injected, since the rank-attaining K has 2(3t+m) at the generic center. Both H,H' are reflexive by the same depth proof as in F747. The map G→H is generically surjective, so it induces an injection H*→G*. As before H' equals this image at horizontal codimension one: away from the term centers, use the direct sum of the term image bundles, with exact dual row identification. At the generic point of the special fiber, K₀ has the same rank as K at the generic center. A maximal-rank minor is a unit in the local DVR; with row/column elimination the image of K and the image of K* are direct summands, since the residual Schur block is zero over the fraction field and thus zero. They agree with H,H' respectively there, as saturating an equal-rank image contained in a flat quotient family must give the same summand. It follows that H'=im(H*→G*) in every local ring by reflexive equality from codimension one. This handles the only generic step in F747 that used invertibility of K₀.

## 3. On the curve loci, quotient out the free special-fiber kernel

Fix the generic point of any irreducible curve on D. All scalar centers are closed points of X and hence absent at this point. Over R₀, the local regular ring of the special fiber there, the scalar kernel Kers=ker K₀ is free and a direct summand of G (constant-rank scalar blocks in this local ring). Define G_red=G/Kers, still free, with the exact sequence
```
0 → G_red → H₀ → i_*S → 0.
```
This follows from the kernel identification in §1. The local Ext base-change proof for H is unchanged: at the local three-dimensional total ring H is reflexive of projective dimension≤1, M_loc=Ext¹(H,R) finite length; the first gap is M_loc/εM_loc and the dual specialization gap is M_loc[ε]. The left Ext² computation ignores the free spectator cokernel and measures the divisorial torsion of D_L. The image B'=im(H₀*→G*) lies inside G_red* because it annihilates Kers. It contains H'_0 with difference M_loc[ε] as before. Now
```
G_red*/B' ↪ Ext¹_R₀(i_*S,R₀),
```
which is free over the DVR of D, since S is a subsheaf of L^t. The remaining spectator quotient G*/G_red* is free over R₀. Therefore the active torsion-supported D_R^raw is exactly G_red*/H'_0 at this point (the kernel of projection onto the free spectator quotient), and its divisorial torsion length is length(M_loc[ε]), equal to the left length. To justify the support assertion directly, G_red*/H'_0 has zero generic rank over R₀ and quotient by it is free; by §1 all torsion over R₀ is already supported on the reduced D.

Under this identification the right free quotient is the image of Ext¹_R₀(i_*L^t,R₀)→Ext¹_R₀(i_*S,R₀). Indeed replace G by G_red in both sequences of F747 §4; the top one now has coker S_out⊕i_*L^t, and the spectator summand has zero Ext¹ because it is free at this point. Thus the same canonical codimension-one normalized determinant argument gives c₁(E_L)=c₁(E_R)=(a,b). The effective determinant and c₂ positivity give b(a−3)≥0 and a(b−3)≥0. Since a+b=t>0, a,b≥3, so saturation is impossible at t=4. This proves ≥13+m; the literal upper completes equality.

## Prior and scope

F717 already proves parity and other leading Chow/K congruence obstructions survive scalar attachments, but not the paired even-width-four exclusion. On arbitrary tensors the border-rank additivity conjecture with a rank-one summand has been posed independently; e.g. [Jianze Li, arXiv:2610.24982](https://arxiv.org/abs/2610.24982) §2.3 states the open rank-one question and Theorem 2.7 handles a complex Hankel summand with a partner of border rank ≤3 or symmetric partner in ≤5 essential variables. Our proof is for this matrix-multiplication family, and moreover for arbitrary scalar reuse of the short leg; it does not assert arbitrary third-order additivity or claim absolute priority. The argument works verbatim for a spectator sub-tensor in separate other legs if both reduced scalar-style cokernels are torsion-free and locally free in codimension two along the quadric, the leading projected wedge rank is twice its exact rank, and the corresponding exact class cancels by that term witness.
