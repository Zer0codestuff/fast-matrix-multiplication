# F825. Complete nonzero-overlap test for a single B cut and a single C cut

Private candidate. Let full M_t=⟨2,2,t⟩ have one nonzero vector b quotiented out on B and one vector c on C; no physical-rank restriction on these cut vectors. Let S be their 2-by-2 short physical overlap after width contraction, in the F807 convention. If S≠0 and t is even, then the masked geometric border rank is at least 3t−1 in every characteristic. Thus at t=8, any two distinct term cuts with S≠0 contradict a length-24 arc, since removing two terms leaves border≤22 whereas the mask has border≥23. This is stronger than the paired 2+2 or asymmetric 2+1 tests whenever nonzero overlap is already visible at the individual limiting rays. It does NOT force such a pair in all arcs.

## 1. Invertible overlap

Take short basis (a,b0,c0,d)=(x11,x12,x21,x22), using b0,c0 here to avoid confusing these short vectors with the cuts. Normalize S=I_2 by fixed physical gauges. At the invertible center a+λd choose projected basis (b0,c0,d). For input vectors x0=(p,q,r),x1=(s,u,v), one full native width has the two output wedges

    (−s, λp, λq+v),   (q, r−s, −u).

The intersection relevant to the masked nullity is the inverse on a removed C wedge w=(U,V,W), and then contraction into the cut B. Because S=I this is the sum of the x0 solution for output (w,0) and the x1 solution for output (0,w): (V/λ,−W,−(1+λ)U). For λ≠0,−1 this is invertible, including over the algebraic closure of characteristic two. Hence the masked rank reaches 6t−3 and border is at least 3t−1.

## 2. Rank-one overlap and the actual kernel twist

Put S=E11 by fixed physical gauges. In the actual ordered convention the native projected one-width map is

    (x0,x1) ↦ (a∧x0+c0∧x1, b0∧x0+d∧x1).

At any invertible center it is invertible. The intersection determining the masked nullity sends a removed C wedge w into the first physical B input x0 of the inverse at output (w,0), because S=E11. For x0=0 the second native output equation gives d∧x1=0. The projected d is nonzero off the rank-one quadric, so x1∝d and w∝c0∧d. This projected wedge is nonzero off D because its fixed short input-row plane consists entirely of rank-one matrices. Thus the masked nullity is exactly one off D.

More strongly the inverse lift of this w is regular. Write the two physical output components of the C cut in width k as C_k1,C_k2. Define u in the full native source by first physical input zero in every width, second physical input C_k1 d−C_k2 c0. Directly its native output is C cut ⊗ (c0∧d); contraction against the deleted B vanishes because S_21=S_22=0. So u is an actual section of the retained source in the masked kernel. At least one of its components is a nonzero constant short vector projected into Q, and such a component vanishes only at its one projective center. Hence the section has no divisorial zeros. Its image O is the actual kernel: it agrees off D, the kernel of a morphism to a bundle is reflexive by depth, and the O injection and kernel agree in all codimension-one lattices. No generic normalization requiring a pole along D is used.

The twisted dual masked cokernel therefore has torsion-free hull O(1), via evaluation on u. The torsion-free quotient is exactly the image of this evaluation: it has rank one, the kernel inside the native cokernel has rank zero, and no divisorial zeros of u imply first Chern degree 1. It may fail to be locally free at the projector's finite center, immaterial here.

## 3. Saturated parity

The generic masked wedge rank in this rank-one-overlap case is 6t−4. If its geometric border were no more than 3t−2, it would equal 3t−2 by this rank. On the right twisted dual, generic term image sheaves then inject as a direct sum (full saturated rank); the exact one-term image class is [Q]−[O] by the scalar wedge sequence. Take the flat ambient Quot along a genuine arc. Its special right quotient has total rank one and first Chern degree

    2(2t−1) − (3t−2) = t.

It is a quotient of the actual native right cokernel; on torsion-free quotients the induced equal-rank surjection is an isomorphism (kernel is a rank-zero subobject of a torsion-free sheaf). By §2 this contributes first Chern degree 1. The remaining torsion is a quotient of the native torsion: once the two torsion-free quotients are identified, every preimage of a torsion element has zero image in the torsion-free quotient. Its whole divisorial support lies on D, since the rank off D is constantly maximal for this native mask. Thus t−1 is a nonnegative even number (the q divisor has degree 2). For t even this is impossible, proving the bound.

For S=0 the inverse intersection is identically zero and the argument does not apply; F821 covers some of those zero overlaps but not all. In particular exact higher-budget coalescent arcs can have all distinct-head overlaps zero (F808); this note supplies a stringent necessary condition on any full-width-eight saturation, not a sufficient exclusion of all coalescence.
