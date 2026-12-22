# F821. Separated opposite corners: parity, paired positivity, and width-eight border ≥22

Private candidate for adversarial audit. Let T_t be full ⟨2,2,t⟩ with ONE scalar B input entry on width i and ONE scalar C output entry on a DIFFERENT width j removed. This is equivalent to rank-one B and C cut vectors whose shared-width contraction is zero. Then

    geometric border rank(T_t) ≥ 3t−2

in every characteristic for all odd t≥3 and t=2,4,6,8. For t=4 this rules out the rank9 two-mask leaf that could have glued two known rank8 leaves into a rank25 full width-eight tape. For t=8 this is a masked lower 22, NOT a lower of 25 on full width eight. Outside those widths only the generic Koszul bound 3t−3 is claimed here.

## 1. Left and right sheaves and the saturated Chern classes

Put n=t−2. The tensor is full M_n plus two **separate** rectangular spectators, one a single B input with two C outputs and the other its dual. The first spectator lives on a rank-one ruler ℓ_R of the short quadric; the second on the opposite ruler ℓ_L. Its native third-wedge map Q→(Λ²Q)^2 has generic rank 3 and torsion-free cokernel S, with S**=O(1)^3 and swapped twisted cokernel O_ℓ (C1037, exact local calculation including char2). In the left orientation the native coker is

    S_left ⊕ O_{ℓ_L} ⊕ i_*L^n,

and the paired coker S_right ⊕ O_{ℓ_R} ⊕ i_*L'^n, with L=O_D(3,0), L'=O_D(0,3). To fix orientation, first ruler coordinate is the old physical output-column factor, second is the old physical input-row factor on D. The **left removed-output** spectator has its short a,b varying in the input-row factor at fixed output, so ℓ_L has class (1,0), L|ℓ_L=O. The right pair reverses this: ℓ_R=(0,1), L'|ℓ_R=O. One may verify the convention in a single native-width wedge: at a rank-one center u⊗v (physical input u, output v), the residual output vector is in C/kv and the two-dimensional wedge uses the remaining short directions after quotient by the native other-row wedge. Its degree 3 moves with v, not u.

The generic projected wedge rank is 6n+6=2(3t−3). At putative equality r=3t−3=3n+3 genuine term images saturate and have K-class r([Q]−[O]) on both sides. Use the paired total proper Quot and reflexive image identity exactly as in F750, since a unit maximal minor on the vertical generic point suffices. The equal-rank argument recovers the full torsion-free spectator S on each side as the torsion-free quotient. Thus the active supported Quot comes from O_ℓ ⊕ a sum of n native width lines. Its K-class is

    (2n+3)[Λ²Q]−(3n+3)([Q]−[O])−(2[Λ²Q]−[Q])
    = [usual full M_n active class] + [O_ℓ].

This follows from [Λ²Q]−2[Q]+3[O]=[O_ℓ], e.g. expand Euler and the Koszul sequence of a line (valid in K(P³), not only in degrees ≤2).

Normalize on D by the native line L respectively L'. Since L|ℓ_L and L'|ℓ_R are trivial, these normalized E_L,E_R are actual quotients of O_D^n⊕O_ℓ, hence quotients of O_D^(n+1). Their rank is n/2 so an odd t is excluded. On the left c1=(a_L,b_L) with a_L+b_L=n+1, ch2=−3b_L (adding O_{ℓ_L} shifts just a by one and ch2 by zero). On the right c1=(a_R,b_R), sum n+1, ch2=−3a_R. No assumption that the actual Quot retains the separate O_ℓ summand is used in this class computation.

## 2. Paired torsion comparison, including the exceptional spectator rulers

Fix the simultaneous paired proper fiber by the width torus with distinct characters on all n old widths and both masked widths; the tensor is invariant. Choose a genuine DVR lift to that fixed point (same proper construction as F756). This gives blockwise splitting at the special fiber ONLY; the total arc need not be equivariant. On each ordinary width, the active normalized quotient of O_D is either O_D (if rank one) or torsion. Thus each normalized torsion-free part has determinant zero. It suffices to compare the total divisorial torsion lengths on D curve-by-curve, including the two spectator rulers.

At a generic point of a curve in D the total H is reflexive over regular dimension 3, hence pd≤1. For M=Ext¹(H,R) the same UCT identity as F747 gives length(M/ε)=length(M[ε]); the latter is the gap between image H0* and H'_0 inside G*, by canonical paired reflexive equality and ε-flat Quot. The map H0*→G* remains injective since the native G→H0 has full *image* rank generically on X. Compute these two lengths from the special **block** decompositions as follows:

* At the old widths, if the left H0 is the ideal (z,g) in the one native residual row (times locally free summands), Ext¹ has length equal to its torsion quotient on D; its paired image H0* sits as the usual diagonal z or full lattice, and the gap with H'_0 is exactly the right torsion quotient. This is the ordinary F747 local formula, directly blockwise.
* The left larger rank-three torsion-free spectator always survives in the Quot as S, and H0 on that width is exactly its native image Q, locally free. It contributes no Ext¹ on the left. At the generic point of its own ruler ℓ_R, the paired output H0* is the entire right ambient (Q^*, up to twist) because the source Q→H0 is an abstract isomorphism. The paired gap there therefore counts precisely the right O_{ℓ_R} residual if retained, zero otherwise.
* On the opposite masked width, at its own ruler ℓ_L, eliminate the two unit pivots of the native map. The remaining matrix is a row (z,s,0,0), where (z,s) is the local ideal of ℓ_L, by the same direct C1037 computation. Left H0 in its residual row is (z,s) if the O_{ℓ_L} quotient survives there, otherwise the whole ring. Ext¹ gives length 1 or 0 accordingly. Both forms of H0 have the identical paired image of their dual, namely the primitive row-transpose (z,s,0,0), since Hom((z,s),R0)=R0 in the special regular local dimension-two ring. This is exactly H'_0 there, as the right torsion-free spectator S survives; hence no right gap comes from this width. Away from the ruler it is the ordinary unit-rank calculation.

The two rulers have different generic points. Adding these contributions and comparing the lengths gives equality of the normalized total divisorial torsion, and hence c1(E_L)=c1(E_R)=(a,b). Positivity F747 §5 gives b(a−3)≥0, a(b−3)≥0. Since a+b=n+1>0, both a,b≥3. For even t≤6 this is impossible.

## 3. Width eight equality forces an additional full Λ²Q summand

At t=8 one has n=6, a+b=7. Swap sides if necessary, so (a,b)=(3,4). Equality in the left positivity forces the kernel S0 of O_D^(n+1)→E_L to be locally free (no punctual defect) and c2(S0*)=0. This source is the composition O_D^n⊕O_D→O_D^n⊕O_{ℓ_L}→E_L, and is torus-split. Its extra-slot kernel would be O_D(-1,0) if the quotient on ℓ_L survives generically. If the quotient there is nonzero only at points, its kernel is a nontrivial point ideal, prohibited by local freeness. If the full O_{ℓ_L} survives, c2>0 by the weighted cross term with the b=4 degree on ordinary slots; indeed the extra slot contributes (1,0), all others are effective, and b=4. Therefore O_{ℓ_L} is killed, and the extra kernel slot is full O_D.

On the n old slots S0 has rank three; the multi-slot cross c2 formula with total (3,4) puts both positive degrees on a single major old width, of class (3,4), and the other two nonzero old slots are full. Consequently special H0 has TWO full old widths (four individual Λ²Q copies) plus **one full Λ²Q** on the left output-single masked width. Let F_high be these five copies. G_high consists of the four ordinary corresponding Q sources and the two Q sources of that masked width. The actual special G_high map on the fifth target is the crossed rectangular spectator row K_op=(a∧,b∧), where a,b span the short ruler ℓ_L. The remaining left blocks are ordinary Q's, a plain input-single spectator Q, and one major P with
0→Q²→P→i_*O_D(0,-4)→0.
There is no other target summand. Hom spanning of F756 holds as stated: arbitrary G_high→F_high maps come from F_high inclusion, and every Hom(Q,low) is native since Hom(Q,i_*O(0,-4))=0.

For old high precomposition the F756 Ext test on P is unchanged: Ext¹(i_*L,P)=H⁰_D(P|D(-1,2)) has dimension four (initial O_D(-3,-4), final O_D(-1,-2) in the Tor sequence). Hom(Λ²Q,P)=0 and Hom(Q²,P)=4. The other targets have Ext¹(Λ²Q,−)=0. The extra rectangle needs the injectivity below; simply dropping its kernel O³ would NOT give this injection.

## 4. Exact extra Ext test on the full output-single masked width

Let U=Λ²Q. For P as above, Ext¹(U,P) and Ext¹(Q,P) identify with H¹_D(U*⊗O(0,-4)) and H¹_D(Q*⊗O(0,-4)), respectively, because the Hom-bundle cohomology of the intervening Q² in positive degrees 1,2 vanishes by Euler. Write u=(s,t) for the first ruler variable, v=(r,q) for the second, so the center short vector is α=s E(v)+t F(v) in the fixed four-dimensional head, with E(v)=(r,q,0,0), F(v)=(0,0,r,q). The spectator ruler is fixed u=e0 and v free; choose its spanning physical short vectors a=e1,b=e2. Euler identifies

    H¹_D(U*⊗O(0,-4)) = H¹_D(Q_D(-1,-5))
                     ≅ H²_D(O_D(-2,-6)).

Indeed the middle O_D(-1,-5)^4 is acyclic. The target H¹_D(Q_D*⊗O(0,-4)) injects into H¹_D(O_D(0,-4)^4) because H⁰ of the Euler target O_D(1,-3) is zero.

In these coordinates precomposition by the wedge a∧ induces the map Q_D(-1,-1)→Q_D* given, up to determinant sign, by x↦det(α,a,x,·). To compute its action on cohomology, take the standard product Čech representative η=(st)^(-1) η_v of H²(O(-2,-6)). In the connecting Euler resolution αη has one summand sEη supported on the t-chart and one tFη on the s-chart. Use their signed difference as the lift x. Applying the determinant gives the same function on the two charts, namely st det(F,a,E,·) η, so the image representative on the v-overlap is det(F,a,E,·) η_v. For a=e1 its nonzero ordinary coefficient maps are multiplication by ±rq and ±q². For b=e2 they are multiplication by ±r² and ±rq. Jointly these maps out of H¹(P¹,O(-6)) have zero common kernel: Serre duality pairs them with multiplication by r²,rq,q² times H⁰(O(2)), spanning all H⁰(O(4)). All computations are characteristic free, including the two-by-two wedge signs in characteristic two.

Thus Ext¹(U,P)→Ext¹(Q²,P) under the actual masked spectator row is injective. This is the required additional F756 Ext test (for both major orientations swap accordingly). The compatible formal lift of all of F_high, correcting by G_low as before, would give a nonzero morphism U→generic direct term-image Q/Oa, impossible. Therefore saturation is excluded at t8 as well.

## Scope

This proof transfers through exact same-width coordinate isometries and any separated rank-one B,C cuts with zero width pairing. It does not cover arbitrary two-cuts of rank-two cut vectors, nor replace the required good limiting subspace in the full width-eight problem. The t8 formal portion is new and should be audited independently; C1037 supplied the rectangular spectator sheaves, not this paired/masked theorem.
