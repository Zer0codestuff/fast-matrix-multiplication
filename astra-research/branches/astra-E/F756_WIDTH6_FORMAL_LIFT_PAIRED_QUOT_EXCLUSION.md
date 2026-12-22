# F756. Formal lifting excludes geometric border rank 18 of full ⟨2,2,6⟩

Private candidate for adversarial audit, independent of any proposed stronger upper. Over the algebraic closure of any field the full tensor ⟨2,2,6⟩ has geometric border rank at least 19. This concerns geometric border rank, not ordinary rank, the masked product, or the full even-width conjecture. The crucial new argument is a compatible formal lifting with a varying auxiliary map, not an assumed simultaneous dualization, a Cartier-center argument, or an inference from infinitesimal rigidity alone.

## 1. Torus-fixed quotient of equality type

Suppose there is a saturated 18-term degeneration, and take the simultaneous Quot compactification of F747. More explicitly take the closure of the generic termwise data (tensor value together with both term-image Quot points) in tensor space times the proper products of the two Quot schemes of the fixed bundles. On the nonempty open of exact termwise data with invertible generic Koszul wedge, the sheaf Quot families give the indicated points (one can restrict to a dense flat open of the decomposition parameter space). F747 gives a nonempty proper fiber over M=⟨2,2,6⟩. The width torus of GL(W), dim W=6, acts trivially on M and on the center variety X=P³ and with distinct characters on the six width summands of both exterior bundles. The nonempty proper fiber has a fixed point (torus case of the Borel fixed-point theorem). Choose a DVR approximation to that fixed point with generic data still a genuine 18-term sum and with both specified Quot points as limits. This uses curve selection in the closure of the generic parameter graph (or its finite normalization/base extension), not an assumption that the DVR family is equivariant.

By F747 the two normalized special quotients on D=P¹×P¹ have c₁=(a,b), a+b=6, b(a−3)≥0 and a(b−3)≥0, so a=b=3. Their kernels K_L,K_R in O_D^6 have c₂(K_i*)=0 and length(K_i**/K_i)=0. Consider only the left quotient to describe its image H₀ in F. The torus fixes K_L and acts trivially on the base, so K_L splits into its coordinate rank-one subsheaves of O_D in the width characters, exactly three nonzero (rank3). They are line bundles O_D(−a_i,−b_i) since K_L is locally free, and a_i,b_i≥0 by the actual inclusions in O_D. The total (a,b)=(3,3) and c₂(K_L*)=Σ_(i<j)(a_i b_j+a_j b_i)=0 force both positive totals to lie on the same unique width label. Hence two kernel entries are the entire O_D on their labels, one is O_D(−Γ) where Γ is an actual effective Cartier divisor of class (3,3), and three are zero. No restriction on singularities or decomposition of Γ is needed.

Write P³ bundles V=Q, U=Λ²Q and for one ordinary width let G_w=V², F_w=U². Its matrix K_w:G_w→F_w is injective as a sheaf with coker i_*L, L=O_D(3,0). The fixed H₀ in F has the direct width decomposition
```
H₀ = F_high ⊕ G_plain ⊕ P,
F_high = F_w^⊕2 = U^4,
G_plain = G_w^⊕3 = V^6   (embedded by the original width maps),
P = ker(F_w → i_* (L|Γ)).
```
Here P sits in an exact sequence
```
0 → G_w → P → i_*S → 0,       S=L(−Γ)=O_D(0,−3).
```
In the actual factorization k:G→H over the DVR from F747, split the fixed domain by these width labels using G_high=G_w^⊕2 and G_low=G_w^⊕4. At the special fiber k_high=j₀ K_high, K_high the direct pair of two K_w and j₀ inclusion of F_high, while k_low is the identity into G_plain and the displayed map G_w→P on the last width. All these statements are as subobjects/morphisms, not mere abstract class equalities.

## 2. Two exact lifting tests

We use Hom/Ext of coherent sheaves on the special P³. They can all be computed from the universal sequence 0→O(−1)→O^4→Q→0, Euler duality, and line-bundle cohomology on projective spaces; all characteristics work. With U=Q*(1), V=Q:
```
Hom(V,V)=k,  Ext¹(V,V)=Ext¹(U,U)=0,
Hom(U,V)=Ext¹(U,V)=0,  Ext¹(U,O)=0.
```
For the last two, use U*=Q(−1) and the tensor of the universal sequence with Q(−1), noting Q(−1),Q(−2) acyclic. For the first two, the dual Euler sequence tensored by Q gives 0→Q*⊗Q→Q^4→Q(1)→0; the map H⁰(Q)^4→H⁰(Q(1)) surjects (the standard 16 products, modulo the Euler relation), giving h⁰=1 and h¹=0.

**Hom spanning.** Hom(V,P)=k², with that space spanned exactly by the inclusion of G_w=V². Indeed Hom(V,i_*S)=H⁰_D(Q_D*⊗O_D(0,−3))=0, because Q_D* embeds in O_D^4. Thus every map G_high→H₀ is a sum j₀A+k_low,0 B with A:G_high→F_high, B:G_high→G_low. This is simply the above split H₀ and all copies of Q in the complement accounted for.

**Injective Ext pullback.** Precomposition by K_high gives
```
Ext¹(F_high,H₀) → Ext¹(G_high,H₀)    injective.
```
For target F_high or G_plain, the source Ext vanishes by the bundle identities. For target P reduce to one width. Hom(F_w,P)=0: Hom(U,G_w)=0 and Hom(U,i_*S)=H⁰_D(Q_D(−1,−4))=0, by the Euler sequence on D (twisted source O(−2,−5) has h¹=0; target O(−1,−4)^4 has h⁰=0). Hom(G_w,P) has dimension 4 by the Hom computation.

We claim Ext¹_X(i_*L,P) also has dimension 4. The equation of D is a nonzerodivisor on P (P is a subsheaf of a bundle), hence along D the regular immersion dual formula gives Ext¹_X(i_*L,P)= Hom_D(L,P|D ⊗ N_D)=H⁰_D(P|D(−1,2)), with no contribution from Hom on X (torsion versus torsion-free). For an elementary check on local Ext, use a length-one resolution of the line on the Cartier divisor; multiplication by its equation is injective, so the sole Ext sheaf is the indicated normal twist, and the local-to-global spectral sequence has only this row. Restrict 0→G_w→P→i_*S→0 to D and twist by (−1,2). It yields
```
0 → O_D(−3,−3) → G_w|D(−1,2)
  → P|D(−1,2) → O_D(−1,−1) → 0.
```
The initial Tor term is S⊗N_D^(−1) with the stated twist, since P and G_w have no divisor torsion. H⁰ and H¹ of O_D(−3,−3) vanish; O_D(−1,−1) is acyclic. Finally Euler gives h⁰ Q_D(−1,2)=h¹ O_D(−2,1)=2 (both H⁰/H¹ of O_D(−1,2)^4 vanish). This proves the claimed dimension 4. Now apply Hom(−,P) to 0→G_w→F_w→i_*L→0. Hom(F_w,P)=0 so Hom(G_w,P) injects into Ext¹(i_*L,P), and equal dimension 4 makes it an isomorphism. Exactness then gives the sought injectivity of Ext¹(F_w,P)→Ext¹(G_w,P).

## 3. Formal induction that respects the lift of the genuine factorization

Over the DVR write H_n=H/ε^nH. Construct morphisms j_n:F_high→H_n, A_n:G_high→F_high, B_n:G_high→G_low (the latter two over R/(ε^n)) satisfying
```
k_high,n = j_n A_n + k_low,n B_n .
```
They are compatible under reductions. At n=1 use j₀,K_high,0. Assume given mod ε^n. Lift A_n and B_n arbitrarily to n+1: Hom for the two fixed source/target bundles is a fixed k-vector space after base extension, so lifts exist. Then k_high,n+1−k_low,n+1 times the tentative B is a lift of j_n A_n. By flatness of H, 0→H₀→H_{n+1}→H_n→0 is exact (the kernel is ε^nH/ε^(n+1)H). Naturality of its connecting Hom obstruction says that the obstruction to lifting j_n, in Ext¹(F_high,H₀), vanishes after precomposing with the reduction A_1=K_high, since its composition already has the displayed lift. By Ext injectivity it is zero, so lift j_n. The remaining residual is ε^n times an actual map G_high→H₀. By Hom spanning write it j₀A+k_low,0 B, and correct the two tentative fixed-domain maps by ε^n to enforce the equation. This proves induction at each order; one must correct both maps, not assume the initial K_high map and chosen lifts are fixed at higher order.

## 4. Contradiction with the generic decomp

Over the fraction field, H is exactly the direct sum of the 18 term image sheaves Q/Oa_i, from generic rank saturation. For every i, Hom(U,Q/Oa_i)=0: in 0→O→Q→Q/Oa_i→0, use Hom(U,Q)=0 and Ext¹(U,O)=0 above. Thus Hom(F_high,H) vanishes generically, and globally over the DVR it is zero because H is flat (no DVR torsion). No nonzero compatible system j_n can then exist. For specificity, apply the exact multiplication-by-ε^n sequence to the coherent sheaf F_high*⊗H; if its H⁰ is zero, H⁰(F_high*⊗H_n) identifies with the ε^n-kernel of its finite R-module H¹. Under reduction from n+1 to n this kernel map is multiplication by ε, by the natural connecting diagram. Its inverse limit is zero because the torsion of a finite DVR module has bounded exponent. But j_n were compatible with nonzero j₀. Contradiction.

The method rules out any hypothetical degeneration with the described special two full width blocks; the torus-fixed paired equality forces just this shape at width six. Unlike F749 or F752, this argument does not bound term pole order, require Cartier horizontal centers, assume divisorial torsion disappears, or lift a generic bundle decomposition term by term. No t≥8 conclusion is claimed here.
