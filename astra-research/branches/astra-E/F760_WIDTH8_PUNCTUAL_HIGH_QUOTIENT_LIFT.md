# F760. A Quot lifting test for the width-eight punctual profile

Private scoped candidate; not a full lower of 25. This lifts the *point-modified subobject*, not a fixed map from its punctured double dual. Assume a hypothetical width-eight geometric saturation and a paired torus-fixed point from F756/F759. On one side suppose the single divisor Γ of class (4,4) lies on a width label with no punctual defect, while the other three nonzero kernel width labels are pure point-ideal labels I_{Z_j}. This places the entire length-four discrepancy on those three high labels (individual Z_j can be empty). If every Z_j imposes independent conditions on H⁰(O_D(2,2)), then this profile is impossible. In the Borel-fixed refinement the point is the unique fixed point, the ideals are monomial in its two ruler coordinates, and the independence test holds except when all length four is on one label with ideal (x⁴,y) or (x,y⁴). Profiles with punctual defect on the big divisor label remain out of scope.

## 1. Special blocks and the test Ext injection

Set U=Λ²Q,V=Q,F_w=U²,G_w=V²,L=O_D(3,0) as F756. The high subobject J₀ is the direct sum of the three P_j=ker(F_w→i_*(L|Z_j)). Its double dual is F_high=F_w^3. The low quotient L₀ is G_w^4 ⊕ P_big, where P_big=ker(F_w→i_*L|Γ). Its small quotient in 0→G_w→P_big→i_*S→0 is S=O_D(−1,−4). K has the usual blockwise maps on high and low, k_high factors through U₀:G_high=G_w³→J₀, and k_low gives the usual all maps from Q to L₀: Hom(Q,P_big)=k² since Hom(Q,i_*S)=0.

We claim
```
Ext¹_X(J₀,L₀) → Ext¹_X(G_high,L₀)  injective.
```
For a target Q, Ext¹(P_j,Q)=Ext¹(F_w,Q)=0 after applying Hom(−,Q) to the punctual quotient, since Ext^s of a finite sheaf against a bundle on smooth P³ vanishes for s<3. For target P_big, use
```
0 → G_w → P_j → i_*(I_{Z_j}⊗L) → 0.
```
Hom(P_j,P_big)=0: a map to F_w extends to the double dual F_w of the source; if it lands in P_big off Z_j, its deviation vanishes everywhere in the pure one-dimensional quotient i_*L|Γ, so Hom(P_j,P_big)=Hom(F_w,P_big)=0. The latter vanishing follows from Hom(U,Q)=0 and H⁰ Q_D(−2,−5)=0. Also Hom(G_w,P_big) has dimension 4. We need Ext¹_X(i_*(I_Z⊗L),P_big) to have exactly dimension 4. Cartier divisor duality applies also with the ideal I_Z, because P_big has no divisor torsion:
```
Ext¹_X(i_*(I_Z⊗L),P_big)=Hom_D(I_Z, P_big|D(−1,2)).
```
Put E=P_big|D(−1,2). From restriction and the Tor sequence, E has torsion O_Γ and its torsion-free quotient B_D is a bundle. Indeed in G_w|D(−1,2) the kernel of K_w on D gives a sub-line O_D (it is L⊗N_D^(−1) before twist), and the injected Tor line O_D(−4,−4) maps into it by the Γ section. Its quotient is O_Γ. Dividing also by this torsion leaves a bundle extension of the remaining locally free quotient of G_w|D(−1,2) and the tail S(−1,2)=O_D(−2,−2). The map of the Tor line is multiplication by Γ by naturality with inclusion S→L in the full width sequence. The F756 computation with initial O_D(−4,−4) and tail O_D(−2,−2) gives h⁰ E=4.

It is enough that Hom_D(I_Z,O_Γ)=Hom_D(O_D,O_Γ). Indeed Hom(I_Z,B_D)=Hom(O_D,B_D) by extension across points into a bundle on the normal surface. The obstruction to lifting such a map from B_D to E lies in Ext¹(O_D,O_Γ) and restricts injectively to Ext¹(I_Z,O_Γ) under the stated Hom equality (exactness for 0→I_Z→O→O_Z→0). A lift from I_Z then comes from a lift from O, up to a map to O_Γ which also extends.

That Hom equality holds under the independent-conditions hypothesis. In the Borel-fixed setting Γ is 4L_u+4L_v with local equation x⁴ y⁴, so Z of length≤4 at p₀ lies on Γ; in general include Z⊂Γ as a hypothesis if its support is not concentrated at such a point. From 0→O_D(−Γ)→O_D→O_Γ→0 and surface duality,
```
Ext¹(O_Z,O_Γ)=Ext²(O_Z,O_D(−Γ)) ≅ H⁰(O_Z(2,2))*,
H¹(O_Γ) ≅ H⁰(O_D(2,2))*.
```
The map between them is dual to global restriction (the following multiplication by Γ on O_Z is zero). The exact sequence for I_Z now gives the Hom equality if restriction is surjective. Thus Ext¹_X(i_*I_Z L,P_big) dimension4, and exactness of Hom(−,P_big) gives the claimed injectivity. This proves it on every high/low block.

## 2. Quot-lift induction (moving punctual high source)

Let H_n=H/ε^nH along the chosen DVR and assume a flat quotient H_n→L_n with flat kernel J_n, compatible at all stages up to n. Seek B_n such that k_high,n−k_low,n B_n lands in J_n. At n=1 this is true with B=0. Lift B_n between fixed source bundles arbitrarily to n+1.

The obstruction to lifting the quotient is the following elementary extension class. Let K=ker(H_{n+1}→L_n) using reduction, and divide K by J₀⊂ε^nH_{n+1}=H₀. The exact sequence
```
0 → L₀ → K/J₀ → J_n → 0
```
is killed by ε^n, because ε^nK reduces into J₀. Its class belongs to Ext¹ over X_n of J_n into L₀, identified with Ext¹ on X₀ of J₀ into L₀ since J_n is flat over the parameter (derived restriction). Compose with the current G_high→J_n induced by the corrected k_high. This extension splits after pullback: k_high,n+1−k_low,n+1B_lift maps into K and supplies the lift to K/J₀. Therefore its class pulls back to zero under U₀ and is zero by §1. A splitting yields J_{n+1} as the preimage of the split section image in K; the sequence gives flatness of high kernel and low quotient by the square-zero flatness criterion (multiplication by ε^n identifies the new kernel layer with J₀, respectively the low layer with L₀). The residual of the corrected k_high,n+1 in the new low quotient lies in ε^n L_{n+1}, so it is a map G_high→L₀. All such maps come from k_low,0 by Hom(Q,L₀) above. Correct B_lift by ε^n to kill it. Induction is compatible. This is a deformation of the high subobject itself, not an assumption that P_j remains its fixed constant sheaf.

We may simultaneously lift the initial inclusion J₀⊂F_high to each J_n→F_high over the artinian base. Its lifting obstruction is in Ext¹_X(J₀,F_high)=0 by the punctual-source exact sequence and Ext¹(F_high,F_high)=0 (as above). At each order injectivity and quotient flatness follow from flatness of source and target and injectivity at the special fiber. Pass to the completed DVR. Grothendieck existence for projective space algebraizes the compatible exact sequences and these compatible morphisms. Thus J_η includes into F_high, with finite (possibly zero) quotient, because the flat quotient has the fixed finite Hilbert polynomial of ⊕L|Z_j. Hence J_η**=F_high. On the other hand J_η includes into H_η=⊕Q/Oa_i, a reflexive sheaf; its inclusion extends through this double dual because the deleted finite locus has codimension≥2 and the target is reflexive. This contradicts Hom(F_high,H_η)=0 as in F756.

No scalar class assumption removes the outstanding slots with defect on the big label or the curvilinear exceptional four-point ideals. This partial case categorization is not a breakthrough notification.
