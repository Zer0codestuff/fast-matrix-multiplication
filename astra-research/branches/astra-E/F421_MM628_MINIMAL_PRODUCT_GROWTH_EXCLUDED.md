# Minimal first-column product growth is impossible for a low-rank 6×2×8 candidate

Over characteristic zero. In the strongly normalized Yang chart, let D be the six-dimensional first-column diagonal ratio family, J the eight-dimensional bottom-input space (which includes the fixed pivot diagonal), and P=DJ. If the **generic** chart has dim P=13, i.e. l=5, then any exact decomposition has at least 90 products. This rules out the entire l=5 branch at hypothetical R=68, independently of its common quotient kernel. It is not a new unconditional lower bound.

## Projective groups are in bijection on both sides

Fix a generic contracted direction t. We can work over an algebraic closure, and assume each input factor of every term is nonzero. Both actual first-column pencil λ_r(t) and actual bottom-right pencil β_r⊥(t) then evaluate to nonzero vectors for all r. Normalizing by the pivot diagonal does not change their projective rays. As in Yang, multiplication μ:D×J→P has no zero divisors. For each coordinate r the restricted functional e_r* on P corresponds under μ* to the pure tensor of the two evaluations (the pivot diagonal cancels between them).

Fix a right evaluation ray [β]. Any P functional corresponding to a tensor with that right ray must annihilate D·ker β. The nonsingular bilinear dimension bound (Yang's growth lemma, or the projective Segre dimension argument after algebraic closure) gives dim(D·ker β)≥6+7−1=12. Its annihilator in P* therefore has dimension at most one. Exchanging D and J likewise shows that a fixed left evaluation ray determines at most one projective P functional. Thus the distinct coordinate groups counted on either side give the same partition. The number g of groups is at least 13 since the coordinate functionals span P*.

## g=13 or 14

Write λ_r(t)=s_r(t) λ_G(t) within each group. By the preceding result, the right evaluation β_r⊥(t) is also proportional to a common β_G(t) on each group. The g pure tensor directions λ_G⊗β_G span a space of dimension exactly 13, because their span is μ*(P*). Exactness in the cross term says

  Σ_G λ_G(t)⊗S_G(t)=0,  S_G(t)=Σ_(r∈G) s_r(t) W_r⊗β_r⊥(t).

Therefore writing S_G=V_G⊗β_G, the tuple of V_G satisfies only the one-dimensional space of relations of these pure directions when g=14 (and the zero space for g=13). In particular all residue output images are in an output line L_t; the g=13 case has all S_G zero. Because the left pencil proportionality is generic, the partition is independent of t off a finite set. For all rank-two left pencils within a group, s_r can be taken constant; for rank-one pencils use a constant λ_G and linear s_r. Thus S_G(t) always has degree at most two. If the common output line is nonzero generically, one fixed generic evaluation S_G(t)y spans it generically, so its coefficient vectors lie in a fixed output space U of dimension at most three. Project away U. All the remaining residues vanish, so the projected decomposition has vanishing generic quadratic moments. To restore the original output, choose a complement to U spanned by 48−dim U vectors of the standard output-coordinate basis, and choose the inverse of the output quotient on this complement. The original output minus its lifted quotient depends on just the dim U omitted standard output entries, each computed by one length-two scalar dot product and multiplied by a fixed correction output vector. These at most 2 dim U terms have identically zero residues. F350 now gives R+2 dim U≥96, so R≥90. The same argument with U=0 gives R≥96 if g=13. The residue argument needs no minimality, since identically zero grouped contributions can just be discarded before counting.

## g≥15

The nonsingular multiplication defines the minimal vector bundle presentation on P(J)=P^7,

  0 → O(-1)^6 → O^13 → E → 0.

For every coordinate β, the P functional annihilating D·ker β induces E restricted to [β=0]→O_[β=0], hence the associated hyperplane is unstable. There are g≥15 distinct unstable hyperplanes. By [Vallès, Théorème 3.1](https://jvalles.perso.univ-pau.fr/mathzeit.pdf), n=7, k=6, the threshold n+k+2=15 implies the Schwarzenberger bundle. The minimal presentation is therefore binary-form multiplication Sym^5 k² × Sym^7 k² → Sym^12 k² (see also [Arrondo, Introduction and §1](https://arxiv.org/pdf/0807.1645)). Every coordinate of μ is a nonzero pure tensor in the dual image of binary multiplication, hence shared evaluation at a point of P¹ as in F338. Choose one coordinate chart avoiding infinity for all these finitely many points. Let T be the corresponding diagonal parameter matrix on all product coordinates.

In those bases, actual first-column row factors are D0 times weighted powers 1,T,…,T^5, with a common nonzero diagonal weight; normalized J has basis given by a fixed diagonal amplitude times 1,T,…,T^7. Consequently P is a fixed diagonal amplitude times span(1,…,T^12) applied to the all-ones vector, and dim(P+TP)≤14. The physical output map W has rank48, and P⊂ker W. Thus

  dim W T(ker W) ≤ (R−48)−13+1 = R−60.

For the same physical output coefficient e_i⊗u_j, use the two original contracted columns. Its preimages have forms T^j X_i and T^i Y_j, respectively, where X_i uses the second-column factor at u_0, and Y_j uses the top B factor at u_j with the fixed first-column amplitude. Their difference lies in ker W. Applying WT to that difference for i<5 and j<7 yields the 35 independent output differences e_i⊗u_(j+1)−e_(i+1)⊗u_j, the edges along disjoint antidiagonal paths. All slots are covered because t is generic for every nonzero B term. Thus R−60≥35, even R≥95 in this branch.

This completes exclusion of generic l=5 at low rank. The argument does **not** exclude l≥6 and does not change the unconditional benchmark 68 from Justus42 stage17. Yang growth source: [Yang, v3, §4 and Lemma 8](https://arxiv.org/html/2609.14393v3).
