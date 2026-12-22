# F790. A second Grassmannian compactification of a saturated full short-width degeneration

Private exact necessity/proof route, not a new lower bound. This comes from simultaneous commutator compression (F735), not the universal Koszul determinant on P³. The new ambient parameter space is P² of contractions modulo the identity, and its spectral double cover is again a smooth quadric. It recovers the parity obstruction in either characteristic, but does not yet exclude even width.

## 1. Constant-rank defect bundle in the generic approximation

Work over an algebraically closed field and write V=k²⊗k^t. Suppose border rank 3t for the full <2,2,t>. Choose a genuine length-3t DVR approximation for which contraction at I is invertible and all the 3t term coefficients in this contraction are nonzero generically. These are dense open constraints on the term graph (the target contraction itself is invertible). By absorbing the reference weights and identifying source/output through this invertible contraction, write every generic normalized slice as
\[
  W = P D_W Q,\qquad P Q=I_V
\]
where the diagonal D_W depends linearly on the slice coefficients. Let E=ker P, of dimension t, with projection \(\Pi=I-QP\). The complementary two maps
\[
  F_W=P D_W|_E,\qquad G_W=\Pi D_W Q
\]
were already implicit in the elementary Strassen commutator proof. In particular
\[
 [W,Z]=F_Z G_W-F_W G_Z .
\]
For a given nonzero class W mod I, there is some class Z for which [W,Z] is invertible at the target. Indeed, for any nonscalar 2×2 matrix W, its Jordan normal form is either diagonal with unequal entries (take Z exchanged across both entries) or a Jordan block (take Z opposite its nilpotent). These witnesses give invertible 2×2 commutators in every characteristic. They remain invertible when tensored with I_t.

In the complete family, let the bad locus in P² be where the polynomial coefficients in Z of \(\det[W,Z]\) all vanish. This is a closed subset and projective over the DVR. The preceding argument says its special fiber is empty, hence its generic fiber is empty by properness. This is why the generic maps are valid over **all** geometric W, not just a dense set:
\[
 F:E\otimes\mathcal O_{P^2}(-1)\longrightarrow V\otimes\mathcal O_{P^2}
\]
is an everywhere injective subbundle map. In fact rank of [W,Z] 2t forces the column sum of F_W,F_Z to be a direct sum of two t-spaces, and their companion rows to be independent. The matrices G_W dually give an everywhere surjective bundle map onto \(E\otimes\mathcal O(1)\). Thus their special Quot limits have fixed exact K-classes; do not assume the special quotient by F stays locally free or torsion-free.

## 2. Target invariant spectral subsheaf

The generic subspace \(M_W=\mathrm{im}F_W\) is invariant under \([W,T][W,Z]^{-1}\) whenever the latter makes sense. If y∈M_W and x=[W,Z]^{-1}y, then \(G_W x=0\), since the coefficient in the complementary \(\mathrm{im}F_Z\) must be zero and F_Z is injective. Hence \([W,T]x=-F_W G_T x\in M_W\). Subbundle invariance is a closed condition in the Grassmannian. Extend F by a flat Quot limit; at the generic point of P² special, the limiting inclusion has rank t (flat quotient and constant generic rank), and the ratio identities specialize wherever the commutator is invertible. Although the approximants do not satisfy WZ often lying in the original normalized slice span, at the **target** WZ always does; locally take T to be that target class, with its coefficients lifted as local functions. Since \([W,WZ]=W[W,Z]\), the remaining condition is exactly \(W M_W\subseteq M_W\). It extends to the entire special subsheaf \(M\subseteq V\otimes\mathcal O\), as a map \(M\to(V/M)(1)\), on the open where \(V/M\) is torsion-free. Globally, if the quotient has torsion, it always extends to the saturation \(\widetilde M\): the map into \(V/\widetilde M\) is generically zero and the latter is torsion-free. No equality of the K-classes of M and \(\widetilde M\) is asserted.

Take W=[[z,x],[y,0]] as projective coordinates on the complement of the identity (any characteristic). Then W²=z W+xy I, so \(\widetilde M\) is a module over the finite cover
\[
  Y:\ T^2-zT-xy=0
\]
of P². This is the smooth quadric P¹×P¹ over every field after extension, via the change A=T,B=T−z so AB−xy=0; projection forgets T. The fraction field of Y has degree two over that of P²: the displayed smooth quadric is integral and the equation is monic of degree two on affine charts. Therefore the original t-dimensional special subspace over the function field has even dimension. This gives another argument for the odd-width saturation impossibility, without any higher-codimension determinant calculation.

## 3. Remaining difficulty, not a claim

For a fixed W and complementary Z at the generic fiber, the row identity also gives
\[
  \mathrm{im} F_W=[W,Z]\,\ker G_W .
\]
It therefore pairs their limits as a rational identification on P². It does not show the special quotient has no torsion or preserve the saturated Chern classes globally. The genuine total space has many such local reference choices Z; a useful next step would be an exact gluing of their transformations and tracking the defect divisor/Chern class on Y. A putative width-eight proof still needs this extra constraint, if it exists. In particular the elementary spectral sheaf construction alone is fully compatible with E any even-dimensional module at the generic point.
