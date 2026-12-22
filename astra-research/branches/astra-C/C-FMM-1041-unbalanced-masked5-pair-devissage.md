# C1041. Unbalanced masked-five, exact paired devissage when generic left rank is 28

This is a candidate extension of C1038–39 to every active-rank allocation in the **generic-left-rank-28** branch, not an exclusion. It does not cover the generic-left-rank-27 chart. Every comparison uses the true term-span flat Quot closures on both sides.

Let \(r_L,r_R\in[0,2]\) be normalized active special ranks. Write \(J\subset S\) for the actual rank-one torsion-free image of \(M_0=H_0/K_0(G_0)\), \(d=\deg c_1(J)=2r_L-3\), \(P=J^{**}/J\), \(Z_J\) the effective curve cycle of \(P\), \(z=\deg Z_J\) and \(\eta=\chi(P(-1))\). Let \(k=1-d=4-2r_L\), \(e=2r_R-4\), \(m=4-r_L-r_R=(k-e)/2\). Put \(\delta=1\) if the right scalar \(O_\ell\) survives modulo right active, otherwise \(\delta=0\) with a possible finite quotient of length \(q\).

## 1. The factor gap, with the single latent line retained

Use \(H\subset F\), \(H'\subset G^*(1)\) as in C1038; no generic reflexivity assumption on \(H'\). The generic left term map identifies the full injected direct sum with \(H_\eta\), hence \(H^*(1)\to G^*(1)\) factors through \(H'\) because the Quot is flat. Denote the image by \(N\), total kernel line by \(\mathcal L\) (degree \(e\)), and \(B=H'/N\). B is supported on the special fiber set-theoretically; localize to the DVR germ so that \(\varepsilon\) acts nilpotently on B. Both the image and the source are \(\varepsilon\)-flat. Put \(U=H^*(1)/\varepsilon H^*(1)\subset H_0^*(1)\), and let \(K=J^*(1)=O(k)\) be the kernel of \(H_0^*(1)\to G_0^*(1)\). At a generic curve all Ext computations are over the regular total dimension-three local ring and special dimension-two ring. The base-change gap \(A=\operatorname{Ext}^1(H,O(1))[\varepsilon]\) is \(H_0^*(1)/U\).

Reducing the two exact sequences with image N shows
\[
 0\to \mathcal L_0\to U\cap K\to B[\varepsilon]\to0,\qquad
 H'_0/\operatorname{im}U=B/\varepsilon B
\]
C1038's primitive cofactor calculation is independent of balanced assumption: the inclusion \(\mathcal L_0\to K\) vanishes exactly to order \(m\) along the quadric and nowhere else divisorially (native K has a unit maximal minor off D). Hence it is multiplication by \(D^m\) up to scalar, and \(K/\mathcal L_0=O(k)/O(e)\); this is zero when \(m=0\). Away from D the map to \(G_0^*(1)\) is surjective already from \(U\), by composing with \(F^*(1)\); the actual/canonical comparisons are supported over D.

Let \(Q_R^{\mathrm{can}}\) be the right quotient by \(\operatorname{im}(H_0^*(1))\), \(Q_R\) the actual right flat-limit quotient. Comparing both via the intermediate \(G_0^*(1)/\operatorname{im}U\) gives
\[
 [Q_R]=[Q_R^{\rm can}]+[A]-[K/\mathcal L_0]
\]
in the Grothendieck group of sheaves supported on D, reduced by devissage to \(G_0(D)\). Indeed the intermediate exceeds the canonical quotient by \(A-(K/(U\cap K))\) and exceeds the actual quotient by \(B/\varepsilon B\); the latter has the same class as \(B[\varepsilon]\). This last equality is inside the supported category, not by an injectivity claim for pushforward to the total space: filter ε-nilpotent sheaves by powers of ε to identify their Grothendieck group with that of sheaves annihilated by ε, then use the two exact sequences for multiplication by ε. The same devissage inside the special fiber uses powers of the equation of D. The normalized contribution of the line quotient to the right active bidegree is consequently
\[
  m(k-m+1,\ k-m-2),
\]
summing the normalized line determinants \(O_D(k-2j,k-2j-3)\), \(0\le j<m\).

## 2. Canonical local length no longer needs \(S\) splitting

At a curve in D the native left cokernel is \(C=S\oplus A_{\rm old}\) where \(A_{\rm old}=(R_0/(D))^4\). Let \(T=M_0\cap A_{\rm old}\), so \(M_0/T=J\) and the true active left quotient is \(B_{\rm act}=A_{\rm old}/T\). The canonical right quotient is \(\operatorname{im}(\operatorname{Ext}^1(C)\to\operatorname{Ext}^1(M_0))\) with quotient \(\operatorname{Ext}^2(Q_L)\) (here \(\operatorname{Ext}^2(C)=0\), as both summands have projective dimension ≤1). The map \(\operatorname{Ext}^1(M_0)\to\operatorname{Ext}^1(T)\) is surjective with finite kernel \(\operatorname{Ext}^1(J)\) (J torsion-free, hence projective dimension ≤1). The image of the canonical quotient there is the dual of the saturation of T, by the ordinary F747 restriction from \(A_{\rm old}\) (normal twist); its index is \(\ell(\operatorname{Ext}^2(B_{\rm act}))=\tau_B\), the left active finite torsion length. Thus the finite torsion of \(Q_R^{\rm can}\) at this curve has length
\[
 \ell(\operatorname{Ext}^1(J))-\ell(\operatorname{Ext}^2(Q_L))+\tau_B .
\]
This follows by the snake lemma using the finite quotient/index, without assuming \(S/J\) splits or has no divisorial torsion. The central base-change length \(\ell(A)=\ell(\operatorname{Ext}^2(Q_L))\) cancels the middle term, exactly as F747 even if \(Q_L\) now has additional positive-rank and divisor parts. The free determinants of \(Q_R^{\rm can}\) and \(B_{\rm act}\) match after normalization. Outside D the same unit-minor argument yields \(P\) supported at most at points (and no curve contribution) there. Therefore
\[
 \boxed{c_1(E_R)=c_1(E_L)+Z_J-\delta[\ell]
                  -m(k-m+1,\ k-m-2).}
\]
For \(r_L=r_R=2\), \(Z_J=Z+[\ell]\) and this recovers C1039.

## 3. Exact left class and reusable inequalities

Since \(Q_L/B_{\rm act}=S/J\), one has \([i_*E_L(3,0)]=8[\Lambda]-13[Q]+14[O]+[J]\). GRR, with \([J]=[O(d)]-[P]\), yields
\[
 a_L+b_L=13/2+d^2/2-r_L-z,\qquad
 \operatorname{ch}_2(E_L)=-3b_L-\eta+(r_L-1).
\]
Right classes stay as in C1037; in particular \(a_R+b_R=7+e^2/2-r_R-\delta\) and \(\operatorname{ch}_2(E_R)=-3a_R-4[r_R=0]-(1-\delta)q\). Thus F747 kernel-dual positivity imposes
\[
 b_L(a_L-3)\ge \eta-(r_L-1),\qquad
 a_R(b_R-3)\ge 4[r_R=0]+(1-\delta)q.
\]
Every displayed quantity has a defined signed class; no claim that the latent vector remains basepoint-free, all possible ideals satisfy stronger positivity, or the real arc produces any particular feasible row. \(P=O_{C_J}(d)\) for a projective subscheme \(C_J\) after identifying \(J^{**}=O(d)\); its genus bound applies if its curve degree is positive. Its support may have nonreduced scheme structure in the normal direction of D. These formulas are a target for exact finite profile pruning and actual pair-image constraints in future work.
