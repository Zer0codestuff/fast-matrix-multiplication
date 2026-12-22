# F914. Negative quotient excludes the moving primitive three-plane in full width eight

Private every-characteristic, arbitrary-pole continuation of F913. In a hypothetical saturated full width-eight arc, if a primitive long evaluation has generic rank three on either orientation, its saturated three-plane must be constant, and its intersection with the actual kernel double dual has no divisorial index. Therefore each complete primitive width support has dimension at most four. If it has dimension four, its entire primitive physical factor span has dimension exactly two and its evaluation rank is two. At \(P=2m\), every quadratic repair therefore leaves at least five mismatched maximum-pole labels outside every one projective head class. Full width eight remains unresolved.

## 1. Both degree-one cases have the same negative quotient

Keep one C-oriented \(P,K=S^{**},P_K,e,d\) from F913. If \(e+d=1\), the Chern count there gives \(S=K\), \(c_2(P_K)=0\) and a line quotient \(K/P_K=O_D(-3,-4)\). For \(e=1,d=0\) we already know \(P_K\simeq O_D^2\oplus O_D(-1,0)\). For \(e=0,d=1\), P is the constant three-plane \(O_D^3\); the determinant of \(P_K\hookrightarrow P\) cuts out one vertical ruling F. The adjugate inclusion makes \(P/P_K\) killed by the reduced local equation of F (or use Smith lattices in codimension one and intersect inside the reflexive \(P_K\)). The quotient has no finite-support submodule by the depth lemma for a cokernel of an injective map between bundles, so it is a line on F. If that line has degree \(\ell\), then \(c_2(P_K)=\ell\): use the resolution of \(i_{F*}O_F(\ell)\) by \(O_D(0,\ell)\) and \(O_D(-1,\ell)\), and \(F^2=0\). Thus \(\ell=0\). The surjection to \(O_F\) is a constant functional in the three coordinates, so again \(P_K=O^2\oplus O(-1,0)\).

The old native quotient line on D is \(L_{\rm nat}=O_D(3,0)\) on this orientation. The actual special term-image sheaf \(H_0\) consequently has a quotient
\[
 H_0\twoheadrightarrow i_*N,\qquad
 N=L_{\rm nat}\otimes(S/P_K)=O_D(0,-4).
\]
Its kernel J fits in
\[
 0\longrightarrow G_{\rm nat}\stackrel{k}{\longrightarrow} J
     \longrightarrow i_*(O_D(3,0)^2\oplus O_D(2,0))\longrightarrow0,
\]
where \(G_{\rm nat}=Q^{2t}\) is the full literal native source on \(P^3\), and k is the actual special Koszul map into the image sheaf. There is no need to split ambient width blocks: the sheaf quotient \(S/P_K\) already supplies the negative target. On the other orientation swap rulers and use its ordinary swapped Koszul term image, with the established F747 normalization.

## 2. Lift the quotient using the full actual source as tests

The essential input of F766 is not a fixed-width decomposition but injectivity of
\[
 \operatorname{Ext}^1(J,i_*N)\ \longrightarrow\
 \operatorname{Ext}^1(G_{\rm nat},i_*N)
\]
by precomposition with k, together with actual liftability of k and \(\operatorname{Hom}(Q,i_*N)=0\). Here injectivity follows from
\(\operatorname{Ext}^1(i_*O_D(3,0),i_*N)
=\operatorname{Ext}^1(i_*O_D(2,0),i_*N)=0\).
Indeed the line differences are \((-3,-4),(-2,-4)\), with \(H^1=0\), and after the normal shift \((2,2)\) they are \((-1,-2),(0,-2)\), with \(H^0=0\). These are the two sufficient terms in the Cartier Ext sequence of F766 §2. The Hom vanishing uses \(Q_D^*\subset O_D^4\) and the negative v-degree of N.

Apply the F766 §3 small-extension negative-quotient induction to H itself, with test domain the full \(G_{\rm nat}\) and its actual Koszul lift to H (the map factors through the actual generic term-image sum and through the flat kernel). The obstruction vanishes by precomposition with this lifted map; at each step its residual map to \(i_*N\) is zero by \(\operatorname{Hom}(G_{\rm nat},i_*N)=0\). After completion/formal existence this gives a nonzero flat quotient of H with special fiber \(i_*N\) and no maps from Q on the generic fiber by semicontinuity. But actual \(H_\eta\) is a quotient of \(Q^{3t}\) (the individual genuine rank-one images \(Q/Oa_i\)), so its nonzero quotient cannot have this Hom vanishing. Contradiction.

Thus \(e+d=1\) is impossible. With \(e+d\le1\) from F913, any rank-three primitive evaluation is constant and has \(P_K=P\) (agreement off codimension two plus reflexivity) although S may still fail to contain P at punctual points. A constant evaluation three-plane also contains all primitive width components on that orientation, since each \(C_i^0(u)\) is linear in u and its generic values lie in one fixed three-space. In particular complete width dimension at least four always forces generic physical evaluation rank at most two.

## 3. Uniform structural and exact-double-pole corollaries

Let b be the complete primitive width dimension on one side, \(D_B\) the entire primitive physical factor span, and p its generic single physical evaluation rank. F910 gives \(\operatorname{codim}D_B\ge 3(b-p)\) in the \(2b\)-dimensional physical product. Also \(b\le2\dim D_B\) trivially, since each physical factor has two width components. If \(b\ge4\), then \(p\le2\) by §2 and
\[
 \dim D_B\le 6-b,\qquad b\le2(6-b).
\]
Therefore \(b\le4\), with equality requiring \(\dim D_B=2\), \(p=2\). Two physical basis factors then have their four width components independent. The swapped statement is identical.

At \(P=2m\), at least one evaluation fails to fill its complete primitive width support (F905). On such a defective side, \(\dim D_B\le3\): for \(b\le3\) use the \(3(b-p)\) codimension bound with \(p<b\), and for \(b=4\) use \(\dim D_B=2\). The coalesced repair rank estimate of F908 gives \(8-j\le3\), so \(j\ge5\). No new numerical border rank is implied.
