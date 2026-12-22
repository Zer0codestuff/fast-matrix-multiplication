# F797. Transfer of actual Koszul punctual ideals to Gr(2,4), and exceptional-length calculation

Private exact bridge from F792 with C's scheme-level residual check. Not a new rank bound. It transfers actual punctual ideals away from the exceptional lines without choosing a reference for which a fixed hyperplane section might fail ε-flatness; the residual difficulty moves to the exceptional lines in the compact Grassmannian.

## 1. The native stack and its third-wedge relation

Set G=Gr(2,A*), \(\mathcal L\) its tautological rank-two subbundle; \(\mathcal E=(A^*/\mathcal L)^*=\operatorname{ann}\mathcal L\). Write \(h=c_1(\mathcal L^*)\). Let \(p:\mathbb P(\mathcal E)\to G\) be the line bundle of possible Koszul centers \(\alpha\) annihilating the pencil \(\mathcal L\); the projection \(f\) to \(X=\mathbb P(A)\) is a smooth P²-bundle. Let \(K=\mathcal E/O(-1)=\det\mathcal E\otimes O(1)\), so \(f^*Q\) fits \(0\to K\to f^*Q\to\mathcal L^*\to0\). Hence \(p_*(f^*F\otimes K^{-1})=C\otimes\mathcal L^*\) with no \(R^1\), by the exterior filtration and acyclicity of O(-1) on p-fibers.

In a genuine saturated degeneration let H denote the left total Koszul image in F. On the generic fiber \(H_\eta=\bigoplus_i(Q/Oa_i)\). Pulling back and applying the preceding rank-three sequence to each summand proves \(p_*(f^*H_\eta\otimes K^{-1})=O^{3t}\), higher \(R^1=0\). The corresponding ambient map is exactly the stack of columns \(c_i\otimes(a_i|_\mathcal L)\), because wedging with the line K discards a_i's component along that line. In the total family, ambient quotient of \(p_*(f^*H\otimes K^{-1})\) embeds in \(p_*(f^*(F/H)\otimes K^{-1})\), which is ε-flat. Thus the pushforward is precisely the total flat-Quot stack lattice H2 (same generic subspace and saturated in ε), as opposed to the possibly different direct pushforward after reduction. This uses f flat, and works even when p-fibers meet the original punctual defects.

Write \(Y=f^{-1}(D)\) over the rank-one quadric D of the original Koszul computation, and q=p|Y. It is a P²-bundle over D and generically a double cover of G, finite off the two codimension-three curves of pencils whose annihilator is a ruling line entirely in D. Choose rulers on D so the Koszul cokernel has \(L_D=O_D(3,0)\), and let \(T=L_D\otimes K^{-1}|Y\) (pulled to Y), so \(c_1(T)=h+2u-v\). On the complement of the two curves, the third-wedge map \(V_w\otimes\mathcal L^*\to q_*T\) is surjective, with kernel the native \(O^2\) from single-width inputs. An explicit local proof: pick an invertible reference in the pencil, eliminate the graph of its product with the remaining direction W. The quotient is the two-dimensional physical space; the cover is \(R[z]/\det(z-W)\), and the residual map is evaluation to the spectral quotient. A nonscalar W always has a cyclic vector over every residue field (including a Jordan double root in characteristic two), so the image of that vector and W times it is the free two-slot cyclic basis. This is the exact scheme-level identification checked independently by C.

The residual isomorphism extends over all G as an isomorphism of coherent sheaves \(q_*T\simeq (V_w\otimes\mathcal L^*)/O^2\); the native map is a sheaf injection, not everywhere of full fiber rank. To see the pushforward description globally, resolve Y inside \(D\times G\) by the Koszul complex of the rank-two bundle \(\mathcal L^*\otimes O_D(1,1)\). Twist by \(O_D(2,-1)\otimes\det\mathcal L^*\). The only cohomology row on D is H¹ of the first two terms: \(H^1(O_D(0,-3))\) of dimension 2 and \(H^1(O_D(1,-2))\otimes\mathcal L^*\) of dimension \(2\mathcal L^*\); the last term is acyclic. The differential is the standard native two physical contractions (Eulerean/Serre multiplication). It is sheaf-injective, and \(R^1q_*T=0\). The resulting coker is reflexive (projective dimension≤1 and locally free off codim3) and agrees with the residual map off codim3, hence everywhere. This is not a claim of flat base change of \(q_*\) at extraordinary fibers.

## 2. Maximal envelope and exact Chern cancellation

Keep the width-torus-fixed left rank-one-quadric profile. On an active width let \(S_w=I_{Z_w}(-\Gamma_w)\subset O_D\) be the actual normalized Koszul kernel; on inactive widths put \(S_w=0\). Since the occurrence of \(H2_0\) comes from ε-flat ambient stack lattice and the universal flag wedge relation into H, it is contained in the maximal preimage \(K_{\max}\) of the subsheaf \(\bigoplus q_*(T\otimes S_w)\) inside \(\bigoplus q_*T\). This factors through the actual \(\Gamma_w\) AND \(Z_w\) even at the punctual fibers (no fixed-plane specialization). The native O²'s are in the kernel of residual evaluation, so
\[
 0\longrightarrow O^{2t}\longrightarrow K_{\max}\longrightarrow \bigoplus_w q_*(T\otimes S_w)\longrightarrow0.
\]
Rank of \(K_{\max}\) is \(2t+2(t/2)=3t\), equal to \(H2_0\). Fiber singularities do not enter this rank equality.

For total \(S=\oplus_{w\text{ active}}S_w\) on D, F747 gives \(r=t/2,c_1(S)=(-a,-b),ch_2(S)=3b,a+b=t\). Use the same Koszul resolution, now twisted by S (the multiplication sequence remains exact because Y→D is flat, a P²-bundle). The three Euler coefficients for \(Rq_*(T\otimes S)\) come from \(\chi(S(2,-1)),\ \chi(S(1,-2)),\ \chi(S(0,-3))\). By the formula
\[
 \chi(S(i,j))=r(i+1)(j+1)-a(j+1)-b(i+1)+3b ,
\]
the coefficients are \(0,0,t\). Therefore the **derived** exact class is \(q_!(T\otimes S)=t[O_G]\). As \([H2_0]=3t[O_G]\), one has
\[
  [K_{\max}/H2_0]=[R^1 q_*(T\otimes S)].
\]
The right support is codimension at least three. In particular any purported codim1 or codim2 difference on the left would have a nonzero effective leading cycle in CH, detected by intersection with powers of an ample divisor; impossible. Thus the normalized punctual ideals of the Koszul limit really transfer to \(H2_0\) in codimension two. This is the complete cancellation, not a negative ch₂ or ch₃ giving a contradiction.

There is also a sheaf-valued refinement. Set \(\mathscr T=R^1p_*(f^*H\otimes K^{-1})\) on the total G_R. It is ε-torsion. Cohomology-and-base-change for the relative P¹ gives \(K_{\max}/H2_0=\mathscr T[ε]\) and \(\mathscr T/ε\mathscr T=R^1 q_*(T\otimes S)\) on special G. The second exact equality follows from the sequence \(0\to H_0\to F\to D_L\to0\), since p-ambient has no R¹ and q_*T residual is exact. All sheaves on the right before pushforward are the actual special ones.

## 3. Exceptional curve lengths, exact local calculation

Near the generic point of either exceptional ruling-line curve, take coordinates where the pencil-annihilator line consists of rank-one matrices \(\begin{pmatrix}s&t\\0&0\end{pmatrix}\). The standard graph chart for nearby lines gives second row \((a s+b t,c s+d t)\). The incidence equation is \(c s²+(d-a)st-bt²=0\), with a along the exceptional family. Transversally Y is the total space over P¹ of the kernel of \(O^3\to O(2)\) with coefficients \(s²,st,t²\); it is \(O(-1)^2\) via the evident two linear syzygies, all char. The base maximal ideal \((c,d-a,-b)\) cuts out the zero section scheme-theoretically. Near a generic ruling fiber all punctual defects are absent. A line bundle of relative degree d on the zero section has formal model pulled back from O(d) (formal lifting of the trivial discrepancy since H¹ of every positive conormal symmetric power is zero). The formal-functions length for \(R^1\) is therefore
\[
  \sum_{n\ge0}(n+1)h^1(P^1,O(d+n))
\]
from the symmetric powers \(O(n)^{n+1}\) (the explicit vector bundle model also splits the calculation by fiber degree).

On a ruling fiber varying v the relative degree of \(T\otimes S_w\) is \(-1-b_w\), giving length \(\binom{b_w+2}{3}\). On the other ruling varying u it is \(2-a_w\), giving length \(\binom{a_w-1}{3}\) for \(a_w\ge4\), otherwise zero. Sum over active widths. In the pure t8 case \(a_w=b_w=4\) on the major label, the two left lengths are **20 and 1**, right swapped (with the opposite Koszul line). These positive lengths are allowed by the K-class. Comparing the paired sheaves cannot assume that the derived torsion corrections coincide: relative duality of \(H(K^{-1})\) introduces the shifted right twist \(H^*(1)\otimes O(-2)[1]\), not the right stack's usual relative degree −1. No contradiction at width eight follows here.
