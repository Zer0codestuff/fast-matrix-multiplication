# C1039. Balanced masked-five branch: one curve cycle measures the entire determinant mismatch

Assume the C1038 branch: generic left term-image rank28, both normalized active special ranks equal2 (right latent degree zero). Let \(J\subset S\) be the actual rank-one torsion-free image of \(M_0=H_0/K_0(G_0)\), and let \(J_{\mathrm{sat}}\cong I_\ell(1)\) be its saturation in \(S\) (C1037). Put \(\mathscr P=J_{\mathrm{sat}}/J\). The new result is the actual determinant identity
\[
 c_1(E_R)=c_1(E_L)+Z+(1-\delta)[\ell],
 \qquad
 Z=\text{effective curve cycle of }\mathscr P,
\]
with \(\delta=1\) if the native scalar line survives **modulo the right active image**, and \(\delta=0\) if the remaining quotient is finite. The cycle \(Z\) is supported on \(D\). In particular **this branch is impossible when \(J_{\mathrm{sat}}/J\) is at most punctual**, even if the native right line mixes into the right active image. No assumption of splitting of the whole Quot family is needed.

## 1. One local curve and its two finite lengths

Localize at the generic point of any curve in \(D\) (and, with the same argument, outside D). Write \(R_0\) for the regular local special ring of dimension two, \(A=(R_0/(z))^4\) for the old native left torsion (zero if outside D), \(T=M_0\cap A\), and \(B=A/T\) for the left actual active quotient (line twists suppressed locally). The natural M sits inside \(A\oplus S\). At the curve we have \(S\simeq R_0^2\oplus J_{\rm sat}\): outside \(\ell\) this uses the constant line inside the split bundle, at the generic point of \(\ell\) use the local description \(S=\ker(R_0^3\to k)\) and the nonzero image of the constant line in its residue quotient (the homogeneous quadratic is nonzero at the generic point). Then \(M_0\) modulo T is the graph of a map \(g:J\to B\). The left quotient is consequently a free \(R_0^2\) plus the dimension ≤1 module \(Q_{\rm tors}\) defined by
\[
 0\longrightarrow J\xrightarrow{(1,g)}
              J_{\rm sat}\oplus B\longrightarrow Q_{\rm tors}\longrightarrow0.
\]
Write \(\tau_L\) for the finite-length torsion of \(Q_{\rm tors}\), and \(\tau_B\) for the finite-length torsion of \(B\) (lengths, not modules).

The canonical right quotient \(G_0^*(1)/\operatorname{im}H_0^*(1)\) is exactly the image of
\(\operatorname{Ext}^1(A\oplus S,R_0)\to\operatorname{Ext}^1(M_0,R_0)\), by naturality from \(0\to G_0\to F_0\to A\oplus S\to0\), \(F_0\) free. Its free part over D is the image in \(\operatorname{Ext}^1(T,R_0)\), since the kernel is finite length. As in F747 this image is the dual of the saturation of \(T\) in \(A\), up to normal twist; \(S\) contributes nothing to the map to \(T\). The right free determinant after normalization therefore equals the left free active determinant.

The kernel of that map to \(\operatorname{Ext}^1(T,R_0)\) is identified inside \(\operatorname{Ext}^1(J,R_0)\) and has length equal to the image of
\[
 \operatorname{Ext}^1(J_{\rm sat}\oplus B,R_0)\longrightarrow
               \operatorname{Ext}^1(J,R_0).
\]
Indeed classes in \(\operatorname{Ext}^1(A)\) mapping to zero on T come from \(\operatorname{Ext}^1(B)\) by the sequence of \(0\to T\to A\to B\to0\). The other component is \(\operatorname{Ext}^1(J_{\rm sat})\) since the two scalar summands are locally free. The injection of \(\operatorname{Ext}^1(J)\) into \(\operatorname{Ext}^1(M_0)\) uses \(\operatorname{Hom}(T,R_0)=0\), and the identified map is precisely restriction to the graph by naturality. The exact sequence displayed above shows that the image length is
\[
 \operatorname{length}\operatorname{Ext}^1(J,R_0)-\tau_L+\tau_B
   = \operatorname{length}(\mathscr P)+[\text{curve}=\ell]-\tau_L+\tau_B.
\]
Here \(\operatorname{Ext}^2\) of a module of dimension at most one measures its finite-length torsion (its pure one-dimensional quotient has depth ≥1 and projective dimension ≤1), and \(J,J_{\rm sat}\) are torsion-free ideals after trivialization. Length of \(\operatorname{Ext}^1(J)\) is the colength of \(J\) in its reflexive hull. This gives one extra at \(\ell\), where \(J_{\rm sat}\) is the maximal ideal.

C1038 identifies the actual-to-canonical right kernel with \(\operatorname{Ext}^1(H,O(1))[\varepsilon]\). Its finite length is that of \(\operatorname{Ext}^1(H_0,O(1))\), since a nilpotent ε on a finite-length module has equal kernel and cokernel lengths; the latter equals \(\operatorname{Ext}^2(Q_L,O(1))\) and has length \(\tau_L\). Thus the total right torsion length at this curve is \(\tau_B+\operatorname{length}(\mathscr P)+[\text{curve}=\ell]\). At a curve outside D the native right quotient is zero, giving \(\mathscr P=0\) there. Add the right/left free determinant equality, then remove the known possible residual \(O_\ell\) from right actual to right active, to obtain the asserted global \(c_1\) identity. No splitting of the graph, nor an assumption that its right scalar residue remains outside the active image, enters.

## 2. Punctual-defect exclusion in the balanced branch

If \(Z=0\), \(\mathscr P\) has finite length \(h\ge0\). The left native residual \(S/J\) has the class of two scalar companions plus \(h\) points, so ordinary F747 left class of \(E_L\) loses \(h\) in \(\mathrm{ch}_2\); its \(c_1=(a,b)\) satisfies \(a+b=4\), and \(\mathrm{ch}_2(E_L)=-3b-h\). If the right quotient of \(O_\ell\) survives generically it is all \(O_\ell\); otherwise it is finite of length \(q\ge0\). C1037 gives \(\mathrm{ch}_2(E_R)=-3a_R\) in the former case and \(-3a_R-q\) in the latter (plug \(e=0,r_R=2\) and the corresponding sum \(4\) or \(5\)). The determinant identity says \(c_1(E_R)=(a,b)+(1-\delta)[\ell]\). By the actual quotient kernel-dual positivity of F747 §5,
\[
 b(a-3)\ge h\ge0,\qquad a_R(b_R-3)\ge (1-\delta)q\ge0.
\]
If \(a_R=0\), then \(a=0,b=4\), contradictory to the left inequality. Otherwise \(b_R\ge3\), so \(b\ge2>0\) because one ruling raises at most one coordinate by one. Then \(a\ge3\), contradictory to \(a+b=4\). This handles either ruling orientation, rank-two divisor point coalescences and characteristic 2. The remaining balanced case would need a genuine curve defect \(Z\ne0\) of degree at most 4; left/right unbalanced and generic-left-rank27 cases remain open. No full width-five or width-eight bound follows.
