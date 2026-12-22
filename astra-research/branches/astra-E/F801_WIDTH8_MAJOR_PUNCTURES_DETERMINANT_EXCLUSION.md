# F801. Determinant saturation excludes every punctual defect on the major label

Private scoped delta to C1020 and F760/C1013. For the width-eight pure (4,4)+points configuration, the major coordinate has **no punctual defect on either paired side**, even if the remaining points are distributed. Consequently, with the adjoining F760/C1013 cases, each orientation can only have a single length-four curvilinear ideal on a high label. This is not a full lower of 25: the paired surviving local ideal possibilities are genuinely nonempty (C's orthogonal graph countermodel).

## Determinant lemma

Let \(S=k[[x,y,\epsilon]], A=S/(\epsilon)\). Suppose a reflexive S-module \(M\subset S^{p+p'}\) of rank p has an injective special inclusion and special image exactly the first p coordinates with ideals
\[
  M_0=(g I_0)\oplus I_1\oplus\cdots\oplus I_{p-1},
\]
where \(g\ne0\) in A and each \(I_j\subset A\) is nonzero and of finite colength. Then \(I_0=A\).

Indeed project M onto the first p coordinates. The projection is an isomorphism over the fraction field because it is full rank at the generic point of \(\epsilon=0\). Its kernel is zero since M is torsion-free. Its image \(K\subset S^p\) is isomorphic to M and reflexive; reduction of the projection is injective as displayed. The determinant of the inclusion, with the determinant double dual of K identified with S over the factorial regular local ring, is multiplication by a nonzero \(f\in S\). At every height-one localization, choose Smith bases for the equal-rank inclusion. The valuation of f is the sum of its nonnegative elementary-divisor valuations, so \(fS^p\subseteq K\) at that localization. Reflexivity gives the inclusion globally by intersection of the height-one lattices. In particular \((f\bmod\epsilon)A^p\subseteq K_0\).

For every height-one prime \(\mathfrak q\) of A, localize S at its inverse image \(\mathfrak p\), a regular local ring of dimension two. The reflexive module K is free there. Its determinant therefore reduces to the determinant of \(K_0\hookrightarrow A^p\) at \(\mathfrak q\) (use a basis over \(S_\mathfrak p\)); all the finite-colength ideals are units at that prime. It follows that \(f\bmod\epsilon\) and g have the same divisor in the normal factorial A. In particular \(f\bmod\epsilon\ne0\). Thus they differ by a unit of A, and \(g A^p\subseteq K_0\). At its first coordinate this implies \(gA\subseteq g I_0\); cancellation in the domain yields \(I_0=A\).

This proof depends on **reflexivity** of the coefficient-ring modules, not merely torsionfree H over the original four-dimensional local ring. No claim is made about freeness of K at the closed point; only the height-two localizations above \((\epsilon)\) are used.

## Application and remaining chart

In C1020 the paired formal-pivot reduction gives exactly the saturated reflexive modules M,N of this form. Apply the lemma to each of their projected active coordinate lattices. Since total punctual length is four on each side, all four lengths must occur on high labels. F760/C1013 exclude every such width-eight high-punctual allocation except a single length-four curvilinear monomial ideal on one label. Thus, for both orientations, the last local chart has ranks \(p=p'=2\), local determinant \(g=x^4y^4\), and modules reducing in separated coordinates to \((g)\oplus (x^4,y)\), or \((g)\oplus (x,y^4)\). A proof about full width eight must still handle these paired charts and enforce additional actual degeneration/global data beyond the abstract orthogonal saturated lattices.

The determinant lemma itself works over every characteristic and for any single divisorial ideal coordinate with the other ideals of finite colength. It does not by itself exclude curvilinear survivors, alter the canonical F783 exact-width dossier, or claim a new unrestricted lower bound.
