# F794. Exact commuting-completion obstruction at 3t (not a border-rank proof)

Private exact algebraic observation and warning. Let normalized physical slice matrices on a 2t-dimensional space be \(X=E_{12}\otimes I_t\), \(Y=E_{21}\otimes I_t\), \(Z=E_{11}\otimes I_t\). In **every characteristic** there is no triple of pairwise commuting endomorphisms on a \(3t\)-dimensional space having these literal top-left blocks for a fixed t-dimensional complement. This exceeds the content of "no exact diagonalizable completion" but does **not** preclude divergent commuting completions of nearby slices. The latter is what a border proof would need to exclude.

Write completion blocks \(F_X,G_X,D_X\) (top-right, bottom-left, bottom-right), and analogously for Y,Z. Top-left commutativity gives \(J=[X,Y]=F_YG_X-F_XG_Y\), an invertible physical map. Therefore \(S=(F_X,F_Y)\) is a physical basis change and we can work in the new physical coordinates where \(F_X=(I;0)\), \(F_Y=(0;I)\), \(({-G_Y};G_X)=J'=S^{-1}JS\).

For any exact triple, not yet using the specific X,Y,Z, put \(L=[X,Z]J^{-1}, M=[Y,Z]J^{-1}\). The other two top-left commutator equations give, in S coordinates,
\[
 L'=\begin{pmatrix}u&a+v\\0&b\end{pmatrix},\qquad
 M'=\begin{pmatrix}-a&0\\-b+u&v\end{pmatrix},
\]
where \(F_Z=(a;b)\) and \(-G_Z J'^{-1}=(u,v)\). This can be read directly by writing, for example, \([X,Z]=F_Z G_X-F_X G_Z\). In particular the pencil \(L'+\lambda M'\) preserves the graph \((I;\lambda I)\), with restricted pencil \(u+\lambda v\) and quotient pencil \(b-\lambda a\). This normalized pencil assertion is useful with degenerations, but it does not bound the basis change S.

For the literal matrix-multiplication blocks, \(J'=S^{-1}(\operatorname{diag}(1,-1)\otimes I_t)S\), and \([X,Z]J^{-1}=X, [Y,Z]J^{-1}=Y\). Rename \(A=-a, B=-b+u, U=u, V=v\); then
\[
 X'=\begin{pmatrix}U&V-A\\0&U-B\end{pmatrix},\qquad
 Y'=\begin{pmatrix}A&0\\B&V\end{pmatrix}.
\]
The graph pencil gives \(U^2=V^2=0,\ UV+VU=I\), since \((X'+\lambda Y')^2=\lambda I\) and the graph is a free submodule (first projection is the identity). Write \(D=U-B\) for the bottom-right physical block of X'. The physical equations give \(D^2=A^2=0\). Moreover the first and fourth block equations of \(X'Y'+Y'X'=I\), using \(V-A\) and \(B=U-D\), give
\[
 AD+UA-VD=UV,\qquad DA-UA+VD=VU.
\]
Thus \(AD+DA=I\).

The top-right completion equation for X,Y determines \(D_X=U-2B,\ D_Y=2A-V\) from the two physical blocks of \(X'F_Y-Y'F_X+F_X D_Y-F_Y D_X=0\). Their bottom-right equation is \(J'_{11}+J'_{22}+[D_X,D_Y]=0\). Expanding the physical \(J'_{11}+J'_{22}=[U,A]+[U,V]+2[V,B]+[B,A]\) and the defect commutator, the equation is \(3[D,A]=0\). In characteristic different from three this forces D,A to commute, hence \(2DA=I\); impossible because D,A square to zero (also impossible in characteristic two).

In characteristic three use the bottom-left completion equation. In terms of the block rows of J', it is
\[
 J'_{1*}X'+J'_{2*}Y'-(D_X,D_Y)J'=0.
\]
The physical identities \([J',X']=2X'\), \([J',Y']=-2Y'\) turn its left side into
\[
 3(B,V-A)J'+2(D,-A).
\]
In characteristic three this gives D=A=0, contradicting AD+DA=I. This completes the exact claim without any assumption of diagonalizability.

For approximate tensors, the identities \(L=X,M=Y\) hold only in the special fiber and the conjugation S may be unbounded. In fact F792 predicts unavoidable coalescence of F-image bundles at width-torus-fixed data, so taking these identities termwise in S coordinates is not a valid border argument. The exact identities above isolate the two completion blocks responsible for the failure of the simpler commutator/spectral model in F791.
