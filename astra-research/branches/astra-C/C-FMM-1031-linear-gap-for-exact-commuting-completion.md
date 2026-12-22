# C1031. Linear defect gap for unrestricted exact commuting completion of short MM

Private architecture lower, all characteristics. Let \(X,Y,Z\) be the literal \(2t\)-dimensional physical matrices \(E_{12}\otimes I_t,E_{21}\otimes I_t,E_{11}\otimes I_t\). Any three pairwise commuting endomorphisms on one \(r\)-dimensional space with these literal top-left blocks for a fixed complement require
\[
                  r\ge 3t+\lceil t/113\rceil .
\]
This is a linear-gap extension of F794, where only exact equality at \(3t\) was excluded. No assumption of carrier diagonalizability or a polynomial envelope is made; still, it is an **exact** completion result, not a geometric border-rank bound for approximants with ill-conditioned splittings. Constants below are conservative, not sufficient to exclude a 25-state exact completion for width eight.

## 1. Lift with a rank-controlled defect

Write \(r=2t+d\), and use \(F_X,G_X,D_X\) etc. for the ordinary top-right, bottom-left, bottom-right blocks of the three completions, with W of dimension d. Put \(J=[X,Y]\), \(F=(F_X,F_Y):W^2\to V\), and \(L=(-G_Y;G_X)J^{-1}:V\to W^2\). Exact top-left commutativity gives \(FL=I_V\), so \(d\ge t\). Put \(\Pi=LF\), \(\delta=\operatorname{rank}(I-\Pi)=2(d-t)\), and \(X'=LXF,Y'=LYF,J'=LJF\). In particular
\[
  (X')^2=(Y')^2=0,\quad X'Y'+Y'X'=\Pi,\quad J'=[X',Y'],\quad
  [J',X']=2X',\ [J',Y']=-2Y'.
\]
All ranks below refer to ordinary field matrix rank, including block rows.

From the top-left equations involving Z, set \((a;b)=L F_Z,\ (U,V)=-G_ZJ^{-1}F\), with \(\pi_i,\iota_i\) the two W projections and inclusions. The physical identities \([X,Z]J^{-1}=X,\ [Y,Z]J^{-1}=Y\) are valid including small characteristics. Therefore
\[
 X'=(a;b)\pi_2\Pi+\Pi\iota_1(U,V),\qquad
 Y'=-(a;b)\pi_1\Pi+\Pi\iota_2(U,V).
\]
Replacing each \(\Pi\) by I has error rank at most \(2\delta\) in each displayed operator. Rename \(A=-a,\ B=U-b,\ D=U-B\); the replacements are
\[
 X_*=\begin{pmatrix}U&V-A\\0&D\end{pmatrix},
 \qquad
 Y_*=\begin{pmatrix}A&0\\B&V\end{pmatrix}.
\]
More precisely write \(E_0=I-\Pi,\ Z_L=(a;b)\) and \(W_G=(U,V)\). Since \(E_0Z_L=0\) and \(W_G E_0=0\), one has \(X'=\Pi X_*\Pi,\ Y'=\Pi Y_*\Pi\) and \(E_0X_*E_0=E_0Y_*E_0=0\). Relative to the splitting \(\mathrm{im}\Pi\oplus\ker\Pi\), the \(\mathrm{im}\Pi\)-to-itself block of \(X_*^2\) (or \(Y_*^2\)) factors through the defect and has rank at most \(\delta\). For the anticommutator discrepancy that block is a sum of two such products. All other blocks cost at most an additional \(2\delta\) in each rank bound by grouping the last block row and column. Hence
\[
 \operatorname{rk}X_*^2,\operatorname{rk}Y_*^2\le3\delta,\qquad
 \operatorname{rk}E_q\le4\delta,\quad E_q=X_*Y_*+Y_*X_*-I .
\]
In particular \(\operatorname{rk}D^2,\operatorname{rk}A^2\le3\delta\). The useful smaller anticommutator identity is exact:
\[
                AD+DA-I=(E_q)_{22}-(X_*^2)_{12}.
\]
This follows by multiplying the two block matrices (the right side cancels \(UV-UA+VD\)), so its rank is at most \(7\delta\). No multiplication error norm beyond subadditivity of rank is used.

## 2. Completion equations

Lift the exact X,Y top-right equation to W²:
\[
 X'\iota_2-Y'\iota_1+\Pi\iota_1D_Y-\Pi\iota_2D_X=0.
\]
Write the structured residual as \(R=X_*\iota_2-Y_*\iota_1+\iota_1D_Y-\iota_2D_X\). Since \(\Pi X_* E_0=Z_L\pi_2 E_0,\ \Pi Y_* E_0=-Z_L\pi_1 E_0\), the exact relation gives
\[
       \Pi R=Z_L(\pi_1 E_0\iota_1+\pi_2 E_0\iota_2).
\]
Thus \(\operatorname{rk}R\le3\delta\). Its two block rows give
\[
 \operatorname{rk}(D_X-(U-2B)),\quad
 \operatorname{rk}(D_Y-(2A-V))\ \le3\delta.
\]
Also \(\operatorname{rk}(J'-[X_*,Y_*])\le4\delta\): the \(\mathrm{im}\Pi\) block varies by two products through \(E_0\), plus at most \(2\delta\) for the other block row and column.

If char≠3, use the bottom-right equation
\[
 (J')_{11}+(J')_{22}+[D_X,D_Y]=0 .
\]
The two diagonal block substitutions cost at most \(8\delta\), and the commutator substitution at most \(12\delta\). The resulting structured expression equals \(3[D,A]\) after direct expansion (as in F794), so \(\operatorname{rk}[D,A]\le20\delta\). In characteristic 2 the sum and skew difference coincide, and the anticommutator bound yields \(d\le27\delta\). Otherwise \(\operatorname{rk}(2DA-I)\le27\delta\). Multiplying by D on the left gives \(\operatorname{rk} D\le27\delta+\operatorname{rk}D^2\le30\delta\), so \(d\le57\delta\) by \(I=2DA-(2DA-I)\).

In characteristic 3 use the exact bottom-left equation
\[
 (J')_{1*}X'+(J')_{2*}Y'-(D_X,D_Y)J'=0 .
\]
Commuting J' to the right by the exact physical commutators makes this
\[
  (\pi_1X'+\pi_2Y'-(D_X,D_Y))J'
       +2(\pi_1X'-\pi_2Y')=0.
\]
Substituting the structured X,Y and defect diagonals costs at most \(10\delta+4\delta=14\delta\). The substituted expression is exactly \(3(B,V-A)J'+2(D,-A)\); hence \(\operatorname{rk}(D,-A)\le14\delta\). This and the anticommutator give \(d\le35\delta\).

In every characteristic we have \(d\le57\delta=114(d-t)\), giving \(d-t\ge t/113\). The matrices being completed are literal physical blocks; there is no assumption that a projector chosen from near-target blocks has bounded entries or that a rank-small algebraic error also controls valuations of an approximate scheme.
