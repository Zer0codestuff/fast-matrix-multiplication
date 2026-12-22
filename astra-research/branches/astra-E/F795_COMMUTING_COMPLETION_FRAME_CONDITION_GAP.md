# F795. Quantitative gap for a saturated commuting completion near full short-width MM

Private valuation lemma extending F794. It is a necessary frame singularity, NOT a proof of an even-width border lower bound. Let the physical blocks \(X,Y,Z\) over a DVR fraction field agree modulo ε^m, \(m>0\), with the normalized MM matrices \(X_0,Y_0,Z_0\) of F794. Assume a simultaneous commuting completion with t defect dimensions. Put \(S=(F_X,F_Y)\) as F794, invertible since [X,Y] is a unit. For any choice of defect basis and bounded invertible physical frames, with entrywise minimum valuation \(\nu\), define
\[
 \kappa=-\nu(S^{-1})-\nu(S)\ge0 .
\]
Then \(\kappa\ge m/2\). This holds in every characteristic. In particular a bounded-condition frame (including after common rescalings) cannot witness a border saturation of positive error order.

## Exact block chart and valuation bookkeeping

Write \(J=[X,Y]\), \(L=[X,Z]J^{-1}\), \(M=[Y,Z]J^{-1}\), so physical \(L-X,M-Y\) have valuation ≥m by the target identities and that J is a unit. In S coordinates conjugation loses at most κ. The exact top-left completion equations put \(X_*=L'\) and \(Y_*=M'\) in the structured forms of F794,
\[
 X_*=\begin{pmatrix}U&V-A\\0&D\end{pmatrix},\qquad
 Y_*=\begin{pmatrix}A&0\\B&V\end{pmatrix},\qquad D=U-B.
\]
Write \(e=m-2\kappa\). Suppose e>0. All blocks of these structured matrices and the actual normalized \(X',Y'\) have valuation ≥−κ, and their differences have valuation ≥m−κ. Hence every quadratic relation of the physical target—X²=Y²=0, XY+YX=I—holds on X*,Y* modulo valuation at least e: the exact conjugated target residuals cost at most κ and replacing either factor costs at most 2κ. The graph pencil still intertwines \(X_*+\lambda Y_*\) with \(U+\lambda V\) exactly. Thus \(U^2,V^2,UV+VU-I\) have valuation ≥e by reading its first block on (I;λI) coefficientwise. The two diagonal block equations as in F794 now give \(\nu(D^2),\nu(A^2),\nu(AD+DA-I)\ge e\).

The genuine top-right equations determine the actual defect diagonals, giving
\[
  D_X=U-2B+O(\varepsilon^{m-\kappa}),\qquad
  D_Y=2A-V+O(\varepsilon^{m-\kappa}).
\]
In the bottom-right equation replace \(J'=[X',Y']\) by \([X_*,Y_*]\); the difference has valuation ≥e. By the same expansion as F794, this gives \(\nu(3[D,A])\ge e\).

If char≠3, then [D,A] has valuation ≥e, so \(2DA-I\) and \(2AD-I\) do too. Characteristic two is immediately impossible. Otherwise use also D²,A² almost zero. Multiplying \(2AD-I\) on the left by D and writing \(DAD=D^2A+D[A,D]\) proves
\[
 \nu(D)\ge e+\min(\nu(D),\nu(A)).
\]
The symmetric calculation gives the same inequality for \(\nu(A)\). Taking the minimum contradicts e>0, since A,D cannot both be zero modulo the relation AD+DA≈I. This argument does not assume the transformed matrices are integral.

If char=3, the genuine bottom-left equation is \(J'_{1*}X'+J'_{2*}Y'=(D_X,D_Y)J'\). In physical coordinates \([J,X]-2X,[J,Y]+2Y\) have valuation ≥m, so after S conjugation they cost only κ. Moving J' to the right in that bottom-left equation, then replacing X',Y' and D_X,D_Y by their structured expressions, gives
\[
 \nu(3(B,V-A)J'+2(D,-A))\ge e
\]
(the products with J' cost at most an additional κ). Thus D,A both have valuation ≥e, again contradicting their anticommutator. All estimates use only the normalized physical differences, independent of how fast individual term coefficients diverge.

## Boundary

A border arc can have κ≥m/2, and the width-torus-fixed spectral coalescence of F792 positively suggests this. Nothing here rules out high-pole arcs or claims that exact completion existence is a closed condition. The lemma isolates a valuation threshold at which the exact obstruction cannot simply be bypassed by choosing an ill-behaved physical basis.
