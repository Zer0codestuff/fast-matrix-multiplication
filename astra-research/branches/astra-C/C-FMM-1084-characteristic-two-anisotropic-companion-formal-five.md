# C1084. Characteristic two reverses the quaternion companion's arithmetic border obstruction

Let \(K\) be an infinite field of characteristic two and \(q\) an anisotropic nonsingular ternary quadratic form, with polar radical of dimension one. In \(3\times3\) matrices let
\[
 S_q=\{M:y^T M y\in Kq(y)\}=\operatorname{Alt}_3+KQ,
\]
where \(\operatorname{Alt}_3\) means symmetric matrices with zero diagonal and \(Q\) is any representative of \(q\). This is a four-dimensional slice space. Then its **formal border rank over its own residue field is exactly 5**, while its ordinary rank is **exactly 6**. Below is a rational Laurent construction needing no root or field extension. This is the opposite behavior from the anisotropic non-two companion C1079, whose formal and ordinary ranks are both 6.

If \(D\) is a characteristic-two division quaternion algebra, its paired trace-zero/input and mod-scalars/output multiplication companion is precisely such an \(S_q\) for the reduced norm on the trace-zero space. Thus this result is about that actual nonsplit multiplication cut, not only a similar-shaped tensor. It **does not** give a seven-term formal approximation of full division quaternion multiplication in characteristic two.

## 1. Why exact rank five is impossible

The map from matrices to their quadratic forms has kernel \(\operatorname{Alt}_3\). A nonzero rank-one dyad maps to a nonzero product of two \(K\)-linear forms, so no dyad line lies in \(S_q\) by anisotropy. A five-term exact tape would span a five-space \(W\) containing \(S_q\), projecting to a pencil \(\langle q,h\rangle\). A normalized rank-one point of \(W\) corresponds to an ordered choice of the factors of a split conic of this pencil; each split member has at most two such dyads after projective scaling. Two distinct split members would each contain a projective \(K\)-line, and those two lines meet at a \(K\)-point common to the pencil, hence on \(q\), impossible. If the lines coincide the same contradiction follows from any point on that line. So \(W\) has at most two rational rank-one lines.

A six-term ordinary upper is also explicit. Write
\[
 q=x_0(ax_0+x_2)+x_1(x_0+bx_1+x_2)+x_2(x_0+x_1+cx_2).
\]
For each of these three split quadratics, take both ordered dyads. The three dyad differences give alternating coordinates (in order 01,02,12) equal to \((0,1,0),(1,0,1),(0,1,1)\), which have determinant one. Taking one ordered dyad of each also gives a representative of their sum \(q\). Thus the six dyads span \(S_q\) and its ordinary rank is six.

## 2. Five moving rational dyads with a prescribed limiting span

Choose coordinates in which the polar form is \(x_0x_1\), after scaling \(q\), and its radical is the third coordinate. Thus
\[
 q=a x_0^2+b x_1^2+c x_2^2+x_0x_1,\qquad b,c\ne0.
\]
The binary form \(b x_1^2+c x_2^2\) is anisotropic. Take the five-space extending \(S_q\) with quadratic pencil \(\langle q,x_0^2\rangle\). Let \(E_{ij}\) denote elementary matrices, \(A_{ij}=E_{ij}+E_{ji}\), and \(Q=E_{01}+bE_{11}+cE_{22}\) (we may remove \(a x_0^2\) in the pencil).

Choose five \(K\)-points \((x_i,y_i)\) on the affine conic
\[
        c x^2+b y^2+x=0
\]
such that the rows \((1,x_i,y_i,x_i^2,x_i y_i)\) are independent. Such points exist: the smooth projective conic has \([0:0:1]\), a parametrization \(x=(c+b\lambda^2)^{-1}\), \(y=\lambda(c+b\lambda^2)^{-1}\), and hence Zariski-dense \(K\)-points. The five functions are linearly independent on it, because the only homogeneous quadratic vanishing on the conic is a multiple of its equation, and that equation has a nonzero \(y^2\) coefficient. Independence of their evaluations at five points follows by choosing them successively from the dense set.

Make the five rank-one matrices
\[
 R_i(\varepsilon)=
 \begin{bmatrix}1\\\varepsilon x_i\\\varepsilon y_i\end{bmatrix}
 \begin{bmatrix}1&\varepsilon x_i+\varepsilon^2 x_i^2/b&\varepsilon y_i\end{bmatrix}.
\]
Using \(y_i^2=(c/b)x_i^2+x_i/b\), the expansion in characteristic two is
\[
 \begin{split}
 R_i(\varepsilon)=E_{00}
 &+\varepsilon x_i(A_{01}+\varepsilon E_{22}/b)
 +\varepsilon y_i A_{02}\\
 &+\varepsilon^2(x_i^2/b)Q+\varepsilon^2 x_i y_i A_{12}
 +O(\varepsilon^3).
 \end{split}
\]
Apply the constant inverse of the five evaluation rows, then divide the second/third recovered vectors by \(\varepsilon\) and fourth/fifth by \(\varepsilon^2\), with the constant \(b\) as needed. This provides a Laurent-combination basis with respective limits \(E_{00}, A_{01}, A_{02}, Q, A_{12}\). These span the desired extension of \(S_q\). Taking the four prescribed limiting slices as fixed combinations gives a genuine five-term Laurent approximation whose factors and scalars lie in \(K((\varepsilon))\).

The geometric lower five follows from the C1062 Koszul rank-nine companion after extension to the split case (equivalently all nonsingular ternary quadratics over the algebraic closure are similar, so this slice space is conjugate by long congruence to that companion). Since geometric rank is lower than the base-field formal notion, the base-field formal result is sharp.

## 3. Identification with the division quaternion cut

Let \(U\) denote the trace-zero subspace, which in characteristic two contains \(1\), and pair output \(D/K\) with \(U\) via the perfect reduced-trace pairing. The restriction of reduced norm to \(U\) is a nonsingular ternary quadratic of polar rank two; its radical is \(K1\) and its value there is nonzero. For pure \(Y\in U\), Cayley–Hamilton gives \(Y^2=q(Y)1\) in characteristic two. Thus
\[
 T(X,Y,Y)=\operatorname{trd}(YXY)=\operatorname{trd}(X)q(Y).
\]
The four short slices are independent: if \(T(X,\cdot,\cdot)=0\), then \(XU\subset K1\); for \(X\ne0\) this contradicts divisional invertibility and \(\dim U=3\). So the image is all of \(S_q\). A division quaternion has anisotropic norm and therefore anisotropic \(q\). No real ordering, inseparable field extension, or trace-halving operation is used.

Concrete instance: \(K=\mathbb F_2((u))\), unramified cyclic quaternion \(D=(L/K,\sigma,u)\). Its pure norm can be put in the displayed form with \(a=b=1,c=u\) by rescaling the radical and total form. The binary restriction \(y_1^2+u y_2^2\) is inseparably anisotropic; the five-point conic parametrization over \(K\) still works literally. The contrast is precisely the triple-root, double-tangent case excluded by the characteristic-different-from-two conjugate-pair argument.

Exact F₂(u) control: fmm_C1084_char2_anisotropic_companion_exact_control.py multiplies the denominator-cleared Laurent dyads independently, verifying all 135 coefficients through degree two. Parameters \(0,1,u,u^2,1+u\) give cleared evaluation determinant \(u^5+u^8+u^9+u^{12}\), nonzero. JSON SHA256 28f556cd8bd0bae79ec95326a063458d2367126aa2c228b2bb96725bff461b5a.
