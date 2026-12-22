# C1085. Exact rank eight for division quaternion algebras in characteristic two

Let \(D=[a,b)_K\) be a division quaternion algebra in characteristic two, with standard basis \(1,i,j,k=ij\) and relations \(i^2+i=a,\ j^2=b,\ ji=ij+j\). Then **its ordinary bilinear rank is exactly eight**, over its original field. This complements [Lysikov arXiv:1206.5501](https://arxiv.org/abs/1206.5501), whose eight-product two-component construction in Theorem 1 explicitly assumes characteristic different from two and uses signs that collapse in characteristic two. Here the two input bases are intentionally different. This exact-rank result does not yet settle the full characteristic-two formal border rank, which is 7 or 8.

The lower follows from C1084's exact companion rank six and two exact term cuts. From a hypothetical at-most-seven-term full formula, choose one second-input factor and the output vector of a different term. They dictate respectively a hyperplane and a removed output line. The division-algebra isotopy identifies the restriction with \(D\times D_0\to D/K1\), just as in C1082, using the polar form of the reduced norm (nondegenerate here too). Both chosen terms disappear; at most five remain, contradiction. Any field here admits \(\theta\ne0,1\): a finite field has no division quaternion algebra. Also \(a\ne0\), since \(X^2+X+a\) is irreducible in a division quaternion presentation.

## Eight products: an explicit two-component grid

Use the ordered input bases
\[
  (u_0,u_1,u_2,u_3)=(1,i,j,k),\qquad (v_0,v_1,v_2,v_3)=(1,i+1,j,k).
\]
Choose any \(\theta\in K\setminus\{0,1\}\) and put
\[
 w=\theta+i+j+(\theta/a)k,\qquad
 (d_1,d_2,d_3)=(\theta,1+\theta,a).
\]
Define four output vectors \(P_i\) and four \(Q_j\):
\[
 P_0=w,\quad Q_0=w+1,\qquad
 P_i=u_i+d_i(w+1),\quad Q_i=v_i+d_i w\quad(i=1,2,3).
\]
The following two scalar grids satisfy \(u_i v_j=\Lambda_{ij}P_i+\Gamma_{ij}Q_j\):
\[
\Lambda=\begin{bmatrix}
1&\theta&1+\theta&a\\
1&a/(1+\theta)&a/\theta&a\\
1&a/\theta&b/(1+\theta)&b\\
1&1+\theta&b\theta/a&b
\end{bmatrix},\qquad
\Gamma=\begin{bmatrix}
1&1&1&1\\
\theta&a/(1+\theta)&a/\theta&1+\theta\\
1+\theta&a/\theta&b/(1+\theta)&b\theta/a\\
a&a&b&b
\end{bmatrix}.
\]
This gives eight paired products: for \(X=\sum_i x_i u_i\), \(Y=\sum_j y_j v_j\), take \(x_i(\sum_j\Lambda_{ij}y_j)\) with output \(P_i\), and \((\sum_i\Gamma_{ij}x_i)y_j\) with output \(Q_j\).

The zeroth row and column express the definitions. On the diagonal, \(P_i+Q_i=(1+\theta,1+\theta,a)_i\) in the scalar axis and the products have scalar values \((a,b,ab)\). On the six off-diagonals, the true products in symmetric order are \(u_1v_2=u_2v_1=k\), \(u_1v_3=u_3v_1=k+a j\), \(u_2v_3=b+b i\), \(u_3v_2=b i\); the table gives these by direct substitution. In particular the left/right asymmetry in the last pair is retained.

Primary nuance: [Lysikov 2012](https://arxiv.org/abs/1206.5501) uses the general two-component criterion and solves the odd-characteristic quaternion ordinary problem. This is a new literal characteristic-two table with the known criterion, not a claim that the criterion itself is new. Search found no primary source for the characteristic-two nonsplit equality; independent priority and audit requests are appropriate before a public claim.
