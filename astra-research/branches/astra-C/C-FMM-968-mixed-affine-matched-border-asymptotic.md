# C968 — geometric border rank of the mixed affine bracket through its second term

Local candidate, not an ordinary physical dot-product decomposition. Let \(q\ge3\) be prime and let affine edges be \((a,b)\to (x,y)\) when \(y=ax+b\) over the **index** field \(\mathbf F_q\). There are \(q^3\) edges and \(q^2\) vertices on each side. The output on edge \(ij\) is the alternating product \(x_i y_j-x_j y_i\), with simple ordered factors \(x\) and \(y\) on two **mixed** input legs obtained from a width-two physical dot problem by regrouping lanes. Over the algebraic closure of any **coefficient** field,
\[
 q^3+q^2-q \;\le\; \underline R(T_q) \;\le\; q^3+q^2.
\]
The lower bound improves to \(q^3+q^2-q+1\) if coefficient characteristic is not \(q\). In the same mixed partition C958/C966 give ordinary rank \(q^3+2q^2-O(q)\), so the coefficient of \(q^2\) differs. This is only this sparse tensor family and not standard matrix multiplication rank or exponent. There is no claim of general prime power index sizes.

## 1. Laurent upper works on any bipartite graph

For any chosen left-to-right orientation the product
\[
 P_{ij}=(x_i-t x_j)(y_j+t^{-1}y_i)
\]
satisfies \(P_{ij}-t^{-1}x_i y_i=T_{ij}-t x_j y_j\). Hence for nonzero \(t\) the resulting tensor uses one product per edge and one per vertex of just the first side, and has polynomial outputs specializing to \(T_G\). Reverse if the other side is smaller. More generally orient with all tails in a vertex cover to get \(|E|+\tau(G)\). This is a geometric border-rank bound, not a way to evaluate exactly at \(t=0\).

## 2. First Koszul flattening and the explicit projection

Work over an algebraically closed coefficient field \(K\). Put \(I=\mathbf F_q\setminus\{0,1\}\) and write \(\xi_i=1/i\) for \(i\in I\). Use \(A=K^{q+2}\) with basis \(e_i\) for \(i\in I\), plus \(A_0,A_1,B_0,B_1\). Project the first mixed leg as follows:
\[
 \ell_{i,b}=e_i+B_0\quad(i\in I),\quad
 \ell_{0,b}=A_0,\quad\ell_{1,b}=A_1;
\quad
 \ell_{\xi_j,y}=e_j+A_0+r_j(y)A_1\quad(j\in I),\quad
 \ell_{0,y}=B_0,\quad\ell_{1,y}=B_1 .
\]
The first set of vertex subscripts is on the left side, the second on the right. When \(\mathrm{char}\,K\ne q\), put \(r_i(y)=\zeta^{iy}\) with \(\zeta\) a primitive \(q\)th root. Otherwise put \(r_i(y)=y^i\), using the integer representative \(2\le i\le q-1\) and the canonical prime subfield. Signs and powers in \(\mathbf F_q\) are index arithmetic until a character or polynomial is evaluated.

The first Koszul map sends edge vector \(u_{ij}\in A\) to \(\ell_i\wedge u_{ij}\) at vertex \(j\) and \(-\ell_j\wedge u_{ij}\) at \(i\), summing incidences. Each rank-one term contributes rank at most \(q+1\), in every characteristic. If nullity is \(H\), this gives
\[
 \underline R\ge \left\lceil\frac{q^3(q+2)-H}{q+1}\right\rceil.
\]

At any vertex, the projections of its \(q\) neighbors are independent (one of every class). The local condition \(\sum_j\ell_j\wedge u_j=0\) is exactly: all \(u_j\) lie in their \(q\)-span, and their coefficient matrix in the neighbor basis is symmetric, including in characteristic 2. Proof: extend the neighbor vectors to a basis of \(A\). Wedges with a vector of the complement detect each corresponding coefficient independently, and within the span the paired coefficients must be equal. At edge between line \((a,b)\) and point \((x,y)\), the two descriptions have common active coefficients \(f_{a,b,x;s}\) along \(e_s\), and their extra ambient coordinates are uniquely determined:
\[
 (u_e)_{A_0}=\sum_s f_{a,b,x;s},\quad
 (u_e)_{A_1}=\sum_s r_s(b+a\xi_s)f_{a,b,x;s},\quad
 (u_e)_{B_0}=\sum_s f_{a,b,x;s},\quad
 (u_e)_{B_1}=0 .
\]
The last coordinate plus local symmetry forces \(u_e=0\) at \(x=1\). At \(x=0\) the active row values come from the \(B_0\) column symmetry; at \(a=0,1\) they come from the relevant \(A_0,A_1\) column symmetry. In particular every array is determined by its active-on-both-sides part; explicit formulas (write \(f_{a,b,j;s}\) for \(x=\xi_j\)):
\[
 \begin{split}
 f_{i,b,x=0;t}&=\sum_s f_{i,b,t;s}\quad(i\in I),\\
 f_{a,b,j;t}&=\sum_s R_{a,s}(b+(a-t)\xi_j+t\xi_s)
                       f_{t,b+(a-t)\xi_j,j;s}\quad(a=0,1),\\
 R_{0,s}(y)&=1,\qquad R_{1,s}(y)=r_s(y).
 \end{split}
\]
The active coefficients at a double-inactive edge are fixed by the first of these formulas, now with inactive \(a\), or the analogous one from the point. In proofs below their equality gives valid extra constraints; no use of sufficiency of a truncated set of constraints.

## 3. Active permutation orbits and the unsheared chart

For active triples \((i,j,s)\), center symmetry identifies both elementary swaps
\[
 f_{i,b,j;s}=f_{i,b,s;j}
            =f_{s,b+(i-s)\xi_j,j;i}.
\]
The two equalities are separate operations on the original tuple. For three distinct labels, three alternations give the shift \((j-s)\xi_i+(s-i)\xi_j+(i-j)\xi_s\). It is nonzero: the points \((i,1/i),(j,1/j),(s,1/s)\) have nonzero area, since a line meets the nondegenerate hyperbola in at most two points. As \(q\) is prime, one nonzero translation is transitive. All six permutations and all \(b\) therefore have a single constant \(C_{\{i,j,s\}}\). A triple with two equal labels has three positions, with two nontrivial swaps forming a path and the fixed-label swaps acting trivially on \(b\). It has a function of one index argument; all equal has a function as well.

Fix distinct \(i,j\). Normalize the two repeat functions \(X,Y\) to be the \(f_{i,b,j;i}\) and \(f_{j,b,i;j}\) values at \(b=y-1\) respectively, i.e. \(X_y=f_{i,y-1,j;i}\), \(Y_y=f_{j,y-1,i;j}\). Put \(u=1-i/j\), \(v=1-j/i\) in the index field. The equations comparing active labels \(i,j\) at left \(a=0\) and at right \(x=0\) give
\[
 D_u X=D_v Y,\qquad D_{-v} X=D_{-u}Y,\qquad
 D_z F(y)=F(y+z)-F(y).
\]
For instance, toward the left inactive \(a=0\), the variable \(X\) contributes at \(y+u\) and \(y\), and \(Y\) at \(y+v\) and \(y\). Toward the right inactive \(x=0\), using \(b\) instead of \(y\) just shifts the common index \(y=b+1\), and coefficient \(X\) shifts by \((j-i)\xi_i=-v\), \(Y\) by \((i-j)\xi_j=-u\). Distinct triples cancel because constants are invariant under these matches.

For a nonopposite pair \(i+j\ne0\), both \(u\pm v\ne0\): \(u=v\) would give \(i^2=j^2\) and \(u=-v\) would give \((i-j)^2=0\). The determinant of the commuting difference operators, up to sign, is \((Z^u-Z^v)(1-Z^{-u-v})\) with \(Z\) the shift by 1. Each factor has gcd \(Z-1\) with \(Z^q-1\). If coefficient characteristic is not \(q\), this forces \(X,Y\) constant (square-free shift polynomial). In characteristic \(q\), it initially forces both to lie in \(\ker(Z-1)^2\), i.e. be affine functions of \(y\); their slopes satisfy \(uX'=vY'\) and \(vX'=uY'\), so they are constants as well. If \(j=-i\), then \(u=v=2\), so merely \(X-Y\) is constant.

## 4. Sheared chart removes every distinct triple and nonopposite repeat

At left \(a=1\) compare active columns \(i,j\). For any nonopposite pair their repeat functions are constants just like the distinct functions, so the equation has the form
\[
 \sum_{s\in I} C_{i,j,s}\bigl[
 r_s(b+(1-i)\xi_j+i\xi_s)-r_s(b+(1-j)\xi_i+j\xi_s)\bigr]=0.
\]
For \(s=i,j\), \(C_{i,j,s}\) denotes the respective constant repeat, and otherwise the distinct triple constant. The shifts' difference is
\[
 \Delta(i,j,s)=(i-j)\left(\frac1s+\frac{1-i-j}{ij}\right).
\]
Each nonzero difference contributes a nonzero multiple of a distinct character in characteristic different from \(q\): the relevant function values are independent by the ordinary \(q\)-point Fourier Vandermonde. In characteristic \(q\) the corresponding polynomial has degree \(s-1\) and nonzero leading coefficient \(s\Delta(i,j,s)\). Different degrees are independent as functions on \(\mathbf F_q\), since all degrees \(<q\). Thus every \(C_{i,j,s}\) with \(\Delta(i,j,s)\ne0\) is zero.

For a nonopposite pair, \(\Delta(i,j,i)\) and \(\Delta(i,j,j)\) are nonzero since \(i,j\ne1\). For a distinct triple, put \(z(i,j,s)=ij-si-sj+s\); it vanishes precisely when \(\Delta\) vanishes. The cyclic difference \(z(i,j,s)-z(j,s,i)\) is \((i-s)(2j-1)\). Hence not all three cyclic values can vanish. If one pair is opposite, write \(s=-i\); simultaneous vanishing for the other two pairs would give \(j=1/2\), then \(z(i,j,s)=i^2\ne0\). At most one pair is opposite. Therefore a distinct triple always has a nonopposite pair with \(\Delta\ne0\), and all distinct constants vanish.

## 5. Opposite pairs and all-equal labels

Let \(j=-i\), \(d=\xi_i\). On left \(a=1\), with no remaining distinct contributions, the same general symmetry gives \(D_2(r_i X)(b-d)=D_2(r_j Y)(b+d)\). Since \(2\ne0\) in the index field and this is a full prime cycle, for some constant \(C_1\),
\[
 r_i(y)X_y-r_j(y+2d)Y_{y+2d}=C_1.
\]
Together with \(Y-X=C_0\), this bounds the freedom of each opposite pair by at most four in coefficient characteristic \(q\): at \(y\ne0,-2d\) these two monomial map coefficients are both nonzero, and the recurrence transports \(X\) along the shift by \(2d\). Excluding two edges of the cycle leaves two paths governed by one initial value each, plus \(C_0,C_1\).

When coefficient characteristic differs from \(q\), all opposite repeats actually vanish. At active right abscissa \(\xi_j\), compare the two inactive left labels \(a=0,1\). At fixed \(y\), the active coordinates \(j,i\) of the \(a=0\) vector are \(Z_j(y)+Y_y,\ X_{y+2}+Y_y\), where \(Z_j(y)=f_{j,y-1,j;j}\) is all-equal. For the \(a=1\) vector these coordinates are \(r_j(y)Z_j(y)+r_i(y-2)Y_y,\ r_i(y+2)X_{y+2}+r_j(y)Y_y\). There are no other nonzero coordinates. Equality of the cross \(A_0,A_1\) entries gives
\[
 [r_i(y)-r_i(y+2)]X_{y+2}+[r_i(y)-r_i(y-2)]Y_y=0.
\]
Swapping \(i,j\) likewise gives the corresponding equation for \(Y\). If \(z=\zeta^{2i}\ne1\), these reduce to \(X_{y+2}=z^{-1}Y_y,\ Y_{y+2}=zX_y\). Thus \(X_{y+4}=X_y\), both are constants, and the distinct-frequency argument for \(\Delta(i,j,i),\Delta(i,j,j)\ne0\) now also kills the opposite pair.

Finally the kernel elements with no opposite repeats have no all-equal contribution either. At the both-inactive edge \(a=0,x=0\), comparing the two determinations of its active coordinate \(i\) gives \(Z_i(b)=Z_i(b+1)\), hence constant. At \(a=1,x=0\) the same comparison gives \(r_i(b+\xi_i)Z_i=r_i(b+1)Z_i\). Since \(\xi_i\ne1\), the function difference is nonzero in both coefficient regimes, forcing \(Z_i=0\). Thus the entire nullity injects into the ledger of opposite pair functions in characteristic \(q\), and is zero otherwise. The active set has at most \((q-3)/2\) opposite pairs, so \(H\le2(q-3)\) in characteristic \(q\). Dividing the Koszul rank by \(q+1\) gives the promised integer bounds.

## 6. Replay and prior scope

Run fmm_C968_mixed_affine_sheared_koszul.py. It independently constructs the full original sparse Koszul matrix for \(q\le7\), and separately builds the smaller kernel from active permutation orbits and *all* inactive symmetry conditions. It compares exact ranks in characteristics 2, \(q\), and other primes using finite coefficient fields with the required roots. Larger compressed controls appear in C-FMM-968-mixed-affine-sheared-koszul.log. The prior simpler \(q+1\)-dimensional unsheared projection in fmm_C968_mixed_affine_koszul.py gave the weaker leading coefficient \(5/6\) for the correction, not the current bound. Finite nullity zero in the small characteristic-\(q\) tests is not a uniform injectivity claim in that regime.

Known inputs: Fawzi et al. (Nature 2022 Fig. 4) and Liu (2026, §6) for the dense **ordinary** exterior product, see C966. Ye–Lim, *Fast Structured Matrix Computations: Tensor Rank and Cohn–Umans Method*, §10 (https://www.stat.uchicago.edu/~lekheng/work/struct.pdf) treats the ordinary and border ranks of the complete small skew matrix-vector formats and uses the ordinary Koszul criterion. Those are different from matching the second term for the sparse affine mixed bracket. No absolute novelty claim; comparison with width-two **physical** partition is not a comparison of the same ordinary three-mode tensor.
