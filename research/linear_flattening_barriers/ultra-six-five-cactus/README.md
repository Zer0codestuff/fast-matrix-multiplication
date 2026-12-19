# A fixed five-slice separation from all linear flattenings

Work over an algebraically closed field of characteristic zero. The main construction gives \(5\times N\times N\) tensors with **cactus rank exactly \(N\)** and **geometric border rank at least \(N+\lfloor a/16\rfloor+1\)**, for \(N=4a+30\) and \(a\ge520\). Asymptotically the dimension comparison yields \(N+(1/32-o(1))N\). Every linear flattening in the ordinary rank-method sense, with arbitrary matrix size and normalization by its maximum rank on simple tensors, certifies at most \(N\). The ordinary matrix slice attains \(N\). This is a fixed-five-slice separation, not a result about the ordinary matrix multiplication tensor or a global priority claim. Contrast the cubic-format [Lovitz separation](https://arxiv.org/abs/2610.08504) and the [geometric rank-method discussion of Landsberg and Michałek](https://www.cambridge.org/core/journals/forum-of-mathematics-pi/article/new-lower-bounds-for-matrix-multiplication-and-operatorname-det3/170334CE1BE6A9604BD4D941258326F3).

A companion structural result is that, when **any factor has dimension at most three**, the cactus variety equals the secant variety at every index. Thus the cactus mechanism of the five-slice result cannot provide a separation at three slices. This does not make linear flattenings sufficient at three slices, and it does not settle four slices.

## 1. Three-slice equality and the linear-flattening obstruction

Let a tensor lie in the span of a finite scheme \(Z\) of length \(r\) on the Segre. In each projective factor choose a linear coordinate nonvanishing at every support point. With these trivializations on \(Z\), the coordinates are functions \(f_i,g_j,h_k\) in the finite algebra \(R=\Gamma(Z,\mathcal O_Z)\), and a linear functional \(\lambda:R\to K\) gives the tensor as
\[
  T_{ijk}=\lambda(f_i g_j h_k).
\]
Indeed the span is the image of the dual of the section-restriction map; it is not necessary that the restriction be surjective. A choice of basis in the first factor makes \(f_0=1\).

If the first factor has dimension at most three, take the two multiplication operators \(M_{f_1},M_{f_2}\) (missing operators can be set to zero) on the \(r\)-dimensional algebra. They commute, and the slices are \(BC,BM_{f_1}C,BM_{f_2}C\), where the \(k\)-th column of \(C\) is \(h_k\) and \(B(w)_j=\lambda(g_jw)\). By [the irreducibility theorem for the variety of commuting pairs](https://doi.org/10.2307/1970336), pairs with a common eigenbasis are dense: the open set with the first matrix having distinct eigenvalues is nonempty. The corresponding compressed diagonal triples are sums of at most \(r\) simple tensors. Hence \(T\) has border rank at most \(r\). Taking closures gives the equality of cactus and secant varieties; the reverse containment uses reduced schemes. Nothing here requires an invertible slice or square slices. The statement concerns the closure of spans, not the assertion that the *actual* cactus rank must equal border rank for each tensor.

Now take any linear flattening \(L\) whose maximum rank on simple tensors is \(\rho\). The universal matrix \(L(f\otimes g\otimes h)\) has all \((\rho+1)\)-minors identically zero as polynomials in the three vector coordinates. For the \(R\)-valued vectors above, add \(t\) times constant vectors giving a nonzero \(\rho\)-minor. The chosen minor has invertible determinant in \(R((t))\), since the top-degree coefficient is a nonzero scalar and in every residue factor the series is nonzero. Gaussian elimination and the vanishing larger minors factor the perturbed \(R((t))\)-linear map through \(R((t))^\rho\). As a \(K((t))\)-linear map it then has rank at most \(\rho r\). Restrict the input to scalars and apply \(\lambda\) on output; linearity identifies the resulting matrix at \(t=0\) with \(L(T)\). Rank can only decrease there. Thus \(\operatorname{rank}L(T)\le\rho r\). This proves the claimed all-linear obstruction independently of the shape, subdeterminant, or preprojection used by the method.

## 2. A large family of four self-adjoint commuting operators

Fix \(M=U\oplus V\oplus W\), of dimensions \(a,2a,a\), with nondegenerate symmetric pairing \(\beta\) identifying \(U,W\) as mutual duals, and standard dot product on \(V\). Choose \(L_i:U\to V\) and symmetric \(P_i:U\to W\) for \(i=1,\ldots,4\). The operators
\[
 X_i=\begin{bmatrix}0&0&0\\L_i&0&0\\P_i&L_i^{\mathsf T}&0\end{bmatrix}
\]
are self-adjoint; every product of three is zero. They commute exactly when all six \(L_i^{\mathsf T}L_j\) for \(i<j\) are symmetric. Varying the isotropic bottom space \(W\) adds \((5a^2-a)/2\) parameters. Explicitly its graph over the original \(W\) is \((Kw-\frac12 Y^{\mathsf T}Yw,Yw,w)\) for \(Y:W\to V\) and skew \(K:W\to U\), with a polynomial isometry to the graph given by the unit upper-triangular blocks \((1,2)=-Y^{\mathsf T}\), \((2,3)=Y\), \((1,3)=K-\frac12 Y^{\mathsf T}Y\).

In fixed graded coordinates, choose \(L_i\) successively. These are linear constraints on each \(L_i\) once its predecessors are chosen. Use two disjoint standard inclusions \(L_1,L_2:K^a\to(K^a)^2\), \(L_3=(D_1,D_2)^{\mathsf T}\), and \(L_4=(0,D_2)^{\mathsf T}\), with \(D_1=\operatorname{diag}(1,\ldots,a)\) and \(D_2=D_1+\mathbf 1\mathbf 1^{\mathsf T}\). These satisfy all symmetry conditions. \(D_2\) has simple spectrum: its rank-one-update secular equation has one simple root in each interval between successive diagonal entries and one above the largest, with no root at a pole. At the witness the \((i-1)a(a-1)/2\) equations in step \(i\) are independent. In steps two and three the first two inclusions read distinct blocks, and in step four the residual equation on two symmetric blocks is onto the skew space by varying the commutator with \(D_1\). Fix a Cramer pivot for each step that is nonzero at this witness; the resulting rational open chart has \(8a^2-3a(a-1)\) free \(L\)-parameters. The \(P_i\) add \(2a(a+1)\). Also \(\operatorname{im} X_1^2=W\) at the witness, and on an open subset, so the bottom space can be recovered uniquely. The polynomial graph coordinates and all \(L_i,P_i\) can be recovered once \(W\) is known. Thus the tuple family, with fixed form \(\beta\), has dimension
\[
 d_M=(19a^2+9a)/2.
\]

For use in the count, the dimension of invariant symmetric bilinear forms on \(M\) is at most \((a^2+5a)/2+1\) generically. Verify at the witness with all \(P_i=0\). An invariant form is \(\beta\) composed with a self-adjoint endomorphism commuting with the tuple. Such an endomorphism preserves \(W=\operatorname{im}X_1^2\) and \(W^\perp\). Write the diagonal blocks as \(P,R,P^{\mathsf T}\), the lower off-diagonal blocks as \(Q,S,Q^{\mathsf T}\) with \(S\) symmetric, and split \(Q\) into two stacked \(a\times a\) blocks \(Q_i\). The first two commuting equations imply \(R=\operatorname{diag}(P,P)\), \(P=P^{\mathsf T}\), \(Q_i=Q_i^{\mathsf T}\). The third forces \(P\) to commute with \(D_1,D_2\), making it scalar, and the last two impose \([Q_1,D_1]+[Q_2,D_2]=0,\ [Q_2,D_2]=0\). These give independent equations onto two copies of the skew space: first choose \(Q_2\) for the second output, then \(Q_1\) for the first. For any symmetric simple-spectrum matrix the commutator from symmetric to skew matrices is onto by orthogonal diagonalization, or by checking the off-diagonal entries in an orthogonal eigenbasis. Thus \(Q\) contributes \(2a\), \(S\) contributes \(a(a+1)/2\), and \(P\) contributes one. Upper semicontinuity of the kernel of the invariant-form equations gives the generic bound. This step does not assume that a general smoothable self-adjoint tuple is smoothable with its form held fixed.

## 3. Frobenius envelope without doubling the large module

Set \(A_0=K[x_1,x_2,x_3,x_4]/(x_1,x_2,x_3,x_4)^3\), of dimension 15, with \(x_i\) acting on \(M\) by \(X_i\). This is an \(A_0\)-module since the operators commute and all triple products vanish. The form \(\beta\) is \(A_0\)-balanced by self-adjointness. Define the algebra
\[
 R=A_0\oplus M\oplus A_0^\vee,\quad
 (b,m,f)(b',m',f')=(bb',bm'+b'm,bf'+b'f+\gamma(m,m')),
 \qquad
 \gamma(m,m')(z)=\beta(zm,m').
\]
Here \(A_0^\vee\) has the usual dual action \((bf)(z)=f(bz)\). Commutativity and associativity follow from balancedness; the only nontrivial mixed identity is \(\gamma(bm,m')=b\gamma(m,m')=\gamma(m,bm')\). Products of three elements of \(M\oplus A_0^\vee\) vanish; with \(A_0\) local, the envelope is local. The functional \(\lambda(b,m,f)=f(1)\) gives the perfect pairing \(f'(b)+f(b')+\beta(m,m')\). This is fixed throughout the family. Multiplication by \(x_i\) is the block direct sum of its fixed actions on \(A_0,A_0^\vee\) and \(X_i\) on \(M\). Thus \(N=\dim R=4a+30\), not twice the size of \(M\).

Take the tensor from \(\lambda(e_i g_j h_k)\), where the first five entries \(e_i\) are \(1,x_1,\ldots,x_4\), and the other two coordinate lists are an \(R\) basis including \(1\). These lists embed \(\operatorname{Spec}R\) as a finite scheme on the Segre, because one of the full coordinate lists already gives a closed immersion in its unit affine chart. The tensor is in its span. The first slice is the perfect Gram matrix, so the cactus rank is exactly \(N\), by the linear-flattening obstruction or directly by projecting the scheme to the two factors. Normalizing the first slice to identity recovers the four multiplication operators as the other slices, up to convention for left or right normalization.

## 4. Border-rank dimension comparison

The envelope tuple family with fixed perfect form has dimension \(d_M\). Its generic space of invariant symmetric forms has dimension at most
\[
 c_R=(a^2+5a)/2+1+120a+465.
\]
Use the preceding bound on the \(M\)-by-\(M\) block, allow all \(4a\cdot30\) cross entries, and all \(30\cdot31/2\) remaining symmetric entries. Conjugate the tuples by arbitrary \(\mathrm{GL}_N\), transferring the perfect form along with the tuple. The family of pairs (tuple, form) has dimension at least \(d_M+N(N+1)/2\): in the map from the fixed-form family and \(\mathrm{GL}_N\), the fiber at a pair has at most the dimension of the orthogonal group of the fixed form. Forgetting the form costs at most \(c_R\) on the open centralizer chart. Thus the family of normalized four-tuples has dimension at least
\[
 d_M+\frac{N(N+1)}2-c_R=17a^2+4a-1.
\]
This count is for general similarity classes, not for deformations preserving a form.

The cone of \(5\times N\times N\) tensors of border rank at most \(q\) has dimension at most \(q(2N+3)\). On the chart with invertible first slice, the normalized-tuple locus has dimension at most \(q(2N+3)-N^2\), because the first slice is an independent \(\mathrm{GL}_N\) factor on that chart. For \(q=N+k\), the difference from the displayed family dimension is at least
\[
 a^2-248a-991-(8a+63)k.
\]
Thus every integer \(k<(a^2-248a-991)/(8a+63)\) is excluded, and the strongest bound from this count is
\[
 \underline R(T)\ \ge\ N+\left\lceil\frac{a^2-248a-991}{8a+63}\right\rceil .
\]
In particular, for \(k=\lfloor a/16\rfloor\) and \(a\ge520\) the difference is at least \(a^2/2-(4031/16)a-991>0\), giving the convenient uniform bound \(N+\lfloor a/16\rfloor+1\), whose additive ratio tends to \(1/64\). The sharper quotient is \(a/8-O(1)\), giving the separate asymptotic \(N+(1/32-o(1))N\). The cactus rank and strongest linear flattening bound both equal \(N\). These are geometric dimension conclusions, not deductions from finite-field computations.

## Integer specialization and exact replay

[Effective specialization](INTEGER.md) describes a specified deterministic integer family of polynomial arithmetic circuit size and a randomized polynomial-bit construction. The deterministic integers need not have polynomial expanded binary length.

Run:

    python3 -B replay.py | diff -u results.json -
    shasum -a 256 -c SHA256SUMS

The verifier independently constructs four modular module witnesses, forms their commuting and invariant-symmetric-form equations, and checks all sequential chart ranks. At two sizes it constructs the full envelope multiplication table, checks all 128,960 basis triples for associativity, verifies the perfect Gram matrices, and checks the five Koszul matrices on the small factor. Their normalized ranks all equal the envelope size. These checks verify the algebraic mechanism, not the characteristic-zero generic border ranks of the small replay sizes. The latter lower bound is supplied by the dimension argument for large sizes.
