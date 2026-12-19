# Larger fixed slice factors: the linear-method ratio can be arbitrarily large

For each fixed \(k\ge5\), there are \((k+1)\times N\times N\) Frobenius-envelope tensors, with \(N=2a+2(k+1)\) tending to infinity, whose cactus rank and strongest arbitrary linear-flattening estimate are both \(N\), but whose geometric border rank is at least
\[
 \left(\frac{k+12}{16}-o(1)\right)N.
\]
Thus any fixed multiplicative separation is possible with a first-mode size that is constant as \(N\) grows (the slice count depends on the desired separation). This companion argument does not give the positive fixed-five-slice gap; that needs the three-layer module in the [main theorem](README.md).

Let \(M=U\oplus W\), the two summands of dimension \(a\), with the standard hyperbolic symmetric form. Choose any \(k\) maps \(X_i:U\to W\) with symmetric matrices \(S_i\), extending them by zero on \(W\). All pair products vanish and the maps are self-adjoint. Varying the isotropic maximal subspace \(W\) adds \(a(a-1)/2\) parameters. A generic \(X_1\) has image \(W\), so the tuple recovers the choice of subspace. The resulting family of tuples with fixed form has dimension
\[
 d_M=\frac{a(a-1)+ka(a+1)}2.
\]

The space of invariant symmetric bilinear forms on \(M\) has generic dimension at most \(a(a+1)/2+1\). Verify at a witness \(S_1=I\), \(S_2\) diagonal with distinct entries, \(S_3\) the all-ones matrix. A commuting self-adjoint endomorphism preserves \(W\) and has block form \(\bigl[\begin{smallmatrix}P&0\\Q&P^{\mathsf T}\end{smallmatrix}\bigr]\) with \(Q\) symmetric. The commuting conditions force \(P\) symmetric and commuting with the latter two matrices, hence scalar. All symmetric \(Q\) are permitted. Kernel upper semicontinuity then proves the assertion.

Take \(A_0=K[x_1,\ldots,x_k]/(x_1,\ldots,x_k)^2\); let its variables act by the \(X_i\), and use exactly the Frobenius envelope from the main theorem with \(A_0\oplus M\oplus A_0^\vee\). The algebra has length \(N\). Its tensor, using \(1,x_1,\ldots,x_k\) in the first factor and the full basis twice, has cactus rank \(N\) and cannot be certified above \(N\) by any linear flattening. The \(2(k+1)\) fixed extra dimensions can add only \(O_k(a)\) to the space of invariant symmetric forms. Conjugate and forget forms as in the main theorem; the normalized tuple dimension is therefore at least
\[
 d_M + \tfrac12N(N+1)-\tfrac12 a(a+1)-O_k(a)
 = (k/2+2)a^2-O_k(a).
\]
The dimension available to normalized tensors of border rank at most \(cN\) is at most \((2c-1)N^2+O_k(N)\). Taking \(c<(k+12)/16\) makes that strictly smaller for large \(a\). Equivalently a suitable \(O_k(1)\) additive loss suffices at the displayed leading coefficient. This proof uses dimension over the algebraic closure, not any approximate rank computation.
