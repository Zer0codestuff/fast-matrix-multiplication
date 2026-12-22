# C1026. A product rectangle of short slices requires \(4t\) hidden dimensions

Private architecture lower, all characteristics. Let \(B,C\) be common long-leg input/output maps through a hidden space of dimension r, and J,K two **commuting** operators on that space. If the four slices
\[
  C B,\quad C K B,\quad C J B,\quad C J K B
\]
form \(A_{00}\otimes I_t,A_{01}\otimes I_t,A_{10}\otimes I_t,A_{11}\otimes I_t\), with the A's an arbitrary basis of Mat₂, then \(r\ge4t\). This is an obstruction for compiler architectures whose short slice envelope is the product of two two-dimensional commuting spaces; it is not an unrestricted matrix multiplication rank lower.

The two physical block flattenings
\[
 \begin{pmatrix} C B&C K B\\ C J B&C J K B\end{pmatrix}
  =\binom{C}{CJ}\begin{pmatrix}B&KB\end{pmatrix},\qquad
 \begin{pmatrix}C B&C J B\\ C K B&C J K B\end{pmatrix}
  =\binom{C}{CK}\begin{pmatrix}B&JB\end{pmatrix}
\]
both factor through the state (the second uses commutativity). On grouping entries of the scalar \(A_{ij}\) as a tensor with four binary axes \(i,j,p,q\), these ranks are t times those of flattenings \((i,p)|(j,q)\) and \((j,p)|(i,q)\). Their determinants differ at most by transpose conventions from \(M=\det((i,p)|(j,q))\) and \(N=\det((i,q)|(j,p))\). The third determinant \(L=\det((i,j)|(p,q))\) is nonzero by the independence of the four scalar A's. In the lexicographic conventions of the replay,
\[
                         L-M+N=0 .
\]
This is the classical four-binary-axis determinant identity of [Luque and Thibon](https://arxiv.org/abs/quant-ph/0212069) with an orientation sign change. The replay verifies it over \(\mathbb Z\) directly by all determinant terms and all 36 distinct coefficient monomials; it therefore holds in every characteristic, without representation-theoretic semisimplicity. At least one of M,N is nonzero, proving the bound.

More generally if four commuting input maps are the products \(U_i V_j\), \(i,j=0,1\), no invertibility of any of them is needed: the two factorizations use \(CU_i,V_jB\) or \(CV_j,U_iB\) respectively. The same lower holds along approximate realizations if the four product-combination directions approach a basis on the short leg; otherwise allowed degenerating changes of product frame are not covered.

## Consequences for one-operator search

* A four-element monomial envelope whose exponents form an additive rectangle \(a,a+b,a+c,a+b+c\) is excluded below \(4t\). Use powers of the same operator as the commuting factors and absorb the common power into an endpoint. This independently covers cubic consecutive powers (C1022) and the missing-degree-two quartic shape \(0,1,3,4\), now over all fields.
* Over characteristic different from two, missing-degree-one space \(\operatorname{span}(1,z^2,z^3,z^4)\) is a product of the pencils \(\langle z^2,1+z\rangle\) and \(\langle z^2,1-z\rangle\). Products are \(z^4,z^2-z^3,z^2+z^3,1-z^2\), independent precisely when two is invertible. Reversing the polynomials gives the analogous product pencils for the missing-degree-three space (no inverse of the operator is needed: reverse the two quadratic factor pencils). Thus those two quartic monomial charts also require \(4t\) in odd characteristic. In characteristic two C1024 independently proves \(3t+\lceil t/6\rceil\), which is already 26 at t=8. Taken together, every monomial four-of-five envelope is excluded at width eight and r=25 in every characteristic, still assuming a limiting short basis.
* In the space of general quartic hyperplanes \(W=\ker\lambda\) an immediate sufficiency test for the product obstruction is \(\operatorname{rank} H_\lambda=2\) and nonalternating, where \(H_\lambda=(\lambda(z^{i+j}))_{0\le i,j\le2}\). Over the algebraic closure, take both quadratic pencils through the radical line f and choose distinct orthogonal lines u,v in the nondegenerate two-dimensional quotient. They can be chosen so neither u nor v shares any factor with f, since each root condition is one proper linear condition on a pencil parameter. Then the products span \(f\langle f,u,v\rangle\) plus the outside direction uv, i.e. all four of W. This does not claim that a general rank-three Hankel form has such a product envelope. The characteristic-two missing-degree-one form is alternating rank two, exactly where the elementary product-pair mechanism fails.

Matched scope: local symmetrized matrix dimensions, global geometric border-rank 24–26 for width eight, and unrestricted algorithms are distinct. The new use of the classical determinant identity is to kill the product-envelope approach even if the remaining operators and input/output maps are arbitrary.

## Full quartic envelopes, not merely monomial ones

Let \(W=\ker\lambda\) be any four-dimensional hyperplane of \(k[z]_{\le4}\), acting on the common state via evaluation at one operator J. One can extend the field geometrically for these dimension lower bounds. Put \(H_\lambda=(\lambda(z^{i+j}))_{0\le i,j\le2}\).

* If \(\operatorname{rank}H_\lambda=3\), take \(U=\langle1,z\rangle\) and \(V=\{a\in k[z]_{\le3}:\lambda(a)=\lambda(za)=0\}\). The two constraints are independent, since their restrictions to \(k[z]_{\le2}\) are two independent rows of \(H_\lambda\), so \(\dim V=2\). Moreover \(V\cap zV=0\): if \(za\in V\) with \(a\in V\) then \(\deg a\le2\) and the missing three moment values force \(H_\lambda a=0\). Thus \(UV=V+zV=W\).
* Rank two and nonalternating is the two-quadratic-pencils argument above. Rank one is evaluation at a point of the projective rational normal curve: the rank-one Hankel writes \((u_i u_j)\) up to scalar, with \(u_0u_2=u_1^2\); the \(\lambda(z^i)\) are proportional to \((1,b,b^2,b^3,b^4)\) or only the top-degree coefficient is nonzero (evaluation at infinity in homogeneous language). Thus W is a common linear factor times a cubic envelope, or the usual cubic at infinity. Rank zero would make \(\lambda=0\), excluded.
* The only uncovered type for the product bound is characteristic two, alternating rank two. Then on homogeneous quartics \(x^iy^{4-i}\), the functional is zero on all three even i and nonzero on at least one of the two odd ones: write \(a=\lambda(xy^3)\), \(b=\lambda(x^3y)\). Under substitution \(x\mapsto\alpha x+\beta y,\ y\mapsto\gamma x+\delta y\), the transformed odd values are
\[
  \det(g)(\delta^2 a+\gamma^2 b),\qquad
  \det(g)(\beta^2 a+\alpha^2 b)
\]
by binomial expansion in characteristic two. Over an infinite perfect extension choose the **numerator** row \((\alpha,\beta)\) to kill the second value, and choose the denominator row \((\gamma,\delta)\) nonparallel so that \(\gamma J+\delta I\) is invertible (only finitely many projective rows excluded by the spectrum of J). Set \(J'=(\alpha J+\beta I)(\gamma J+\delta I)^{-1}\) and absorb \((\gamma J+\delta I)^4\) into the common input map. The transformed polynomial envelope is now exactly missing degree one, so C1024 applies at the same state dimension.

Consequently any four-dimensional quartic polynomial envelope with regular short frame has hidden dimension \(r\ge4t\) except possibly characteristic-two alternating rank two, where \(r\ge3t+\lceil t/6\rceil\). At width eight **all** degree-at-most-four single-operator envelopes in every characteristic require at least 26 states. This remains an architectural obstruction; it does not lower-bound width-eight border rank beyond 24 outside the envelope model. Higher-degree or singular-frame routes are not ruled out.
