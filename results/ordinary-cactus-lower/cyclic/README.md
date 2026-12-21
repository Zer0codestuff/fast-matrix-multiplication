# Three orthogonal banks give a 11/4-coefficient lower bound on actual cactus rank

For every field and every \(n\ge2\), the actual Segre cactus rank of ordinary square matrix multiplication is at least
\[
                  3n(n-1)-n-1-\lfloor n^2/4\rfloor .
\]
Equivalently the coefficient of \(n^2\) in this lower bound is \(11/4\). The bound combines with the stronger small-size and thin-rectangle bounds in the independent companion [paired review](../paired/README.md), in particular \(7,18,35,55,83\) at sizes \(2,\ldots,6\). At size 152 the new lower bound is 62,927. Neither is a geometric border-rank statement. The lower bound applies to any finite scheme containing the tensor in its genuine span, not just to local charts, smoothable or reduced schemes, or the seven-color construction.

## 1. Pairwise orthogonality and the one-sided banks

The finite-scheme table normalization in §1 of the paired review writes the trace tensor as
\[
 \operatorname{tr}(XYZ)=\lambda(\alpha(X)\beta(Y)\gamma(Z))
\]
in a commutative unital Artinian algebra \(R\) of dimension at most the scheme length. Mod out by the kernel of the form \(\langle a,b\rangle=\lambda(ab)\). It is an ideal, the functional descends, and all tensor coefficients are unchanged. The quotient pairing is nondegenerate and the three encoders are still injective by concision. From now on use that quotient algebra. For every support component of the quotient, the residue restriction on each encoder is a nonzero linear functional: one from the original chosen chart coordinate is identically 1 there.

Use physical vertex spaces \(I,J,K\), with \(X:J\to I,\ Y:K\to J,\ Z:I\to K\), of dimensions \(a,b,c\). At each vertex choose a nonzero vector and a covector which does not kill that vector. This gives a fixed physical line and a complementary hyperplane, the kernel of the covector. For each leg take the associated rank-one pivot \(X_*,Y_*,Z_*\), carrying the fixed line at the source to the fixed line at the target and killing the source hyperplane. Choose them with \(\alpha(X_*),\beta(Y_*),\gamma(Z_*)\) all units: each nonzero residue functional is nonzero somewhere on rank-one matrices, and all three unit conditions and the three vertex nonzero pairings form a finite intersection of nonempty opens in the irreducible space of the six vectors and covectors, over the algebraic closure. Divide the three encoders by their respective pivot units and multiply the element in the coefficient functional by the product of those units. This keeps the coefficient formula valid and the resulting pairing nondegenerate. The three normalized pivots now encode as \(1\).

Let \(A',B',C'\subset R\) be the encoded subspaces of matrices whose **image** lies in the hyperplane at their target vertex. Do not impose any condition on their source vectors. Their respective dimensions are \((a-1)b,(b-1)c,(c-1)a\). They are pairwise orthogonal: for \(X\) in the first bank,
\(\langle\alpha(X),\beta(Y)\rangle=\operatorname{tr}(XYZ_*)=0\)
since \(Z_*X=0\). Likewise \(X_*Y=0\) for the second bank, and \(Y_*Z=0\) for the third, giving the other two orthogonalities by cyclicity. These equalities are native in every characteristic.

For three pairwise orthogonal subspaces of dimensions \(d_1,d_2,d_3\) in a nondegenerate symmetric space of dimension \(r\), with triple common dimension \(g\), one always has
\[
                         r\ge d_1+d_2+d_3-g.
\tag{1}
\]
Indeed split each form into its radical of dimension \(q_i\) and any nondegenerate complement. The three complements are mutually orthogonal, so their sum is nondegenerate of dimension \(\sum(d_i-q_i)\). In its orthogonal complement the three radicals span a totally isotropic space \(W\). Nondegeneracy bounds the dimension of that complement below by \(2\dim W\). The common intersection of the three original banks equals the common intersection of their radicals, since anything in all three is orthogonal to each of them. The codimension inequality in \(W\) gives \(g\ge \sum q_i-2\dim W\), proving (1). This argument does not invoke a diagonalization or divide by 2.

## 2. Cyclic overlap controls the lost dimensions

On \(S=A'\cap B'\cap C'\), let \(X_s,Y_s,Z_s\) denote each element's three uniquely decoded matrix representations. Each representation is injective. Commutativity gives all three identities
\[
 X_sY_t=X_tY_s,\qquad Y_sZ_t=Y_tZ_s,\qquad Z_sX_t=Z_tX_s .
\]
For instance test \(st=ts\) against the arbitrary whole third bank and use the nondegenerate physical trace pairing. The three spaces have full source domains \(J,K,I\), even though their images lie in the chosen hyperplanes.

Choose vectors \(v_J,v_K,v_I\) producing maximum evaluation ranks \(d_X,d_Y,d_Z\) for \(X,Y,Z\), respectively. Write \(U_X=\{X_s v_J:s\in S\}\subset I\), and similarly \(U_Y\subset J,U_Z\subset K\). On the kernel of both first evaluations \(s\mapsto(X_s v_J,Y_s v_K)\), symmetry makes \(X_s\) kill \(U_Y\): \(X_sY_t v_K=X_tY_s v_K=0\). Moreover the image of \(X_s\) lies in \(U_X\). This is the rank-tangent argument on the linear space of maps \(S\to I,\ s\mapsto X_s v\) with \(v\in J\): for any \(v\), enlarging a maximal-rank minor of evaluation at \(v_J+\tau v\) shows its linear coefficient vanishes, so evaluation at \(v\) sends the old kernel into the old image. This uses only the linear term, also in positive characteristic.

The combined kernel has codimension at most \(d_X+d_Y\), and its \(X\)-map injects into \(\operatorname{Hom}(J/U_Y,U_X)\). Thus, rotating all three inequalities,
\[
  g\le d_X+d_Y+d_X(b-d_Y)
     = b+1+(d_X-1)(b+1-d_Y),
\]
and the other two have middle dimensions \(c,a\). If \(g=0\) there is nothing to bound; otherwise all eval ranks are positive. In square size \(n\), if \(g>n+1\) multiply the three shifted inequalities:
\[
 (g-n-1)^3
 \le\prod_{d\in(d_X,d_Y,d_Z)}(d-1)(n+1-d)
 \le\lfloor n^2/4\rfloor^3 .
\]
If \(g\le n+1\) the same final bound \(g\le n+1+\lfloor n^2/4\rfloor\) holds directly. Substitute in (1).

More generally, put \(B=\max(a,b,c)+1\), and let \(U\) be the largest integer \(u\ge B\) with
\[
 (u-a-1)(u-b-1)(u-c-1)
 \le \lfloor a^2/4\rfloor\lfloor b^2/4\rfloor\lfloor c^2/4\rfloor .
\]
The product is monotone for \(u\ge B\), and the same cyclic multiplication proves \(g\le U\), also if \(g\le B\). Therefore the rectangular lower bound is \(ab+bc+ca-(a+b+c)-U\). Use whichever of this, the ordinary flattening bound, and applicable paired bounds is stronger. The leading square coefficient is not claimed sharp. In fact cyclic matrix spaces alone can have common dimension \(\lfloor n/2\rfloor^2\): use at each vertex two disjoint halves of size \(\lfloor n/2\rfloor\), and encode the same arbitrary square parameter matrix as a map from the second half to the first; then every consecutive matrix product is zero. This only shows sharpness of the leading coefficient in the cyclic overlap lemma, not realization of the whole finite scheme.

## 3. Prior-art comparison and scope

The December 2026 arXiv/GitHub primary-source sweep in the [paired review](../paired/README.md#3-scope-comparison-and-exact-replay) was repeated for orthogonal-bank Frobenius and cyclic paired subspaces. The nearest completion framework found was [Bernardi–Jelisiejew–Reig Fité](https://arxiv.org/abs/2606.30600), not a numerical bound for ordinary matrix multiplication. [Buczyńska–Buczyński](https://arxiv.org/abs/2601.19558) separate border cactus decompositions from actual schemes. This exceeds the [Lovitz single linear-flattening ceiling](https://arxiv.org/abs/2610.08504) in equal complex tensor-leg dimension whenever the new large-size bound is the stronger one. The separate recent [nonlinear flattening](https://arxiv.org/abs/2602.12762) and [ordinary square exponent](https://github.com/openai/math/tree/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026) papers concern secant or asymptotic invariants and are not contradicted. No matching actual-cactus quantitative result was found in the searched works, and no priority beyond those works is asserted.

Replay from the package root with `bash replay-all.sh`. Finite checks test the integer orbit-dimension bound and the explicit cyclic overlap examples; the proof above is uniform. The posted bound is on actual finite scheme length only. Neither continuity of the exact orthogonality identities away from ordinary matrix multiplication nor closedness of the actual cactus locus is asserted.
