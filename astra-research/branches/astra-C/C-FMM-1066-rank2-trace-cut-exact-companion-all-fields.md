# C1066. Exact rank of the rank-two paired-cut width-two companion: 5 except over F₂

Let \(S\) be the \(4\times3\times3\) tensor that multiplies a short arbitrary \(2\times2\) matrix X by a trace-zero \(2\times2\) variable Y and keeps \(XY\) modulo the scalar matrices. This is the canonical local width-two companion for one B and one C cut whose physical overlap has rank two (C1062). Then
\[
 R_K(S)=
  \begin{cases}
  6,&K=\mathbf F_2,\\
  5,&\text{every other field},
  \end{cases}
 \qquad
 \underline R_{\overline K}(S)=5\quad\text{in all characteristics}.
\]
This is a small **cut** tensor, not ordinary rank of unmasked matrix multiplication. No claim is made from this alone to improve full width8 or to rule out \(\underline R=23\) for the larger rank-two-overlap cut tensor \(M_6+S\).

The projected Koszul matrix of C1062 has size9 and determinant \((r-pq)(1+r)\) in its affine patch, so generic rank9 over every algebraic closure, each simple tensor contributing rank≤2. Thus geometric border and ordinary rank both at least 5. Conversely ordinary rank at most 6 from the usual Strassen7 tape: the first gate, trace X times trace Y in the standard formula, vanishes identically; restricting output never increases rank. This construction is valid in characteristic two as well.

## 1. The reusable affine-coset criterion

Regard S as the four-dimensional span of its \(3\times3\) short slices. Five rank-one matrices \(R_0,\dots,R_4\) lying in one common affine coset modulo S, whose four differences from \(R_0\) span S, give a five-term algorithm by linear decoding. Conversely, if S has no rank-one matrix and a five-term algorithm exists, its five dyads must span dimension 5: if their span were 4 it would equal S, impossible. Each dyad projects nontrivially to the same one-dimensional quotient of that span modulo S. Thus after scaling they are five distinct points in one nonzero affine coset modulo S. For the F₂ lower only this converse is used, and the explicit zero-fiber test below verifies its hypothesis.

## 2. Characteristic different from two: five dyads over the original field

Write \(X=aI+X_0\). In the trace-zero model, output modulo I of \(X_0Y\) is \([X_0,Y]/2\), by the traceless \(2\times2\) anticommutator identity; identify output modulo I with trace-zero using invertibility of 2. The trace form on \(\mathfrak{sl}_2\) is nondegenerate isotropic, and the adjoint actions span all three skew-adjoint endomorphisms (trace invariance, dimension 3, and zero center). Hence the slice span is \(KI+\mathfrak{so}(G)\) for any similar form G, after simultaneous basis change in the two 3-dimensional long spaces.

Choose any three distinct \(d_1,d_2,d_3\) in the field and put \(f(X)=\prod_i(X-d_i)\), \(G=\operatorname{diag}(1/f'(d_i))\), \(D=\operatorname{diag}(d_i)\). This G is nondegenerate and isotropic, since \(\sum_i 1/f'(d_i)=0\) by Lagrange interpolation of the constant polynomial (coefficient of \(X^2\)). Any two isotropic nondegenerate ternary symmetric forms over a field of characteristic different from two are similar: split a hyperbolic plane from an isotropic vector and a chosen partner, and rescale to match the remaining line, rescaling the hyperbolic coordinates as needed. Thus this G is allowed even over fields with arbitrary square classes.

For each choice i and the other two indices \(j,k\), the diagonal symmetric form \(G(D-d_i I)\) is
\((Y_j^2-Y_k^2)/(d_j-d_k)\) on that coordinate pair. Taking the two possible orders of its split factors as \(G u, v\) gives two rank-one operators \(R_{i,+},R_{i,-}=u v^T\) having G-symmetric part \(D-d_i I\). All six operators are in the same affine coset modulo \(KI+\mathfrak{so}(G)\). Their pair difference in each i-direction is nonzero and spans the corresponding skew coordinate axis. Take both dyads for i=1 and 2, and one for i=3. The pair differences yield two independent skew axes; a difference between the first two pairs has nonzero scalar part (distinct d_i); the last dyad difference has nonzero component on the third skew axis (its two symmetric factors are distinct, characteristic different from two). Thus the five give an independent affine 4-span, proving ordinary rank 5 in characteristic different from two.

## 3. Characteristic two, fields with at least eight elements (no perfection hypothesis)

The three-by-three companion slices are literally
\[
  \begin{pmatrix}a+d&c&b\\b&d&0\\c&0&a\end{pmatrix}.
\]
A quotient map on matrices \(R\) modulo this space is the 5-tuple
\[
 (R_{11}+R_{22}+R_{33},\ R_{13}+R_{21},\
      R_{12}+R_{31},\ R_{23},\ R_{32}).
\]
Choose \(\zeta\ne0,1\) in the image of the Artin–Schreier map \(x\mapsto x^2+x\). Such exists as soon as the field has at least 8 elements (each fiber of this additive map has exactly two elements). Put \(s_1=\zeta^{-2}\), \(s_2=\zeta^{-4}\), \(g=\zeta^{-3}\), \(k=s_1+s_2\ne0\); thus \(g^2=s_1s_2\). The inverses of \(s_1,s_2\) are distinct nonzero Artin–Schreier values, even over an imperfect field, since squares of such values stay in the image.

Consider the rank-one matrices
\[
 R=(u,1,\rho)^T(x,\rho^{-1},1).
\]
For \(\rho=1\), let \(x=g+u\) and choose either solution of \(u^2+gu=k\): solutions exist since \(k/g^2=s_1^{-1}+s_2^{-1}\) is Artin–Schreier. For each of \(s=s_1,s_2\), let \(\rho\) be either of its two nonzero reciprocal roots of \(\rho+\rho^{-1}=s\); they exist since \(1/s^2\) is Artin–Schreier. Then put \(u=g\rho/(1+\rho), x=g/(1+\rho)\). All six matrices have the same quotient label \((k,g,g,1,1)\): for \(\rho\ne1\) the trace label is \(g^2/s+s=k\), and the two linear mixed labels both equal g.

Use the coordinates \((a,b,c,d)=(R_{33},R_{13},R_{12},R_{22})\) when taking differences in S. The \(\rho=1\) pair difference is \((0,g,g,0)\), and a reciprocal pair difference is \((s,g,g,s)\). They provide two independent directions in the kernel of projection \((a,b,c,d)\mapsto(a+d,b+c)\). Representatives of the groups \(\rho=1,s_1,s_2\) project to \((0,0),(s_1,g),(s_2,g)\), so two independent quotient directions. Keeping the full \(\rho=1\) pair, the full \(s_1\) pair and one \(s_2\) member therefore gives the required five rank-one coset points.

## 4. F₄ and F₂, tiny exact controls

In F₄ take \(\omega^2+\omega+1=0\). The rank-one matrices in the coset label \((1,1,1,0,0)\) used for a five-set are:
\[
 e_1(1,1,1),\quad (1,1,1)^T e_1^T,\quad
 (u,0,1)^T(1,0,1/u)\ (u=\omega,\omega^2),\quad
 (u,1,0)^T(1,1/u,0)\ (u=\omega).
\]
Their four differences span the companion (exact replay C1065; the same coset in fact has six points). Over F₂ the 7 nonzero column vectors times the 7 nonzero row vectors give all 49 distinct rank-one matrices. Partitioning them by the displayed five-component label gives zero members at label zero, and histogram \(4,12,3,3\) nonempty fibers of sizes \(1,2,3,4\) respectively, none larger. The affine criterion excludes ordinary rank5 and Strassen-after-cut gives exact rank6. The fixed finite replay fmm_C1065_rank2_cut_companion_exact_field_checks.py reproduces the F2/F4 enumeration and verifies all 36 coefficients of a second independent F8 five-term witness from C1064.

For geometric border rank, algebraic closure therefore gives exact rank5 and the wedge lower stays 5. Separately C1063 contains a det-one tangent Jacobian witness that every \(4\times3\times3\) tensor has geometric border ≤5, independently of this companion's explicit decomposition. Generic nondefectivity is literature territory (e.g. [Abo–Ottaviani–Peterson](https://flore.unifi.it/handle/2158/256968)); the companion's explicit coset and field distinction are the concrete content here.
