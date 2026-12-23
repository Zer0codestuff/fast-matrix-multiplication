# A cut-feasible six-site tensor with a characteristic-dependent border restriction

Finite comparison of ordinary graph contractions by local linear maps. This is not a three-factor matrix multiplication rank or exponent bound.

Take the outerplane hexagon with chord \(03\), all source wires of width \(q\). The target consists of independent width-\(q\) wires \(a:13,\ b:24,\ c:35\).

* **Binary complete law:** all cuts pass. Over every field, unrestricted exact restriction is impossible; unrestricted geometric restriction is possible **if and only if the characteristic is two**. In the possible case a native polynomial chart works over every commutative characteristic-two ring. The tensor square meanwhile has a literal exact integral coordinate restriction.
* **Every prime width \(p\):** over every commutative characteristic-\(p\) ring a native integer-coefficient polynomial chart has leading order \(4(p-1)\) with exactly the requested leading tensor. No field enlargement is used. This upper digitizes to any \(q=p^k\) in order \(4k(p-1)\), or to \(p^k z^2\) by additionally using the exact squared routing. No general lower for odd prime width, or minimum nonzero order, is claimed.
* The four-site negative invariant also treats a shared ordinary chord of any width \(m\): unrestricted geometric impossibility in characteristics not dividing \(2m\), and unrestricted exact impossibility in every characteristic. The six-site statement is the case \(m=2\) on grouping; the positive construction genuinely factors over the original six sites, rather than appealing to that grouping.

## 1. Cuts, grouping, and the degree-\(2m\) pencil invariant

Give each desired wire the two paths
\[
 a:\ 123,\ 103,\qquad
 b:\ 234,\ 21054,\qquad
 c:\ 345,\ 305 .
\]
Each of the seven supply edges appears exactly twice. Giving each path half a unit proves every cut inequality. In the tensor square, each supply edge has two independent binary digit factors. Route the first and second copies of each target independently along its two paths, assigning each of the two uses of a supply edge to a different digit. This is a true integral exact comparison, not a rescaling of the original problem.

Group \(A=\{0,1,5\}, B=\{2\}, C=\{3\},D=\{4\}\). Summing inside each group is a polynomial reorganization of local charts. Hence any geometric restriction remains a geometric restriction after grouping, with unrestricted charts on the four super-sites. The source is now an ordinary square with adjacent widths \(2\) and a shared chord \(AC\) of width \(m=2\). The target has widths \(2m=4\) on \(AC\) and two on \(BD\). This is precisely a binary crossed square with one \(AC\) wire of width \(m\) tensored on both sides. No assumption on how the grouped maps use that wire is made.

For arbitrary \(m\ge1\), work over the algebraic closure. Contract the two opposite physical covectors \(x\) on \(B\) and \(y\) on \(D\) to produce a \(2m\)-square matrix \(M(x,y)\) between the grouped \(A,C\) modes. Each of the two native degree-two opposite sites is a \(2\times2\) matrix pencil. On a nonempty dense open set of charts, each pencil has an invertible slice and distinct generalized eigenvalues. By left/right gauges at its incident wires and an invertible physical change of basis, make each pencil \(\mathrm{diag}(x_0,x_1)\) and \(\mathrm{diag}(y_0,y_1)\), respectively. The two sets of bond gauges are disjoint. The expression is then
\[
 M(x,y)=\sum_{i,j=0}^1 x_i y_j K_{ij},
 \qquad \mathrm{rank}(K_{ij})\le m.
\]
Indeed each coefficient before restriction to \(A,C\) freezes both incident binary digits at each of those sites and leaves only the shared \(m\)-wire, of rank \(m\). Thus with \(f=\det M\), for each \(i=0,1\),
\[
 f(e_i,y)=c_i y_0^m y_1^m .
\]
In a term of any other \(y\)-degree, determinant multilinearity would assign more than \(m\) columns to one of \(K_{i0},K_{i1}\), which forces zero. This statement remains meaningful if \(c_i=0\).

Here is a closed form of the condition, avoiding the possible coincidence of limiting covectors. There exists a length-two subscheme \(Z\) of the physical \(x\)-line \(\mathbb P^1\) such that the \(y\)-coefficient sections of \(f\) span at most a one-dimensional space on \(Z\) in \(\mathcal O(2m)|_Z\). This is closed: all such \(Z\) are the zeros of a nonzero binary quadratic, parametrized by projective \(\mathbb P^2\). In degree \(2m\), the evaluation quotient is the two-dimensional quotient of the binary forms by the multiples of that quadratic. It is a rank-two vector bundle on \(\mathbb P^2\) since multiplication by each quadratic is injective on the degree-\((2m-2)\) forms, with constant rank. The coefficient-rank condition is closed by its two-minors, then projection out of projective \(\mathbb P^2\) is closed. It holds on the dense open source charts (take the two coordinate points after gauge) and therefore on the entire geometric comparison locus. This reasoning also applies in positive characteristic.

The target has \(M(x,y)=(x\cdot y) I_{2m}\) and \(f=(x\cdot y)^{2m}\). At two distinct points the evaluations are powers of distinct linear forms, hence independent. At a length-two scheme supported at one point, choose coordinates with \(x=(1,z)\), \(Z:z^2=0\); the evaluation and first-jet polynomials in \(y\) are \(y_0^{2m}\) and \(2m\, y_0^{2m-1}y_1\) in matching \(y\)-coordinates. These too are independent whenever \(2m\) is nonzero in the field. Thus no such \(Z\) exists. For \(m=2\) this covers every odd characteristic, including characteristic three where the determinant of the full coefficient matrix would not work. The argument does not give a negative in characteristic two; §3 gives the positive on the original six sites. The four-site characteristic-two upper alone also follows by tensoring the unchorded binary chart with its unchanged chord.

## 2. Unrestricted exact obstruction for every \(m\) and every field

In the same four-site comparison an exact restriction would yield
\[
 L(I_m\otimes B_x\otimes D_y)R=(x\cdot y)I_{2m}
\]
for fixed \(L:K^{4m}\to K^{2m}\) and \(R:K^{2m}\to K^{4m}\), and two native \(2\times2\) pencils \(B_x,D_y\). Transposes or permutations in this formula are absorbed into the wire bases. Extend to the algebraic closure. Every nonzero \(x\) and \(y\) has a nonzero pencil value by taking a partner with nonzero pairing. Each pencil has a singular projective direction because a binary homogeneous form of positive degree has a projective zero (including an identically zero determinant). A pair of singular directions must be orthogonal: the left side then has rank at most \(m\), whereas a nonzero scalar on the right would give \(2m\). Since both singular sets are nonempty, orthogonality makes each a unique line, \(x_0,y_0\). In particular both pencils have an invertible slice and a double determinant root at their singular line.

Choose \(x_1\) outside \(x_0\), \(y_1\) outside \(y_0\) with \(x_1\cdot y_1=0\), and scale to make the two cross pairings one. Absorb \(I_m\otimes B_{x_1}\otimes D_{y_1}\) into \(R\). Each normalized singular matrix is nonzero rank one and square-zero: its spectrum is zero because the determinant has only a double root at its own projective direction. Write \(X=I_m\otimes N_B\otimes I_2,\ Y=I_m\otimes I_2\otimes N_D\). Now
\[
 LR=LXYR=0,\qquad LXR=LYR=I_{2m}.
\]
It follows that \(U=\mathrm{im}\,R=\ker L\), and \(U\oplus XU=K^{4m}\): \(R\) injective, \(L\) surjective, and \(L|_{XU}\) an isomorphism all follow from \(LXR=I\). Use bases transported \(U\to XU\) by \(X\). Then \(X=\left[\begin{smallmatrix}0&0\\I&0\end{smallmatrix}\right]\). Commutation \(XY=YX\) and \(L(Y-X)R=0\) give \(Y=\left[\begin{smallmatrix}A&0\\I&A\end{smallmatrix}\right]\). But \(LXYR=0\) now implies \(A=0\). This would give \(Y=X\), impossible for the two nonzero rank-one nilpotents acting on different tensor factors. For example their kernels in the two binary factors are respectively \(\ker N_B\otimes K^2\) and \(K^2\otimes\ker N_D\), which are different. This contradiction includes characteristic two and arbitrary shared chord width.

## 3. Native polynomial chart on all six original sites, every prime width

Let the parameter be \(h\) and work on the coefficient ring \(\mathbb Z/p\mathbb Z\), so every formula is native to any commutative ring with \(p=0\). On the basis \(e_i=z^i\), \(0\le i<p\), of the truncated polynomial module, set \(N=d/dz\), \(M=z\cdot\). Thus \([N,M]=I\), including on \(z^{p-1}\) because \(p=0\), and \(M^p=0\). Let \(S e_i=h^{p-1-i}e_i\), \(D=S\otimes S\), and for each genuine chord label \(t\in\mathbb F_p\) put
\[
 P_t=\sum_{j=0}^{p-1}\frac{(t h^2 M)^j}{j!},\qquad
 H=h^{2(p-1)}D^{-1}=\mathrm{diag}_{(i,j)}(h^{i+j}).
\]
The only denominators \(j!\) have unit representatives modulo \(p\); the displayed matrices \(P_t,H\) are polynomial. The binomial identity below degree \(p\) gives \(P_t^{-1}=P_{-t}\).

Use the seven raw labels \(x,y,z,w,r,s,t\) in the order \(01,12,23,34,45,50,03\). These charts are specified at the six individual sites:
1. Site \(0\) is the scalar \(\mathbf 1_{x=s=t}\).
2. Site \(1\), physical \(a\), uses \((S P_x)_{a,y}\).
3. Site \(2\), physical \(b\), uses \((N^b)_{y,z}\).
4. Site \(3\), physical \((a',c')\), uses the coefficient of \((z,w),(a',c')\) in \(- (P_t^{-1}\otimes P_t^{-1})H\).
5. Site \(4\), physical \(d\), uses \((N^{p-1-d})_{r,w}\).
6. Site \(5\), physical \(c\), uses \((S P_s)_{c,r}\).

All charts are polynomials with integer coefficient representatives modulo \(p\). In the contraction the scalar site forces \(x=s=t\). Therefore the \((b,d)\) slice from tensor coordinates \((a,c)\) to \((a',c')\) is
\[
 -h^{2(p-1)}\sum_{t\in\mathbb F_p}
 \big(S P_t N P_t^{-1} S^{-1}\big)^b
 \otimes
 \big(S P_t N P_t^{-1} S^{-1}\big)^{p-1-d}.
\]
This equality can be derived in the Laurent polynomial ring and verified at positive grades, which also proves a polynomial identity by injectivity of adjoining \(h^{-1}\) even over a ring with zero divisors.

The commutator of \(N\) with the truncated exponential gives
\[
 P_t N P_t^{-1}=N - t h^2 I+\frac{(t h^2)^p}{(p-1)!}\,M^{p-1}.
\]
Indeed \([N,M^j]=jM^{j-1}\), and multiplying the resulting last correction \(M^{p-1}\) by \(P_t^{-1}\) leaves it unchanged. Conjugation by \(S\) sends \(N\) to \(hN\) and \(M\) to \(h^{-1}M\), so each evaluated factor is
\[
 hN-t h^2 I+\frac{t^p h^{p+1}}{(p-1)!}M^{p-1}.
\]
Expand distributively without assuming that \(N,M\) commute. A term with \(k\) truncation-correction factors, \(\ell\) scalar shifts, and \(n\) residual factors of \(N\) carries \(t\)-degree \(pk+\ell\). Summing over the \(p\) raw values \(t\) kills all terms except strictly positive multiples of \(p-1\); degree zero is killed too. For a surviving term \(k+\ell\) is a positive multiple of \(p-1\), as \(p\equiv1\bmod(p-1)\). After dividing the full contraction by \(h^{4(p-1)}\), its remaining parameter degree is
\[
 2(k+\ell-(p-1))+(p-1)k+n \ge 0.
\]
Equality forces exactly \(k=n=0,\ell=p-1\). This forces \(b+p-1-d=p-1\), or \(b=d\), and then chooses the scalar term in every factor uniquely. Its numerical coefficient is
\(-(-1)^{p-1}\sum_{t}t^{p-1}=1\) also at \(p=2\). Thus the leading coefficient is \(\mathbf 1_{b=d} I_{p^2}\), precisely the three prescribed independent wires. Larger alphabet upper statements are ordinary tensor products of charts, with no division by the characteristic and no field extension.

Literal replay loops over every separate six-site tuple in the binary and ternary cases, and checks all coefficient positions by the same individual-chart ledger with equality substitutions in primes 5 and 7. The two prime-two/three routes also check both enumerators agree on the nonzero-coefficient counts. The signed lower and exact squared routes are independent of this finite replay.

## 4. Prior work and replay

[Bernardi, De Lazzari and Gesmundo, Theorem 5.3](https://arxiv.org/abs/2101.03148) give an opposite-pencil obstruction for the unchorded binary square. The extra chord here changes the allowed endpoint maps. The proof uses rank-\(m\) coefficient blocks and a closed incidence condition on degree-two subschemes instead of the unchorded determinant test.

[Xu, *Beyond Cut Bounds for Tensor Conversion on Networks*, v2](https://certxiv.org/abs/certxiv:2612.00137v2) gives an optimized asymptotic separation on five sites. The six-site statement is instead about a single copy on an outerplanar graph; two copies suffice exactly. The [crossed ternary cactus cut law](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/d4d2d68e63a6ab364de7f61d678aa1b18b4b62b0/results/crossed-ternary-cactus-cut-law) treats a different topology and width family. Related routing work includes [Alemán Espinosa and Schlomberg](https://arxiv.org/abs/2606.04456) and [Caro, McHugh and Strelchuk](https://arxiv.org/abs/2609.04165).

Run `bash replay.sh` to check the file hashes and reproduce the exact coefficient ledger. The algebraic proofs, not these finite fixtures, establish the general statements.
