# A 5/2-coefficient lower bound on actual Segre cactus rank of matrix multiplication

Let \(N\ge2\) and \(1\le K\le 2N-1\). For ordinary multiplication of an \(N\times K\) matrix by a \(K\times N\) matrix, the actual Segre cactus rank over the algebraic closure of any field is at least
\[
 N^2+2N(K-1)-N\lfloor (K-1)/2\rfloor-((K-1)\bmod 2).
\]
The same lower bound holds for schemes defined over the native field. In particular for ordinary \(n\times n\) square multiplication the bound is
\[
 \operatorname{cr}(M_n)\ \ge\
 \begin{cases}
 (5n^2-3n)/2,& n\text{ odd},\\
 5n^2/2-n-1,& n\text{ even}.
 \end{cases}
\]
The first values at \(n=2,3,4,5,6,8\) are 7, 18, 35, 55, 83, 151. The statement is about a finite subscheme whose actual span contains the tensor. It is not a border-cactus-rank or geometric border-rank statement, an ordinary rank record, or an algorithm.

## 1. Two rank-one pivots in a commutative completion

Work over the algebraic closure; an impossibility there implies the same over the initial field. Write \(X:J\to I\), \(Y:L\to J\) with \(\dim I=\dim L=N,\ \dim J=K\). If a finite Segre scheme \(Z\) of length \(r\) spans the tensor, choose one chart coordinate per factor nonzero at every support point of \(Z\). Their sections trivialize the three relevant line bundles on \(Z\). Dividing by those sections gives linear coordinate-table maps \(\alpha(X),\beta(Y),\gamma(C)\) into the unital commutative algebra \(R=H^0(Z,\mathcal O_Z)\) of dimension \(r\). The span hypothesis says the tensor functional factors through their product tables: extend the induced linear functional on their image arbitrarily to \(\lambda:R\to\mathbb F\). Thus
\[
 \lambda(\alpha(X)\beta(Y)\gamma(C))=\operatorname{tr}(XYC).
\]
Nondegeneracy of the trace pairing defines a linear decoder \(\pi:R\to\operatorname{Hom}(L,I)\) by pairing against \(\gamma(C)\), with \(\pi(\alpha(X)\beta(Y))=XY\). Both encoders are injective by concision; \(\pi\) is surjective because products of matrix units span the output. Neither reducedness nor a Gorenstein condition on \(Z\) is required.

Choose rank-one physical pivots \(x=u v^\top,\ y=w z^\top\), with \(v^\top w\ne0\), such that \(\alpha(x),\beta(y)\) are units. At any support point each normalized coordinate table has at least one nonzero residue, so its residue functional on the corresponding physical matrix space is nonzero. Such a functional does not vanish identically on decomposable rank-one matrices. The finitely many nonvanishings, including \(v^\top w\ne0\), therefore hold simultaneously on a nonempty open of the irreducible affine space of four vectors. Unit status is equivalent to nonvanishing at every support. Divide \(\alpha,\beta\) by their respective units and replace the decoder by \(q\mapsto \pi_{\rm old}(\alpha_{\rm old}(x)\beta_{\rm old}(y)q)\). Then the decoder still gives \(XY\) and now \(\alpha(x)=\beta(y)=1\).

Each of
\[
 A_0=\{\alpha(X):Xw=0\},\qquad B_0=\{\beta(Y):v^\top Y=0\}
\]
has dimension \(N(K-1)\) and lies in \(\ker\pi\), since its decoded product with the opposite pivot is zero. Consequently their overlap \(S\) has dimension \(p\ge N^2+2N(K-1)-r\). Each \(s\in S\) has unique representations \(X_s,Y_s\): the first vanishes on \(w\), the second takes values in \(J'=\ker v^\top\). Since \(J=\mathbb Fw\oplus J'\), restrict \(X_s\) to \(J'\) and view \(Y_s\) as landing there. Both representations remain injective on \(S\). Commutativity of \(R\) forces
\[
 X_sY_t=\pi(st)=X_tY_s \qquad(s,t\in S).
\]
Here the products are ordinary ordered rectangular matrix products, not products with transposed or exchanged physical vertices.

## 2. Exact dimension of a paired symmetric-product space

Suppose \(S\) has injective maps \(s\mapsto X_s:M\to I\), \(s\mapsto Y_s:L\to M\), where \(\dim I=\dim L=N,\ 0\le m=\dim M\le2N-2\), and \(X_sY_t=X_tY_s\). Then
\[
 \max\dim S=N\lfloor m/2\rfloor+(m\bmod2).
\]
Let \(d=\max_{z\in L}\dim(Y_S z)\) and \(e=\max_{\xi\in I^*}\dim(\xi X_S)\). Evaluating \(Y\) on a basis of \(L\) gives \(p\le Nd\). For generic \(z\), put \(J_z=Y_S z\). If \(Y_s z=0\), symmetry says \(X_s\) kills \(J_z\); injectivity of \(X\) bounds the evaluation kernel by \(N(m-d)\). Hence
\[
 p\le\min(Nd,d+N(m-d)),\qquad
 p\le\min(Ne,e+N(m-e))
\tag{1}
\]
(the second follows by transposition and exchange). If \(m=2t\) the right sides are at most \(Nt\): for a rank at most \(t\) use the first term, and for a rank at least \(t+1\) the second is at most \(Nt-N+t+1\le Nt\). If \(m=2t+1\) and \(p>Nt\), (1) forces \(d=e=t+1\): at a rank at least \(t+2\) the second term is at most \(Nt-N+t+2\le Nt\).

For that remaining odd case, fix generic \(\xi,z\), put \(L_\xi=\xi X_S\subset M^*\), and let \(\mu\) be the rank of the ordinary pairing \(L_\xi\times J_z\). Because their dimensions sum to \(m+1\), \(\mu\ge1\). Symmetry shows that on the kernel of the \(Y_s z\) evaluation, the \(\xi X_s\) evaluation lands in \(L_\xi\cap J_z^\perp\), of dimension \(e-\mu\). The two evaluations together thus have rank at most \(d+e-\mu\).

We use the elementary rank-tangent fact: if \(P+tQ\) has rank at most \(\operatorname{rank}P\) for all scalars, then \(Q(\ker P)\subseteq\operatorname{im}P\). In bases making \(P\) a rank identity block, the linear coefficient in each adjacent enlarged minor is the corresponding complementary entry of \(Q\). This argument works in every characteristic. Apply it to the evaluation space \(s\mapsto\eta X_s\) as \(\eta\) varies. On the kernel of \(s\mapsto\xi X_s\) (of maximal rank \(e\)), every row \(\eta X_s\) belongs to \(L_\xi\). Therefore on the common evaluation kernel the row space of \(X_s\) lies in \(L_\xi\cap J_z^\perp\), and the image lies in \(\ker\xi\). This costs at most \((N-1)(e-\mu)\) dimensions, by injectivity. We obtain
\[
 p\le d+N(e-\mu).
\tag{2}
\]
If \(\mu\ge2\), this is at most \(Nt+t+1-N\le Nt\), contrary to \(p>Nt\). Consequently \(\mu=1\).

The scalar bilinear form \((s,t)\mapsto\xi X_sY_t z\) is symmetric of rank \(\mu\), since both evaluations onto \(L_\xi,J_z\) are surjective. It has rank at most one for all \(\xi,z\) by vanishing of minors on a dense open. A linear space of symmetric rank-at-most-one forms is at most a line: each nonzero form is a nonzero scalar times \(\ell\otimes\ell\); if two such rays differ their sum has rank two. This includes characteristic two. Fix one nonzero pair \((\xi_0,z_0)\). For \(\xi\) in the dense open where its \(z_0\) form is nonzero, this form and all \(z\) forms for that \(\xi\) lie on the same line as the original form. Membership in the fixed line is closed, so it holds for all pairs. Thus \(X_sY_t=\ell(s)\ell(t)B\) for some fixed matrix \(B\). For \(s\in\ker\ell\), \(X_s\) kills the span of all images of \(Y_t\), of dimension at least \(d=t+1\). Hence \(p-1\le N(m-d)=Nt\), as required.

Sharpness is over every native field. Split \(M=M_X\oplus M_Y\) into two \(t\)-dimensional spaces for even \(m=2t\). Parameterize freely \(X:M_X\to I\) and identify its coordinate vector by any linear isomorphism with \(Y:L\to M_Y\). The resulting products vanish. For odd \(m\) add one middle coordinate: on it put a scalar parameter times a fixed nonzero output vector in \(X\) and the same parameter times a fixed nonzero input covector in \(Y\). Its products are a fixed dyad times the symmetric product of the scalar parameters. Both encoders are injective.

Taking \(m=K-1\) in §1 and applying the lemma proves the lower bound. Sharpness of the lemma is not sharpness of the cactus lower bound.

## 3. Scope, comparison, and exact replay

Prior-art gate, 21 December 2026: searched arXiv, GitHub, and recent 2025–2026 primary preprints for actual Segre cactus bounds on ordinary square and thin matrix products, commutative multiplication completions, rank-one pivots, and symmetric paired matrix spaces. Relevant primary comparisons are [Jelisiejew–Landsberg–Pal §9](https://arxiv.org/abs/2205.05713) (finite-scheme table viewpoint and minimal cactus rank), [Bernardi–Jelisiejew–Reig Fité](https://arxiv.org/abs/2606.30600) (general symmetric Hankel and multiplication-tensor completions), [Buczyńska–Buczyński](https://arxiv.org/abs/2601.19558) (border cactus, not actual spans), [Doležálek–Michałek](https://arxiv.org/abs/2602.12762) (nonlinear criteria for secants, emphasizing the distinction from cactus), and [Lovitz, Theorem 1.2](https://arxiv.org/abs/2610.08504) (single complex linear-flattening ceiling \(2D-2+2/(D+1)\) in dimensions \(D,D,D\)). Here \(D=n^2\); the lower bound above is strictly beyond that single-map ceiling, not a claim against substitution plus other methods. [Bläser's ordinary-rank lower bound](https://dblp.org/rec/conf/focs/Blaser99) has the same leading coefficient but applies to rank, not to every finite scheme. Current ordinary square geometric border and exponent statements in the [November 2026 primary source](https://github.com/openai/math/tree/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026) are separate. These searches did not identify a matching numerical bound for actual ordinary matrix-multiplication cactus rank. No claim is made about sources not covered by the search.

The proof must not be applied to the closure of \(r\)-point spans: the two \(N(K-1)\)-dimensional kernels are exact identities of ordinary multiplication, and need not persist in a degenerating sequence of nearby tensors. No smoothability is asserted; the theorem is unconditional for actual finite schemes, including nonsmoothable ones.

Replay from the package root with `bash replay-all.sh`. The verifier checks sharp paired examples coefficient by coefficient over the integers, verifies finite dimension inequalities by integer enumeration and cross-checks parity formulas; the uniform theorem is proved above, not inferred from finite tests.
