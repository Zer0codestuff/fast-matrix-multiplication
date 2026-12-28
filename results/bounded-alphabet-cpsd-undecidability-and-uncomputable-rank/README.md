# A fixed finite alphabet of doubly nonnegative matrices with undecidable completely positive semidefinite membership and explicit doubly exponential rank

**Theorem.** There is an effective, linear-size presentation-to-matrix compiler taking a finitely presented group and a distinguished word \(w\) to a real symmetric positive semidefinite matrix \(M\) with entries in \(\{0,1,\ldots,400\}\). It has a finite completely positive semidefinite (CPSD) factorization over real symmetric matrices, equivalently over complex Hermitian matrices, if and only if \(w\) survives in a finite quotient of the group. In the affirmative case it has rational real symmetric factors.

Consequently, exact CPSD membership is undecidable even on doubly nonnegative matrices with this fixed finite integer alphabet. There is no computable upper bound, as a function of matrix order alone, for either real or complex CPSD rank on this alphabet. This remains true for the rationally factorizable affirmative instances of the compiler. This conclusion is different from unbounded rank over a continuum at fixed order: at every fixed order the alphabet is finite, so a finite maximum exists, but these finite maxima admit no uniform computable majorant.

In addition, independently of undecidability, we give an explicit polynomial-time constructible family of such affirmative matrices, of order \(N_m=1792+675m\), with complex and real CPSD rank at least \(2^{2^m+1}\) for every integer \(m\geq0\). The construction uses only bounded-length group relators, an elementary matrix presentation of a finite group, and a determinant obstruction in a single nonzero invariant subspace of *every* possible factorization. It does not merely give large factors in one selected representation.

CPSD rank is the minimum common order \(d\) of positive semidefinite factors \(A_i\) satisfying \(M_{ij}=\operatorname{Tr}(A_i A_j)\) with ordinary unnormalized trace. In this manuscript the problem is exclusively exact finite-dimensional symmetric Gram factorization.

## 1. Primary prior art and precise scope

* [Prakash, Sikora, Varvitsiotis and Wei, Completely positive semidefinite rank, arXiv:1604.07199](https://arxiv.org/abs/1604.07199), and [Gribling, de Laat and Laurent, Matrices with high completely positive semidefinite rank, LAA 2017](https://doi.org/10.1016/j.laa.2016.10.015), provide explicit rank lower bounds exponential in the square root of matrix order; the latter construct matrices of order \(4k^2+2k+2\) of complex rank \(2^k\). The doubly exponential family below concerns a fixed integer alphabet.
* [Abbasi, Klingler and Netzer, Approximate completely positive semidefinite factorizations and their ranks](https://doi.org/10.1016/j.laa.2023.08.005) discuss the known nonclosure/unboundedness phenomenon and approximation ranks. Neither nonclosure nor a continuum of entries with arbitrary precision gives an effective-order lower bound on a finite alphabet. Our result is about exact factors, not approximate rank.
* [Duman, Exact complexity of quantum correlation membership on one rational quadratic curve, 2612.04833v1, December 20, 2026](https://hexagonmath.org/pdf/2612.04833v1), Corollary 18 (PDF p.28), states that exact CPSD membership for rational matrices, even at sufficiently large fixed order, is recursively enumerable complete and that factor size has no computable upper bound in input bit length. Its Corollary 7 (PDF p.15) already gives the stronger variable-order conclusion that no computable function of the number of questions bounds the required matrix dimension on its rational affirmative instances; Corollary 18 translates the membership hardness to the CPSD setting. This recent preprint is not independently human-reviewed. Its variable-order construction in Theorem 3 uses a denominator depending polynomially on input size, while its fixed-order construction uses a varying rational parameter. These statements do not give undecidability on a fixed *finite* set of matrix entries or an explicit doubly exponential bounded-entry rank family. The novelty of our undecidability and noncomputable rank conclusions is the fixed finite integer alphabet, not general rational-input undecidability or general noncomputability of factor size. Here we give a different, direct finite-presentation Gram compiler, not a derivation from that preprint.
* The graph-projection encoding of finitely presented unitary algebras in [Chen and Zhao, arXiv:2609.25117v2, Theorem 4.2 and Section 4](https://arxiv.org/abs/2609.25117v2), and the graph/triangle multiplication identities in [Douglas and Mghirbi, arXiv:2611.10481v1, Section 4.2.1](https://arxiv.org/abs/2611.10481v1), are closely related algebraic techniques. The former uses a global normalized relation bank and the latter projection-equation constraints; our local, bounded-support Gram bank avoids size-dependent entry denominators and enforces a finite-quotient detecting word by one parallel pair.
* The exact algebraic source of undecidability is [Bridson and Wilton, The triviality problem for profinite completions, Invent. Math. 202 (2015), 839–874, arXiv:1401.2273](https://arxiv.org/abs/1401.2273), Theorem A and its introductory linear-representation reformulation. We use only their undecidability of existence of a nontrivial finite quotient, and elementary residual finiteness of finitely generated linear groups. We do not claim a new group-theoretic undecidability theorem.
* We credit the concurrently developed [exact field obstruction for CPSD factorization](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/a9de1c63a74bb08ff609ee73fab46bb006f9e044/results/exact-field-obstruction-completely-positive-semidefinite-gram-factorization) for the overlapping PSD edge-normalization mechanism. Its specialized field obstruction is a different result. Below all normalization, flat-face extraction and arbitrary presentation/test assembly are proved explicitly, and the rank obstruction is new rather than a field-of-definition obstruction.

The restrictions to real symmetric and complex Hermitian factors yield the same membership test here; the bounds hold separately for both ranks. We do not claim the same rank for both fields. The undecidability conclusion is a variable-order Turing-model statement, not a claim about a fixed order with finitely many possible inputs. We require no results about approximations or closure.

## 2. A finite simplicial transport template, with one parallel edge

Use the following convention. For an oriented edge from vertex \(u\) to vertex \(v\), a transport \(U_{v\leftarrow u}:V_u\to V_v\) is unitary (orthogonal over the reals). The reverse transport is its inverse. Composition along a path is ordinary composition: the last edge multiplies on the left. A triangular face is flat if the direct transport on any side equals composition along the other two sides. Edges are indexed objects, so the one parallel pair below is not identified.

Given \(G=\langle g_1,\ldots,g_s\mid w_1,\ldots,w_t\rangle\) and a word \(w\), adjoin a fresh generator \(h\) and the additional relator \(h^{-1}w\). Use a vertex \(o\) and for each generator \(g\) two distinct new vertices \(a_g,b_g\), with edges of the oriented triangle path
\[
o\longrightarrow a_g\longrightarrow b_g\longrightarrow o .
\]
These triangles are initially NOT faces. A signed generator is represented by traveling this cycle or its reverse. For each nonempty relator \(g_{i_1}^{\epsilon_1}\cdots g_{i_\ell}^{\epsilon_\ell}\), travel these generator cycles in reverse sequence of the letters (each cycle still in its proper sign orientation). Write the resulting target path \(v_0,\ldots,v_L=v_0=o\), \(L=3\ell\). By the composition convention its final travel transport is the product of generator holonomies in the original word order.

Create a distinct domain cycle \(u_0,\ldots,u_{L-1}\), with indices modulo \(L\), and a distinct apex \(f\). Add the following four edge banks and three triangular face banks, one of each type per \(j=0,\ldots,L-1\):
\[
\begin{array}{ll}
\text{edges}:& (u_j,u_{j+1}),\ (u_j,v_j),\ (u_j,v_{j+1}),\ (f,u_j),\\
\text{faces}:& (u_j,u_{j+1},v_{j+1}),\ (u_j,v_j,v_{j+1}),\
(f,u_j,u_{j+1}).
\end{array}
\]
The shared target edge is the appropriate existing generator edge. Consecutive target vertices are distinct, and \(L\geq3\). All newly created edges have distinct unordered endpoints; within a given relator the domain vertex label distinguishes the vertical and diagonal edges from other positions. All relators have disjoint new domain and apex vertices. Empty words are omitted. The resulting graph is connected.

Finally add an edge \(e'\) parallel to the first base edge \(e=(o,a_h)\) of the fresh generator. Add the single face with vertices \((o,a_h,b_h)\), using \(e'\), not \(e\), and the other two base edges of \(h\). This is the only pair of distinct edges with the same endpoints.

The exact consequences of flatness are worth spelling out. Let \(D_j\) be travel from \(u_j\) to \(u_{j+1}\), \(V_j\) travel from \(u_j\) to \(v_j\), and \(T_j\) travel from \(v_j\) to \(v_{j+1}\). The two strip faces impose \(V_{j+1}D_j=T_jV_j\). Hence the target cycle transport is conjugate by \(V_0\) to the domain cycle transport; the apex faces force the latter to be identity by telescoping the radial transports. The test face makes travel on \(e'\) equal to the inverse of travel along the other two sides of the base generator cycle. Thus \(h\)'s holonomy is identity exactly when transports on \(e,e'\) agree.

Conversely, given a representation of \(G\) (and \(h=w\)) by unitary matrices on a common space, use its generator matrix on the first base edge and identity on the other two. Assign identity to all strip vertical edges, use \(T_j\) on domain edge \(D_j\) and diagonal edge \((u_j,v_{j+1})\), and choose radial travel from \(f\) to \(u_j\) to be the prefix product of domain travel, starting at identity. The relation ensures the final prefix closes. All faces are flat. Use identity for \(e'\). This constructs flat transports for any such representation.

If \(L_0\) is the sum of input word lengths after adjoining \(h\) and \(R_0\) the number of nonempty relators, and \(s_0=s+1\), the exact counts are
\[
|V|=1+2s_0+3L_0+R_0,\quad |E|=3s_0+1+12L_0,\quad |F|=1+9L_0.
\]
Thus all counts are linear in the explicit presentation/word length. No quotient group is computed in the compiler.

## 3. The bounded-alphabet Gram bank and its converse

### 3.1 A symbolic Gram matrix

In a real Euclidean coefficient space take an orthogonal bank of symbols \(P_v\) for vertices (squared norm 1) and \(X_e\) for edges (squared norm 2), with every distinct symbol orthogonal. In particular \(X_e\) and \(X_{e'}\) for the parallel pair are orthogonal. The actual row labels of the matrix are:

* \(P_v\), for each vertex;
* \(C_e(t)=P_u+t^2P_v+tX_e\) for each oriented edge \(e=(u,v)\) and each \(t\in\{1,-1,2,-1/2\}\);
* \(F_\sigma=P_u+P_v+P_z+X_{uv}+X_{uz}+X_{vz}\), for each face on three distinct vertices, where its three edge *indices* are used.

Let \(G_0\) be the Gram matrix of this list and set \(M=16G_0\). It has order \(N=|V|+4|E|+|F|\). Multiplying each coefficient vector by 4 makes every coefficient integer. The largest squared norm before scaling is \((1+2^2)^2=25\), and every Gram entry is nonnegative:

* Pairings with an anchor \(P_v\) are nonnegative.
* Two rows on the same edge have inner product \((1+ts)^2\); distinct edge indices share only nonnegative anchor contributions, even for the parallel pair.
* If the face uses that exact edge, its inner product with \(C_e(t)\) is \((1+t)^2\); otherwise only anchor contributions can occur.
* Face-face pairings are nonnegative since all their coefficients are nonnegative.

Therefore the exact integer Gram entries lie in \([0,400]\) by Cauchy-Schwarz, with no bound depending on the presentation. Every output is PSD. The coefficient rows have at most six nonzero coordinates, so the whole explicit matrix is constructed in polynomial time, without group enumeration or irrational entries.

### 3.2 Positive factors from a detecting finite quotient

Suppose \(w\) survives in a finite quotient \(Q\), with \(D=|Q|\). Use the left regular real representation (permutation matrices) of \(Q\), which has trace zero on every nonidentity element. Use the flat transports of Section 2, making \(e'\) identity; the relative transport of the parallel pair has trace zero.

Take orthogonal copies of \(\mathbb R^D\), one per vertex. Denote their projectors by \(J_v\). On their orthogonal direct sum use
\[
P_v=J_v/\sqrt D,\qquad
X_e=(U_{v\leftarrow u}+U_{u\leftarrow v})/\sqrt D,
\]
where each transport is supported on its indicated off-diagonal block. Their Gram is precisely the coefficient-bank Gram: anchors have squared norm 1, edges 2, all different supports are Frobenius-orthogonal, and the parallel pair has inner product \(2\operatorname{Tr}(U_eU_{e'}^*)/D=0\).

All listed rows are physically PSD. The edge row restricted to \(V_u\oplus V_v\) equals
\[
\frac1{\sqrt D}\begin{pmatrix}I\\tU_{v\leftarrow u}\end{pmatrix}
\begin{pmatrix}I\\tU_{v\leftarrow u}\end{pmatrix}^{*}.
\]
The face row similarly equals \(1/\sqrt D\) times the Gram outer product of vertical block column \((I,U_{v\leftarrow u},U_{z\leftarrow u})^\mathsf{T}\), since flatness supplies the remaining cross block. Multiply all factors by 4 to get Gram \(M\). If rational factors are wanted, replace the regular representation by its direct sum with itself \(D\) times: the vertex dimension becomes \(D^2\), the common normalization is \(1/D\), and all factors are rational. This proves actual existence, not just approximation.

### 3.3 Extracting a representation from arbitrary factors

Conversely let \(M\) admit any finite CPSD factorization, over real symmetric or complex Hermitian matrices. Divide all factors by 4. We now use the same symbols for their physical matrices. Set \(X_e=(C_e(1)-C_e(-1))/2\). The symbolic Gram identities hold as literal matrix identities because the squared Frobenius norm of the difference in each coefficient-linear identity is zero. In particular the entire symbolic bank Gram holds, and all four edge formulas and every face formula hold.

The nonzero anchors \(P_v\) are PSD and have pairwise orthogonal support spaces \(V_v\): for PSD matrices, trace of their product zero implies their product is zero (apply the square root congruence and the nonnegative trace). Their supports have positive dimension. Let \(D_0=\sum_v P_v\).

For a fixed edge \(e=(u,v)\), write \(P=P_u,Q=P_v,X=X_e\). Since the Gram pairing of \(C_e(t)\) and \(C_e(-1/t)\) vanishes, their physical product is zero for \(t=1,-1,2\). Expanding it using \(PQ=QP=0\) gives
\[
0=P^2+Q^2-X^2+t(XP-QX)+t^{-1}(XQ-PX).
\]
The three functions \(1,t,t^{-1}\) at these three distinct nonzero values have nonsingular evaluation matrix (multiply each row by \(t\) to obtain the quadratic Vandermonde). Therefore
\[
X^2=P^2+Q^2,\quad XP=QX,\quad XQ=PX.
\]
Because \(X\) is Hermitian, \(\ker X=\ker X^2\). Thus its support is exactly \(V_u\oplus V_v\). It commutes with \(D_0\) since it commutes with \(P+Q\) and annihilates every other anchor. On the common support \(\bigoplus_v V_v\), \(D_0\) is positive definite; outside that support all listed factors vanish. With its inverse on this support (and zero otherwise), define
\[
J_v=D_0^\dagger P_v,\qquad Y_e=D_0^\dagger X_e .
\]
The \(J_v\) are precisely orthogonal support projectors. All inverse products commute and \(Y_e\) is Hermitian, with \(Y_e^2=J_u+J_v\) and \(Y_e J_u=J_vY_e,\ Y_e J_v=J_uY_e\). So its block \(U_{v\leftarrow u}=J_vY_eJ_u\) is unitary between the two spaces; the other block is its inverse. Connectivity forces every vertex space to have the same dimension \(d_0\ge1\). There is no assumption of uniform anchor eigenvalues.

Every face row commutes with \(D_0\). On the common support its normalized version \(D_0^\dagger F_\sigma\) is PSD (it equals congruence by the positive inverse square root). In the three indicated spaces this has the literal block matrix
\[
\begin{pmatrix}
I&U_{u\leftarrow v}&U_{u\leftarrow z}\\
U_{v\leftarrow u}&I&U_{v\leftarrow z}\\
U_{z\leftarrow u}&U_{z\leftarrow v}&I
\end{pmatrix}.
\]
Its Schur complement of the first identity block has zero diagonal blocks, hence has zero off-diagonal too by PSD. This is precisely \(U_{v\leftarrow z}=U_{v\leftarrow u}U_{u\leftarrow z}\), and consequently the entire face is flat. These equalities apply to the actual edge indices, including the test face.

Let the holonomy of a generator be the ordered product around its base cycle, as a unitary on \(V_o\). By the strip/cap equations in Section 2 all relators hold, giving a representation of the original presentation, with \(h=w\). If its holonomy on \(h\) were identity, the test face would force \(U_e=U_{e'}\). Then \(Y_e=Y_{e'}\) and \(X_e=D_0Y_e=D_0Y_{e'}=X_{e'}\), impossible because the bank prescribes \(\langle X_e,X_{e'}\rangle=0\) and \(\|X_e\|_F^2=2\). In particular this argument does not assume the ambient normalized trace of a holonomy is the same as a weighted trace.

Thus every finite factorization gives a finite-dimensional linear representation in which \(w\) is nonidentity. A finitely generated linear group is residually finite. For clarity, one can see the required elementary consequence directly: take the finitely generated subring of \(\mathbb C\) containing the generator/inverse matrix entries; invert one nonzero entry of the detecting word minus identity. This is a nonzero finitely generated \(\mathbb Z\)-algebra, hence has a maximal ideal with finite residue field (the Jacobson property of finitely generated \(\mathbb Z\)-algebras, or the usual proof of Malcev residual finiteness). Reduction gives invertible matrices in a finite field and preserves that nonzero entry. Its finite image detects the word. The same proof applies to real entries. Combined with 3.2, this proves the claimed equivalence.

## 4. Undecidability and no computable rank bound at fixed entry alphabet

Suppose a Turing algorithm decided CPSD membership for arbitrary order and entries in \(\{0,\ldots,400\}\), even with the promise of doubly nonnegative input. For a finite presentation with generators \(g_i\), run it on the compiler output for the distinguished word \(g_i\), for each \(i\). A nontrivial finite quotient exists exactly when at least one of these words survives in a finite quotient. The compiler theorem turns this finite disjunction into a terminating decision algorithm, contradicting Bridson–Wilton's Theorem A. This deduction uses neither a promise about closure nor an approximation threshold.

For each fixed \(d\), existence of a CPSD factorization of common order at most \(d\) is decidable: use order exactly \(d\) by zero-padding all factors, impose their Gram equations and write the PSD constraints via \(A_i=B_iB_i^*\), with real variables (real and imaginary parts for complex factors). This is a finite existential real polynomial system, decidable by quantifier elimination. Now suppose \(f(N)\) were a total computable upper bound on rank of all affirmative matrices of this alphabet and order \(N\). Test the system at \(d=f(N)\): by definition this would decide the preceding undecidable problem. It suffices that the asserted bound apply only to affirmative compiler outputs, all of which admit rational real symmetric factors by 3.2. Real and complex ranks each yield this contradiction separately. The same undecidability holds for *rational CPSD membership* on the compiler's inputs because the affirmative witnesses in 3.2 are rational and any rational witness is a real one.

No assertion is made that the scalar maxima for a fixed alphabet and fixed order are infinite; each such maximum is finite. We prove that no computable function uniformly dominates them. In contrast, the explicit growth result below has an ordinary elementary lower bound, and does not rely on undecidability.

## 5. A uniform explicit doubly exponential family

For each \(m\ge0\), use generators \(x,y,z,u,v,x_0,\ldots,x_m\). Write \([a,b]=aba^{-1}b^{-1}\). Impose the relators
\[
[x,y]=z,\quad [x,z]=[y,z]=1,\quad
uxu^{-1}=y,\quad vzv^{-1}=x,\quad x_0=x^2,
\]
\[
x_{i+1}=v[x_i,ux_i u^{-1}]v^{-1}\quad(0\le i<m),\qquad x_m^2=1.
\]
Use distinguished word \(w=x_m\). Adjoin \(h=x_m\) as in Section 2. In particular \(s_0=m+7\); the relator lengths, counting individual signed letters, are \(5,4,4,4,4,3\), then \(m\) words of length 11, and two words of length 2 (including \(h^{-1}x_m\)). Hence \(L_0=28+11m,\ R_0=8+m\), and the counts in Sections 2–3 give \(N_m=1792+675m\).

In **every** representation, the first three relations give \([x^e,y^e]=z^{e^2}\) for positive integers \(e\): move the \(x\)'s across the \(y\)'s one at a time using \(xy=zyx\) and centrality of \(z\) within this subgroup. The conjugation relations and recursion therefore imply
\[
x_i=x^{E_i},\qquad E_0=2,\quad E_{i+1}=E_i^2,\quad E_i=2^{2^i}.
\]
Let \(K=2E_m=2^{2^m+1}\). In every representation extracted from a finite CPSD factorization we have \(x^K=I\) but \(x^{K/2}\ne I\) since \(x_m\) is detected. As \(K\) is a power of two, the order of \(x\) is exactly \(K\). The conjugate \(z\) also has order \(K\). Regarding a real representation as complex if necessary, the unitary \(z\) has at least one eigenvalue \(\zeta\) of exact order \(K\) (the order is the lcm of its eigenvalue orders, all powers of two). The nonzero \(\zeta\)-eigenspace is invariant under \(x,y\) by the centrality relations. On it, with dimension \(a\),
\[
xy=\zeta yx,\qquad 1=\zeta^a
\]
by determinants and invertibility. Therefore \(a\ge K\), and the common vertex dimension in every factorization is at least \(K\). The total factor order is at least \(|V|K\), in particular at least \(2^{2^m+1}\). This argument applies to *arbitrary* PSD factors after normalization, not merely regular representations.

It remains to show that these are affirmative matrices. Define a finite representation of the group in \(\operatorname{SL}_3(\mathbb Z/K\mathbb Z)\). For \(E_{ij}\) denoting matrix units take
\[
x=I+E_{12},\quad y=I+E_{23},\quad z=I+E_{13}.
\]
Actual multiplication gives \([x,y]=z\), with \(z\) commuting with \(x,y\). Let \(u\) be the permutation matrix of the three-cycle \(1\mapsto2\mapsto3\mapsto1\), and take the signed permutation \(v\) with \(ve_1=e_1,\ ve_2=-e_3,\ ve_3=e_2\). Both determinants are 1, and direct conjugation gives \(uxu^{-1}=y,\ vzv^{-1}=x\). Set \(x_i=I+E_iE_{12}\). These satisfy every displayed recursion, and \(x_m^2=I\) but \(x_m\ne I\), because \(E_m=K/2\) in the ring. Thus the finite group image detects \(w=x_m\), and Section 3.2 yields an exact rational real CPSD factorization. The matrix compiler itself needs only the list of relators, not even the huge integer \(K\). It is polynomial in \(m\).

This completes the proof of all stated results.

## 6. Reproduction scope

The attached exact verifier tests the literal bounded-entry Gram compiler on finite-group examples (including noncommuting generator images, inverse letters, repeated relator vertices, and the parallel edge), physical PSD Gram realization and the extraction identities with nonuniform commuting anchors, the determinant/eigenvalue power-of-two arithmetic, and actual elementary matrix relators modulo \(2^{2^m+1}\). It tests the linear-size counts symbolically and on explicit finite templates. Finite checks are controls, not proofs of the undecidability theorem or lower bound for arbitrary factor sizes; those are supplied above.

Independent hostile mathematical reviews of the full proof, including the finite-quotient equivalence, arbitrary-dimension factor extraction and explicit determinant lower bound, and independent byte-identical Python reproductions are complete. The verifier records 324,460 exact controls, including 284,828 physical sparse integer Gram entries, 4,840 literal edge PSD outer products, 4,840 zero products, 856 actual flat faces and 856 face PSD outer products, 1,210 normalized edge involution checks, 13 modular presentations through m=12, and six explicit large symbolic Gram/alphabet controls. These finite controls do not replace the arbitrary-size proof or prove the undecidability theorem by experiment. Run `bash replay.sh` (Python standard library only) to reproduce `verified.json` byte for byte.
