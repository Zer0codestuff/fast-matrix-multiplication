# Completely positive semidefinite Gram factorization has no rational field descent, even allowing arbitrary dimension

## Result

For each list of distinct primes $p_1,\ldots,p_k$, $k\ge1$, we construct an explicit nonnegative **integer** symmetric matrix $M$ of order $1+190k$ with real completely positive semidefinite rank exactly $1+9k$. For **every** subfield $F\subseteq\mathbb R$, the following are equivalent:

1. $M$ has an exact completely positive semidefinite factorization over $F$, in any finite dimension: there are symmetric PSD matrices $B_j$ with entries in $F$ and $M_{ij}=\operatorname{tr}(B_iB_j)$.
2. $\sqrt{p_1},\ldots,\sqrt{p_k}\in F$.

Thus already one fixed integer matrix has real CPSD rank finite and **no rational CPSD factorization of any size**. The family forces any coefficient field to contain a prescribed multiquadratic field of degree $2^k$, exponential in the order of the input matrix. It has a real rank-optimal factorization over that very field. Choosing the first $k$ primes produces an integer input of polynomial bit length in $k$. The requirement also holds for factor entries in any ordered subfield of the real algebraic numbers. This is a symmetric Gram-factorization theorem, not a claim about ordinary asymmetric PSD rank, for which a rational nonnegative matrix always has a rational diagonal factorization.

The obstruction is an exact flat local transport with nontrivial square class, followed by a single positive-semidefinite spectral test on each unfilled cycle. Orthogonality constraints extract the transport from **arbitrary-size symmetric Gram factors**, not merely rank-one or minimal-size factors. The last PSD test excludes the negative-conjugate transport that would otherwise provide rational field descent.

## 1. Explicit scalar data

Start with a common vertex $o$. For each prime $p=p_i$ introduce two distinct vertices $a_i,b_i$ and the unfilled three-cycle $C_i=(o,a_i,b_i,o)$. Assign its edge $oa_i$ the parity label 1 and its other two edges label 0. Labels are in $\mathbb F_2$ and edges are unoriented. To enforce a double-loop relation, introduce six distinct auxiliary vertices $u_0,\ldots,u_5$ for this cycle, and put $v_j=o,a_i,b_i$ periodically (indices modulo 6). Include:

* the six domain edges $u_j u_{j+1}$, each carrying the label of $v_j v_{j+1}$;
* vertical edges $u_j v_j$ of label zero, diagonals $u_j v_{j+1}$ carrying the label of $v_j v_{j+1}$, and strip triangles $\{u_j,u_{j+1},v_{j+1}\}$, $\{u_j,v_j,v_{j+1}\}$;
* a distinct apex $f_i$ with six radial edges $f_i u_j$ and cap triangles $\{f_i,u_j,u_{j+1}\}$. The radial label at $u_j$ is the sum modulo 2 of the domain edge labels from $u_0$ to $u_j$ in the indicated cyclic order.

All triangles have parity sum zero. The radial assignment closes because the domain goes twice around the base. The base triangle itself is NOT a face. Distinct lanes meet only at $o$. The actual graph contains exactly $r=1+9k$ vertices, $27k$ edges and $18k$ faces; no identification of the auxiliary vertices is made. For an edge $e$ in lane $i$, let $q_e=1$ if its label is zero and $q_e=p_i$ otherwise. Every face has $q_{uv}q_{uw}/q_{vw}$ a square of a positive rational. All choices, including the ordering of the vertices of each face, can be made deterministically by the indicated labels.

In the physical real space $\mathbb R^r$ with coordinate vector $e_v$, write
$$
 P_v=e_ve_v^T,\qquad X_{uv}=\sqrt{q_{uv}}(e_u e_v^T+e_v e_u^T).
$$
Take the following list of actual PSD factors:

* every $P_v$;
* for every edge with ordered endpoints $u,v$ and $q=q_{uv}$, six labelled matrices $C_e(t)=P_u+qt^2P_v+tX_e$ for $t=1,-1,2$ and the corresponding three values $-1/(qt)$ (keep duplicates as separate labels). These are outer products of $e_u+t\sqrt q\,e_v$.
* for every ordered face $(u,v,w)$, the matrix
$$
 T_{uvw}=P_u+q_{uv}P_v+q_{uw}P_w+X_{uv}+X_{uw}+d X_{vw},\qquad d=\sqrt{q_{uv}q_{uw}/q_{vw}}\in\mathbb Q_{>0}.
$$
This is the outer product of $e_u+\sqrt{q_{uv}}e_v+\sqrt{q_{uw}}e_w$.
* for each base cycle, the additional matrix
$$
 Z_i=\tfrac32(P_o+P_{a_i}+P_{b_i})+c_i X_{oa_i}+X_{a_i b_i}+X_{o b_i},\qquad c_i=1/\lceil\sqrt{p_i}\rceil\in\mathbb Q.
$$
For $b=c_i\sqrt{p_i}\in[1/2,1]$, its physical 3-by-3 block is $\tfrac32 I+H_+(b)$, where
$$
 H_+(b)=\begin{pmatrix}0&b&1\\ b&0&1\\1&1&0\end{pmatrix}.
$$
It is positive definite: on the antisymmetric line its value is $3/2-b>0$, and the other 2-by-2 block has diagonal $3/2+b,3/2$ and off-diagonal $\sqrt2$, with determinant $(3/2)(3/2+b)-2>0$. Also $(1,1,1)(\tfrac32I-H_+(b))(1,1,1)^T=1/2-2b<0$. This second strict inequality is the key additional PSD test, not a normalization assumption.

There are exactly $1+190k$ factors. The $P_v,X_e$ are pairwise orthogonal under the trace inner product and have respective squared norms 1 and $2q_e$. Every listed factor is a rational linear combination of them, so its entire symmetric Gram matrix $G$ is rational, nonnegative and explicit. Choose the integer $L=4\prod_i p_i\lceil\sqrt{p_i}\rceil$; it clears all coefficients in these combinations, so $M=L^2G$ is an integer matrix. The real factors $L P_v,L C_e(t),L T_{uvw},L Z_i$ lie in the stated multiquadratic field. The anchor factors are pairwise orthogonal nonzero rank-one matrices. In any CPSD factorization of $M$ the corresponding PSD factors have pairwise orthogonal nonzero ranges, because $\operatorname{tr}(AB)=0$ for PSD $A,B$ implies $AB=0$. Thus the real CPSD rank is exactly $r$.

## 2. Arbitrary-dimension transport extraction from Gram data

Suppose $M$ has a CPSD factorization over a subfield $F\subseteq\mathbb R$, of any size. Divide all factors by $L$ to get the Gram data $G$. We reuse the labels $P_v,C_e(t),T_{uvw},Z_i$ for the actual matrices of this factorization. Define its symmetric edge matrix $X_e=(C_e(1)-C_e(-1))/2$. Since every linear dependence of a real vector Gram family holds for *every* realization with that Gram matrix (its squared norm is zero), **all** the rational linear identities in Section 1 hold literally for these actual matrices. In particular all listed factors remain PSD, and the anchor $P_v$ have pairwise orthogonal nonzero ranges. No comparison to an extremal or rank-one realization is used.

For an edge $u,v$ with $q=q_e$ and $t=1,-1,2$, the physical real factors $C_e(t)$ and $C_e(-1/(qt))$ had trace pairing zero. Thus in the actual PSD factorization their matrix product is zero. Expanding this identity using $P_uP_v=0$, we obtain
$$
 0=P_u^2+P_v^2-X_e^2/q +t(X_eP_u-P_vX_e)+(qt)^{-1}(X_eP_v-P_uX_e).
$$
The equations at $t=1,-1,2$ are an invertible linear system for the three displayed coefficient matrices; hence
$$
 X_e^2=q(P_u^2+P_v^2),\quad X_eP_u=P_vX_e,\quad X_eP_v=P_uX_e.\tag{1}
$$
Because $X_e$ is symmetric, (1) shows its range is exactly $V_u\oplus V_v$, where $V_v=\operatorname{ran}P_v$, and it vanishes on the perpendicular complement. In particular it commutes with $D=\sum_v P_v$. Write $D^\dagger$ for the Moore–Penrose inverse, and $J_v=D^\dagger P_v$ for the orthogonal projector onto $V_v$. These matrices have entries in $F$: one can pick a column basis of $\operatorname{ran}D$ over $F$, construct its projector by a Gram inverse, invert $D$ on this support, and extend by zero on its perpendicular complement. No square-root arithmetic over $F$ is needed. Put $Y_e=D^\dagger X_e$. It is symmetric, and (1) implies
$$
 Y_e^2=q(J_u+J_v),\qquad Y_eJ_u=J_vY_e,\quad Y_eJ_v=J_uY_e.
$$
Thus for every oriented edge define the actual $F$-matrix transport $S_{uv}=J_uY_eJ_v:V_v\to V_u$. It satisfies $S_{uv}^T=S_{vu}$, $S_{uv}S_{vu}=qJ_u$, and is an isomorphism between the vertex spaces. The real normalized transport $O_{uv}=S_{uv}/\sqrt{q_e}$ is an isometry with inverse $O_{vu}$. Since the graph is connected, every vertex space has the same positive dimension. All this holds over the literal ambient factorization size, independent of how large it is.

For any listed PSD factor $T$, its actual expression as a combination of anchors and edges commutes with $D$ and is supported on $\operatorname{ran}D$. The normalized factor $D^\dagger T$ is still PSD, since it is the congruence by $(D^\dagger)^{1/2}$ (used purely over the reals for this assertion). For a face $(u,v,w)$, in the physical orthogonal vertex blocks it has diagonals $I_u,q_{uv}I_v,q_{uw}I_w$ and upper blocks $S_{uv},S_{uw},d S_{vw}$. Schur complement of its first unit block is PSD. The two diagonal blocks of the complement vanish exactly by (1), so its off-diagonal block vanishes too. Consequently
$$
 dS_{vw}=S_{vu}S_{uw},\qquad O_{vw}=O_{vu}O_{uw}.\tag{2}
$$
All oriented versions follow by inversion. This is a genuinely flat transport extracted from arbitrary symmetric PSD Gram realizations.

## 3. Holonomy, positivity, and impossibility of field descent

For a path the product of transports in the direction of travel is an isometry between its endpoint spaces (the arrow from $v$ to $u$ uses $O_{uv}$). For a triangle, (2) says the product along two sides equals the direct transport along the third. For each mapping cylinder, the two strip faces for a domain edge say that going along the domain edge then its next vertical edge equals going along its current vertical edge then the target edge. Multiply these relations around the complete domain cycle. Its holonomy is conjugate by the initial vertical isometry to the holonomy of the target walk, which is exactly twice around the base. The cap triangles give identity holonomy around the domain cycle by telescoping the radial transports. Hence every base holonomy $H_i$ on $V_o$ satisfies $H_i^2=I$. It is orthogonal, so it is self-adjoint and has eigenvalues in $\{+1,-1\}$.

Normalize the actual $Z_i$ by $D^\dagger$ as above. If a base holonomy had a unit $-1$-eigenvector, transport that vector to the other two vertices along the first two base edges. The three resulting vectors in pairwise orthogonal vertex spaces span an invariant 3-dimensional subspace for the normalized $Z_i$. Its matrix on this subspace is $3/2\,I$ plus the weighted triangle adjacency with weights of absolute values $b,1,1$, product of edge signs negative. By changing the signs of those three basis vectors it is orthogonally congruent to $3/2\,I-H_+(b)$: for a triangle all sign assignments with the same product are equivalent by vertex sign switches. Section 1 gave a strictly negative quadratic value for that matrix. This contradicts the actual positivity of $Z_i$. Therefore the entire base holonomy is **identity**.

Now traverse the same base cycle but with the unnormalized actual $F$-matrix transports $S$. Since the base square-class labels are $p_i,1,1$, their literal ambient matrix product on $V_o$, extended by zero on its perpendicular complement, is
$$
  \sqrt{p_i}\,J_o.
$$
Both this product and the nonzero projector $J_o$ have entries in $F$. Dividing at any nonzero entry of $J_o$ proves $\sqrt{p_i}\in F$. This is necessary for every lane. The converse was the literal real factorization in Section 1, which uses only rational numbers and the indicated roots. Standard independence of distinct prime squareclasses implies $[\mathbb Q(\sqrt{p_1},\ldots,\sqrt{p_k}):\mathbb Q]=2^k$. This completes the exact field and arbitrary-dimension obstruction.

## 4. Prior-art gate and scope

Gouveia–Fawzi–Robinson, *Rational and real positive semidefinite rank can be different*, LAA 2016, direct arXiv:1404.4864, proves a rational matrix with PSD rank 4 has no **size-4** rational PSD factorization. Their model has two independent factor families and always permits finite diagonal rational factors; it neither rules out rational symmetric Gram factors in all dimensions nor forces a prescribed multiquadratic field. The completely-positive (entrywise nonnegative vector factorization) analogue has been resolved negatively in 2026: Holden, September 13, [PF-03 Theorem 1.1 and independent formalization record](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/nonnegative-and-positive-factorizations/PF-03), a rational CP boundary matrix with no rational nonnegative factor of any width. Further 2026 preprints report related negative CP results (Shitov, [Zenodo](https://zenodo.org/records/24126592); Eriksson, [AIRR corrected v2, Dec.28](https://airr.science/papers/ARR-2026-3FW443B13483D80D/versions/v2/), whose abstract describes a cubic-field construction). These CP results concern nonnegative vectors, not arbitrary-size noncommuting PSD Gram factors or the present totally-real multiquadratic obstruction. We do not use their constructions or theorems. Burgdorf–Laurent–Piovesan, *On the closure of the completely positive semidefinite cone and linear approximations to quantum colorings*, ELA 32 (2017), studies density/approximation by rational PSD factors, not exact rational Gram membership allowing arbitrary dimension. Abbasi–Klingler–Netzer, arXiv:2012.06471, studies approximate CPSD ranks, not this exact field condition. Gribling–de Laat–Laurent, *Matrices with high completely positive semidefinite rank*, LAA 2017, https://arxiv.org/abs/1605.00988v3 , establishes high ordinary CPSD matrix-size rank lower bounds, distinct from the present coefficient-field obstruction even when the real CPSD rank is small. Current arXiv/GitHub/2025–26 direct searches for rational CPSD Gram factorizations, field dependence and exact rational factors found no equal-scope result. No quantum, cryptographic or hardware application is claimed.

The standard-library Python exact verifier has 1,636,587 controls, including 1,086,804 actual full integer Gram cells, 544,164 rational block same-Gram cells, 1,327 actual pre-guard PSD tests, seven actual rational guard outcomes, 189 actual edge matrix identities and 126 actual non-diagonal flat face transports. It exercises explicit rational adversarial block realizations of all constraints except the final positivity guard, and a perfect-square control. Independent hostile review of the full proof passed, and the complete verifier reproduced byte-identically on independent runs. Run bash replay.sh. Finite tests are not the arbitrary-dimension proof.
