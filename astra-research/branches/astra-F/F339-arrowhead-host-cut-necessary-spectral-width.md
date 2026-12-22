# F339 — A shared spectral host cannot serve arbitrarily many disconnected dense components in one arrowhead layer

Consider the literal graph pencil \(T_G=xI+\sum_e y_e E_e\). Partition its physical coordinates into a host \(H\) of dimension \(h\) and disjoint guest groups \(G_i\) of dimensions \(D_i\), with no graph edges between different guest groups. Edges between host and guests, if present, will not be used. On guest \(i\), let \(p_i\) be the number of internal edges, and let \(d_{i,1}\ge d_{i,2}\ge\cdots\) be its right-side (column) degree list padded by zeros to length \(D_i\). Define
\[
 q_i=\begin{cases}
 0,&p_i+1\le D_i,\\
 \min\{q:\sum_{j=1}^q d_{i,j}\ge p_i+1-D_i\},&p_i+1>D_i .
 \end{cases}
\]
For \(D_i>0\) this minimum exists and is at most \(D_i-1\) in the nontrivial case. Work over \(\mathbb R\) or \(\mathbb C\), and at the full physical minimum count \(R=D=h+\sum D_i\). In a **single arrowhead layer**, there are exactly \(D_i\) columns of the output factor matrix for guest i, each supported in that guest plus H, and h shared columns with no support restriction. Coefficients and all these columns may vary arbitrarily with approximation bias; no Laurent assumption and no common eigenvalue assumption on the shared columns.

**Theorem.** If the pencil is approximable arbitrarily closely by such tapes, then
\[
  h\ \ge\ \sum_i q_i .
\]
This is a constant positive bias obstruction for the specified support, no matter how large the tape amplitude. In particular every connected unicyclic guest requires at least one host dimension; to graft \(d\) such guests on a root tree in one layer needs at least \(d\) independent host coordinates. F334 meets that exactly when its root tree has \(d\) available eigenlines. It is not a barrier to arbitrary rank-\(D\) tapes: the logarithmic-depth reuse F337 avoids the single arrowhead arrangement with the original host. A dense guest \(K_{a,b}\) contributes at least \(\lceil(ab+1-a-b)/a\rceil\) when this is positive (column degrees a). A shared host with h lines can sit in an arbitrarily ill-conditioned spectral chart; the argument only uses physical guest-to-guest blocks.

## 1. Factor the entire off-diagonal correction through the *one* host

For sufficiently close \(D\)-term approximants the first slice is invertible. Right-normalize it to I, preserving its limit, without changing output factor columns. The product count equals dimension, so all x-coefficients and both factor arrays are invertible. This yields slices \(K_e=W\Lambda_e W^{-1}\) with diagonal \(\Lambda_e\); \(K_x=I\) has \(\Lambda_x=I\). By our output support, after ordering the unshared and shared columns, write
\[
 W=\begin{pmatrix}A& U\\ V&B\end{pmatrix},
 \qquad A=\operatorname{diag}(A_i),
\]
with each \(A_i\) square \(D_i\times D_i\) and B of shape \(h\times h\). We may assume all \(A_i\) invertible: for each approximant perturb them within their allowed square support by arbitrarily small generic diagonal shifts, leaving other columns and all diagonal profiles unchanged. Invertibility of W is open and each resulting slice depends continuously on W at that approximant, so the perturbation can be made smaller than any prescribed bias margin even for an ill-conditioned sequence. This density argument is over the native real/complex field.

Write \(L_e=\operatorname{diag}(L_{i,e})\) for unshared diagonal profiles and \(M_e\) for shared diagonal profiles. For the invertible Schur complement \(S=B-VA^{-1}U\), block inversion gives guest-to-guest blocks
\[
  (K_e)_{ij}=\mathbf1_{i=j} A_i L_{i,e} A_i^{-1}
                  +X_i(e) R_j,\qquad
  X_i(e)=\big(A_i L_{i,e} A_i^{-1}U_i-U_i M_e\big)S^{-1},
  \quad R_j=V_j A_j^{-1}.
\]
Thus all guest-pair corrections share one h-dimensional intermediate space. This uses all independently varying \(M_e\), not their equality to a scalar profile; subtracting a common eigenvalue would be an unnecessary assumption. At e=x the correction vanishes and the baseline is I.

Stack rows for each group i over the x slice and the guest-i internal edge slices only, retaining the \(D_i\) physical output rows for that group. The resulting block correction matrix C has rank at most h because it is the stack of \(X_i(e)\) times the concatenation of the \(R_j\). All its off-diagonal \(C_{ij}\) are \(O(\epsilon)\): the compared target block is zero and no baseline contributes there. This comparison involves only guest coordinates, so a change of basis inside the host, even precision-dependent, does not alter it.

## 2. A robust coordinate lower on each diagonal correction block

For a fixed guest of dimension \(D_i\), let \(Z\) be any subspace of its input physical space of codimension \(q<D_i\), and let \(P=Z^\perp\). Restrict the target slices to Z. For each output vertex a the remaining edge functionals have rank \(\deg(a)-\dim(N(a)\cap P)\) (identify coordinate duals with coordinates; in the complex case use conjugate space consistently, which preserves dimensions and coordinate support). Different output rows contribute independent linear maps. The identity slice adds one more dimension: if some vector of Z has a nonzero right-side component, the identity has such an output whereas edge maps land in the left-side space; if \(Z\) lies entirely on the left side then all edge slices vanish while identity on Z is nonzero. It follows that the left slice-span dimension on Z is
\[
   1+p_i-\sum_a\dim(N(a)\cap P).
\]
Choose a pivot coordinate set \(J\) of size q on which projection is injective on P (some q coordinates give an invertible minor on a basis). For every coordinate subspace indexed by I this gives \(\dim(P\cap\mathbb K^I)\le |J\cap I|\). Therefore \(\sum_a\dim(N(a)\cap P)\le\sum_{j=1}^q d_{i,j}\), attained when P is the span of the q highest-degree right-side coordinates (adding zero-degree coordinates if needed). In particular if \(q<q_i\) the restricted target always has slice-span dimension at least \(D_i+1\). This argument is purely coordinate and holds over every field for the dimension assertion.

Now take \(q=q_i-1\) when \(q_i>0\). On the native compact Grassmannian of such inputs Z, the \((D_i+1)\)-st singular value of the target slice-flattening restricted to Z has a strictly positive minimum \(\kappa_i\). To see continuity without keeping a moving basis, form \(T_e P_Z\) on the entire input dimension, with \(P_Z\) the orthogonal projection onto Z; rank is the same. In contrast all baseline maps \(A_i L_{i,e} A_i^{-1}\) (including x) span at most \(D_i\), and restricting them cannot increase this rank. If \(\sigma_{q_i}(C_{ii})<\delta\), take Z orthogonal to the first \(q_i-1\) right singular vectors of \(C_{ii}\). Each correction restricted to Z then has operator norm \(<\delta\); stacking the corresponding vectorized slices adds a dimension-dependent fixed factor. As \(\epsilon,\delta\) become small this would put the target flattening within \(o(1)\) of rank at most \(D_i\), violating \(\kappa_i\) (e.g. by the singular-value distance bound). Thus for all sufficiently close tapes \(\sigma_{q_i}(C_{ii})\) is bounded away from zero uniformly in their factors and spectra. Nothing relies on relative equality of any Fourier roots or scale exponents.

The diagonal-block matrix formed from C therefore has at least \(\sum q_i\) singular values bounded away from zero. The off-diagonal blocks of C tend to zero in fixed finite dimension, so C itself has rank at least that sum for all sufficiently close tapes, proving the claimed host cut.

## 3. What this kills, and remaining room

For an all-unit-surplus test family (many cycles plus one small tree), reusing one shared line for multiple separate donors **at the same arrowhead level** cannot work even if all shared diagonal profiles are chosen arbitrarily and all poles are unconstrained. This rules out the direct simultaneous-fusion shortcut to a uniform cubic bound. It does not show that γ exceeds 3: other bases can have many physical guest groups in one unshared output column, or can change their guest inventory across layers; F337 does the latter. The lower is one-sided: input-side spectral support gives the corresponding degree-sorted bound on the other bipartite side after transposing the whole pencil. Without that support assumption, an output arrowhead does not force the left-side bound. No theorem about unrestricted dense MM rank or exponent follows.

Replay `f339-replay/verify_arrowhead_cut.py` verifies the Schur-block expression on exact rational matrices including multiple independent shared profiles, and independently exhausts all binary RREF subspaces on small graph examples to check the restricted-span degree formula and pivot minimization. The dimension test is a finite-field crosscheck, not the native compactness argument. Prior inputs: standard Schur inversion/pivots, F333 graph circuit construction, F334 spectral reassignment, F337 layering. No publication.
