# F390 — The maximal balanced literal trilinear border-rank gap at every prime

For every prime p there are explicit, 0/1, fully concise \(3\)-tensors with the **same three dimensions** \(w+2\) in all fields, and exact border rank
\[
           w+2 \quad(\operatorname{char}K=p),\qquad
           \frac32w+2\quad(\operatorname{char}K\ne p).
\]
Here \(w\) is any positive multiple of \(2(q^2+q+1)\), \(q=p^e\), \(e\ge1\). The field-independent target is a trilinear weight-two CW edge tensor; fixed-residue Laurent-polynomial and geometric border both give the displayed numbers. The off-characteristic real Euclidean value is the same. This is the **maximum possible separation within all fully concise equal-width members of this whole weight-two class**, not a maximum over all tensors. It is not a dense MM or asymptotic-rank claim. A second construction below gives arbitrary finite programmable drops at exactly three modes.

### 1. Integer projective-plane identity and exact skew carry

Let \(A\) be the symmetric 0/1 matrix indexed by projective points in \(\mathbb F_q^3\), with \(A_{[x],[y]}=1_{x^\top y=0}\). This includes any diagonal incidence when a point is isotropic; do not zero that diagonal. Here \(N=q^2+q+1\), each row sum is \(q+1\), and any two distinct rows meet in exactly one label. Thus over the **integers**
\[
                         A^2=q I_N+J_N,\qquad A J_N=(q+1)J_N .
\]
This is the classical point/hyperplane identity, used with its diagonal, unlike the complement in F389. Set \(w=2N\) and put the following **literal** generator blocks on the three pairs:
\[
 P_{AB}=I_w,\qquad M_{BC}=\begin{pmatrix}I_N&A\\0&I_N\end{pmatrix},
 \qquad Q_{AC}=\begin{pmatrix}A&J_N\\0&I_N\end{pmatrix}.
\]
The three corners are the usual unit weight. The pair AB spans all generators in A,B; BC is unimodular and spans all generators in C (as well as B). The zero/socle slices add two independent coordinates, hence full concision in every field even when A is singular.

Apply F387 with the BC pairing made identity by a C-basis change, so the active AC block becomes \(Q'=QM^{-1}\), with no BC radicals. The remaining alternating form \(\Omega=P{Q'}^\top-Q'P^\top\) is congruent via the unimodular M to \(Q^\top M-M^\top Q\). Indeed
\[
     M^\top Q=\begin{pmatrix}A&J_N\\A^2&AJ_N+I_N\end{pmatrix},
     \qquad Q^\top M-M^\top Q=\begin{pmatrix}0&qI_N\\-qI_N&0\end{pmatrix}.
\]
The integer calculation does not invert q or divide by two. Thus \(\Omega\) has rank zero in characteristic p and rank \(w\) otherwise. F387 gives exact border \(w+2+\operatorname{rank}(\Omega)/2\); repeating the independent raw blocks (and sharing the same three corners) proves the stated width multiples. No field-dependent change of the literal target is made. As in F387 every balanced fully concise weight-two tensor is bounded across any field between \(w+2\) by ordinary mode flattening and \(2+\lfloor3w/2\rfloor\) by oriented adjacency size. The example meets both extrema.

### 2. Arbitrary programmable prime drops at exactly three modes

For any n×n binary matrix U let \(w=2n\), \(P=M=I_w\) and \(Q=\begin{psmallmatrix}I_n&U\\0&I_n\end{psmallmatrix}\). The same F387 formula is exactly
\[
                     2n+2+\operatorname{rank}_K U.
\]
Full concision is immediate from the two identities. In particular for finitely supported nonnegative integers \(c_p\), choose U with \(c_p\) copies of the \((p+1)\)-square \(J-I\) plus identity padding. Then characteristic-zero border \(3n+2\) loses exactly \(c_p\) terms in characteristic p, with no other exceptional prime and every tensor coefficient still 0 or 1. F389's compact explicit selector or cited smaller determinant-based existence selector can replace these blocks to shrink n; here U need not be symmetric. More generally, a prime dropping matrix rank by a specified amount (or an entire specified matrix-rank profile realized over finite characteristics) transfers literally via this trilinear embedding. Unlike F389's many-way compiler, the odd/nonselected lower is not generally a bipartition flattening of the three legs, so we make no automatic claim on asymptotic ordinary rank.

### 3. Prior and replay

The point/hyperplane integer identity is classical finite geometry (see [Hamada](https://doi.org/10.1016/S0021-9800(69)80046-3) for neighboring characteristic rank theory). The exact balanced trilinear statement uses its conversion to a **unimodular** skew carry under the F387 exact tensor formula, not the p-rank of the incidence matrix itself. In particular using a nonunimodular cross block would not show the same field-independent maximum. Local exact replay: python3 f390-replay/verify_maximal_trilinear_prime_gap.py: 144,672 exact integer skew entries (eight projective plane fields), 52,096 full Laurent coefficients on normalized integrated q=2,3 tapes in selected/cross characteristics, and 36 trilinear programmable drop checks. Uses the locally verified F387/F389 replay helpers. No external dissemination.

