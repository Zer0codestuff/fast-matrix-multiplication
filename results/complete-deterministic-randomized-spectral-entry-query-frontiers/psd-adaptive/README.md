# Optimal deterministic entry-query spectral approximation of bounded PSD matrices

## Result and provenance

For any real symmetric or complex Hermitian positive semidefinite matrix \(A\) of order \(n\), with \(A_{ii}\le1\), and \(0<\epsilon\le1/8\), a deterministic adaptive exact-real entry-query algorithm returns a PSD approximation with
\[
 0\preceq \widetilde A\preceq A,\qquad
 \|A-\widetilde A\|_2\le\epsilon n,\qquad
 \operatorname{rank}\widetilde A=O(1/\epsilon).
\]
It reads \(O(\min(n^2,n/\epsilon))\) entries, including the entries needed for its implicit output. This is optimal, up to absolute constants, even for deterministic estimation of the largest eigenvalue. The approximation is represented as a product of an actual selected column bank, a small positive core, and its adjoint. Arithmetic work is \(O(n\epsilon^{-\omega'})\) for any admitted matrix multiplication exponent \(\omega'\in[2,3]\); classical work is \(O(n\epsilon^{-3})\). Small \(n=O(1/\epsilon)\) is handled by reading the whole matrix. No finite precision, nonadaptive, sparse-output, or measured hardware claim is made.

This answers the explicit question immediately after Theorem 11, page 7 of the ITCS 2024 paper of R. Bhattacharjee, G. Dexter, C. Musco, A. Ray, S. Sachdeva and D. P. Woodruff, [Universal Matrix Sparsifiers and Fast Deterministic Algorithms for Linear Algebra](https://arxiv.org/abs/2305.05826) ([published PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol287-itcs2024/LIPIcs.ITCS.2024.13/LIPIcs.ITCS.2024.13.pdf)): whether deterministic spectral approximation of arbitrary bounded PSD entries can match the randomized \(\widetilde O(n/\epsilon)\) entry-query bound. That paper's general PSD universal sparse masks require \(O(n/\epsilon^2)\); its binary/ternary PSD special algorithm has \(O(n\log n/\epsilon)\) queries. Its Theorem 11 supplies the lower-bound method. Its sparse-output lower bound has no conflict with the low-rank dense implicit output here.

The deterministic local additive covariance selection is the BSS-style method of Cohen, Nelson and Woodruff, [Optimal Approximate Matrix Product in Terms of Stable Rank](https://arxiv.org/pdf/1507.02268), Theorem 5, Section 4 (2016). We include the short barrier proof for precision of constants and trace accounting. Merge-reduce of selected kernel-point dictionaries is established in the randomized distributed DISQUEAK of Calandriello, Lazaric and Valko ([AISTATS 2017](https://proceedings.mlr.press/v54/calandriello17a.html)). Deterministic ridge-leverage sorting is studied by McCurdy ([2018](https://arxiv.org/abs/1803.06010)); it is not the universal optimal adaptive-entry theorem here. Randomized recursive Nyström already achieves optimal-scale sampling (e.g. Musco–Musco, [2017](https://arxiv.org/abs/1605.07583)). The new step is ridge proportional to the represented subtree's size, *trace-preserving* deterministic additive local selection, and a geometrically varying per-level error ledger that eliminates every logarithmic factor in the query bound. Recent 2024–26 primary search of deterministic kernel/Nyström entry access, spectral approximation and the exact named question, including GitHub, found no equal-scope answer. This is an exact-real algorithmic theorem, not a claim about ordinary multiplication exponent.

## 1. Deterministic ridge-and-trace selection in a known local Gram bank

We first recall the elementary additive selection lemma in a self-contained form. Let \(P=\sum_{i=1}^m a_i a_i^*\preceq I\), \(\operatorname{tr}P\le K\), \(K>0\). For any \(0<\rho\le1/8\) one can choose nonnegative multipliers supported on at most \(N=\lceil K/\rho^2\rceil\) atoms whose sum of updates, divided by \(N\rho\), is within \(3\rho I\) in Loewner order of \(P\).

If \(P=0\) the empty bank is exact. Otherwise start \(Z=0,U=KI,L=-KI\) and maintain \(L\prec Z\prec U\), \(\operatorname{tr}(P(U-Z)^{-1})\le1\) and \(\operatorname{tr}(P(Z-L)^{-1})\le1\). Put \(\delta_u=\rho+2\rho^2,\delta_l=\rho-2\rho^2\), \(U'=U+\delta_u P,L'=L+\delta_l P\). Since the lower potential is at most 1, the normalized PSD \(P\) relative to \(Z-L\) has every eigenvalue at most 1, so \(Z-L'\succeq(1-\delta_l)(Z-L)\succ0\) and the shifted lower potential is at most 2. Upper potential has decreased. With \(M_u=(U'-Z)^{-1}\), \(M_l=(Z-L')^{-1}\), define
\[
 u_i=\frac{a_i^* M_u P M_u a_i}{\delta_u\operatorname{tr}(M_u P M_u P)}+a_i^*M_u a_i,
 \quad
 l_i=\frac{a_i^* M_l P M_l a_i}{\delta_l\operatorname{tr}(M_l P M_l P)}-a_i^*M_l a_i.
\]
The denominators are positive. Summing over the atoms gives \(\sum u_i\le1/\delta_u+1\) and \(\sum l_i\ge1/\delta_l-2\). Their difference in the favorable direction is strictly positive because \(1/\delta_l-1/\delta_u=4/(1-4\rho^2)>4\). Take the first \(i\) with \(l_i>u_i\ge0\), necessarily nonzero, and choose update \(\tau>0\) with \(u_i<1/\tau<l_i\). A nonzero atom lies in the range of \(P\); hence its numerator \(a_i^*M_u P M_u a_i\) is strictly positive (otherwise \(a_i^*M_u a_i=0\)). The upper inverse stays positive since \(1/\tau>a_i^*M_u a_i\).

The trace inverse along an upper shift is decreasing convex; the decrease is at least \(\delta_u\operatorname{tr}(M_u P M_u P)\). Along a lower shift it is increasing convex; the increase is at most \(\delta_l\operatorname{tr}(M_l P M_l P)\). Sherman–Morrison now gives upper potential increase at most the former quantity and lower potential decrease at least the latter. Indeed the update terms are respectively \(a_i^*M_u P M_u a_i/(1/\tau-a_i^*M_u a_i)\) and \(a_i^*M_l P M_l a_i/(1/\tau+a_i^*M_l a_i)\). Thus \(Z\gets Z+\tau a_i a_i^*, U\gets U',L\gets L'\) maintains both invariants. After \(N\) rounds, the walls divided by \(N\rho\) differ from \(P\) by at most \(2\rho P+K/(N\rho)I\preceq3\rho I\). Repeated choices aggregate into one multiplier per original atom. Each step uses two inverses and batched quadratic scores, at most \(O((m+d)^{\omega'})\) operations for dimension \(d\) using an admitted exponent, or classical cubic work. All choices use only current atom coordinates.

Now let a local bank consist of actual original feature columns \(v_i\), with positive weights \(w_i\), covariance \(D=\sum_i w_i v_i v_i^*\) and known Gram of the original columns. Suppose this bank represents \(b>0\) original input labels and \(t=\operatorname{tr}D\le2b\). Set \(\lambda=\epsilon/4\), \(\mu=\lambda b\). If \(t=0\), output empty. Otherwise factor just the local PSD Gram to obtain isometric coordinates \(x_i\) in a span of dimension at most \(m\) (ordinary exact PSD Cholesky, dropping zero pivots). Factor \(D+\mu I=RR^*\) in these coordinates. Define
\[
 a_i=2^{-1/2}\begin{bmatrix}\sqrt{w_i}R^{-1}x_i\\ \sqrt{w_i\|x_i\|^2/t}\end{bmatrix}.
\]
The top row bank has operator norm at most one, the scalar row bank has norm exactly one. Consequently \(P=\sum a_i a_i^*\preceq I\) including its off-diagonal blocks, and \(\operatorname{tr}P\le(t/\mu+1)/2\le2/\lambda\). Apply the additive lemma with \(K=2/\lambda,\rho=\eta/6\) for \(0<\eta\le1/8\). The selected original weights satisfy
\[
 -\eta(D+\mu I)\preceq D'-D\preceq\eta(D+\mu I),\qquad
 (1-\eta)t\le\operatorname{tr}D'\le(1+\eta)t,                 \tag{1}
\]
and there are at most \(\lceil72/(\lambda\eta^2)\rceil\) nonzero weights. The first inequality comes from the top principal block and congruence by \(R\); the second is the last diagonal entry. The first holds in the original unknown ambient feature space too, because both covariance operators are supported on the local span and the ridge is positive on its orthogonal complement. Only the local Gram, actual weights and represented cardinality are needed. Both Cholesky steps and feature-coordinate construction can use classical cubic arithmetic; at ordinary merges this setup fits the sum of barrier costs even if \(\omega'<3\), since \(\omega'+1\ge3\) and \(m=O(N)\) there. The final narrower root compression can have \(m>N\); its classical cubic setup is charged separately in Section 3. Complex conjugation, positive square roots, exact tests and arithmetic are allowed in the stated exact-real model. The scalar augmentation is essential: a ridge approximation alone would not bound the trace independent of the ambient dimension.

## 2. Hierarchical selection with a summable increasing accuracy demand

Write \(A=V^*V\) conceptually, with unknown columns \(v_i\), \(\|v_i\|^2\le1\). For any original subtree \(T\), set \(C_T=\sum_{i\in T}v_i v_i^*\), \(b_T=|T|\). Set
\[
 \eta_0=2^{-10},\qquad \eta_l=\eta_0\,2^{-\lfloor l/32\rfloor}\ (l\ge1),
 \qquad s_l=\left\lceil100/(\lambda\eta_l^2)\right\rceil,\quad l\ge0.
\]
Then \(\sum_{l\ge1}\eta_l\le64\eta_0=1/16\). If \(n\le s_0\), read \(A\), output it, and stop. Otherwise create leaves of at most \(s_0\) original indices, read each local Gram exactly, and keep the original weights 1. Pad with empty leaves to a complete binary tree. Every node has its original subtree cardinality, unaffected by selection.

At level \(l\ge1\) join child weighted banks. Read unknown cross-entries of their actual retained indices. Apply (1) with \(\mu=\lambda b_T,\eta=\eta_l\) to their union (or just keep the union if it has no more than \(s_l\) representatives). All surviving weights are nonnegative, and retained Gram entries are already known. Empty subtrees need no queries. Denote the output covariance by \(\widehat C_T\). Induction gives
\[
 \left(\prod_{h=1}^l(1-\eta_h)\right)(C_T+\lambda b_T I)
 \preceq\widehat C_T+\lambda b_T I
 \preceq\left(\prod_{h=1}^l(1+\eta_h)\right)(C_T+\lambda b_T I),
 \quad
 \operatorname{tr}\widehat C_T\le b_T\prod_{h=1}^l(1+\eta_h).       \tag{2}
\]
For the induction, sum the two child inequalities: both the original and selected covariances add, and their ridge terms add exactly. Their trace bounds add, so the input trace at the parent is at most \(b_T e^{1/16}<2b_T\); hence (1) is always applicable. Equation (1) multiplies the comparison constants and trace ledger by the next factor. The product below is at least \(1-\sum_h\eta_h\). No dense operation on \(C_T\) takes place.

Finally apply (1) once to the root's retained bank with \(\mu=\lambda n,\eta=\eta_0\); no new entries are needed for this compression. Its output is a bank of at most \(s_0\) actual indices \(S\) of positive weights, with covariance \(C_S\). In particular
\[
 C_S+\lambda n I\succeq(3/4)(VV^*+\lambda n I).               \tag{3}
\]
The final compression is optional if the bank already has at most \(s_0\) labels.

## 3. Actual output, exact query and work counts, and converse

Read the selected physical columns \(A_{:,S}\), write \(W=\operatorname{diag}(w_i:i\in S)\), \(\mu=\lambda n\), and represent
\[
 \widetilde A=A_{:,S}(A_{SS}+\mu W^{-1})^{-1}A_{S,:}.
\]
An empty selected bank means the zero output. Put \(Y=V_S W^{1/2}\) in the conceptual feature space. The identity \(Y(Y^*Y+\mu I)^{-1}Y^*=C_S(C_S+\mu I)^{-1}\), valid also at deficient rank, gives
\[
 A-\widetilde A=\mu V^*(C_S+\mu I)^{-1}V\succeq0.
\]
By (3), its norm is at most \((4/3)\mu\le\epsilon n\). The output is PSD and has rank at most \(s_0\), including small-\(n\) exact output.

Leaves cost at most \(ns_0\) entry reads. The number of level-\(l\) nodes is at most \(4(n/s_0)2^{-l}\). At a merge the union has at most \(2s_{l-1}\) labels and the only required unqueried entries are cross-entries, at most \(s_{l-1}^2\) up to a constant for complex entries. Since \(s_l=O(s_0 2^{l/16})\), the total over all levels is bounded by an absolute multiple of \(ns_0\sum_{l\ge1}2^{-7l/8}\). The root recompression uses only known entries; the final physical columns cost at most \(ns_0\). If \(n\le s_0\), the exact path costs \(n^2\). These establish the stated joint minimum with absolute constants. Retained indices may depend on previously read entries, so the algorithm is adaptive.

At a level-\(l\) merge \(m\le2s_{l-1}=O(s_l)\), and \(O(s_l)\) barrier rounds each cost \(O(s_l^{\omega'})\). Ordinary Gram factorization setup costs \(O(s_l^3)\), covered by \(s_l^{\omega'+1}\). The geometric work sum is \(O(ns_0^{\omega'}\sum_{l\ge1}2^{-l(1-(\omega'+1)/16)})=O(ns_0^{\omega'})\). Root final compression with the narrower target uses at most \(O(s_0 s_L^{\omega'}+s_L^3)\), covered by the same budget at the last level \(L\); final small inverse is cheaper. Output is implicit, not the materialization of \(n^2\) approximate entries. The exact small path only reads \(A\).

For completeness the known independent-set method gives the lower bound with saturation. Answer identity along any deterministic transcript. Form the undirected graph of probed off-diagonal pairs. With \(q\) entries read, an independent set \(I\) has size at least \(n^2/(n+2q)\), by taking vertices earlier than all their neighbors in a uniform ordering and applying convexity to expected size. A second PSD binary matrix equal to identity except for an all-ones principal block on \(I\) gives the same transcript (including diagonal entries) and has largest eigenvalue \(|I|\), versus 1. If \(q<\min(n^2,n/\epsilon)/128\), \(n\ge2,\epsilon\le1/8\), then \(|I|-1>2\epsilon n\): for \(\epsilon n\ge1\) the size lower bound is \(>64\epsilon n/(1+64\epsilon)\ge(64/9)\epsilon n\); for \(\epsilon n<1,n\ge4\) it is \(>n/(1+n/64)>3\), and for \(n=2,3\) there are no queries. Thus even a deterministic scalar estimator fails on one input. This also excludes any implicit matrix approximation of smaller query complexity. The proof uses no restriction on the representation of the answer.


## 4. Exact reproducibility

Run the standard-library Python verifier via the replay script. It performs 273 actual rational barrier updates at coarse, finite-control parameters: both walls and shifted inverse potentials, literal scores, positive update intervals, completed additive approximation and the regularized covariance plus trace principal blocks are tested by exact fractions. It separately exercises the tree ledger on physical duplicate-rich Gram banks: 87 actual merges, nonzero small perturbations in retained weights, 21 literal Nyström cores and residual matrices, and full query-cache bookkeeping. That small test compressor uses exact duplicate consolidation plus a controlled reweighting; it does not pretend to execute the universal large-constant barrier schedule on small matrices. The universal barrier is independently executed through all rounds on the local fixtures. There are also 2,208 exact geometric-capacity and work controls and 90 actual finite graph transcripts with PSD indistinguishable witnesses. The fixtures are real rational specializations; the complex and asymptotic statements follow from the mathematical proof. No measured running-time competitive claim is made.
