# Sharp relative PCA recourse under low-rank matrix perturbations, and failure of exact rank-one stability

## Statement and prior gate

Let C,B be arbitrary d×d real symmetric or complex Hermitian positive semidefinite covariance matrices, rank(B−C)≤r, and 1≤k<d. Write T_k(C)=Σ_{i>k}λ_i(C) for decreasing eigenvalues, L_C(P)=tr C(I−P) for an actual orthogonal rank-k projector. Squared recourse is ||P−Q||_F², not a count of changed eigenvectors nor unsquared path length.

**Main theorem.** For every exact top-k projector P of C (arbitrary choices in ties), a deterministic band construction produces a rank-k Q with L_B(Q)≤(1+ε)T_k(B) and
\[
 \|P-Q\|_F^2\le C_0 \min\{k,d-k,r\log(2/\epsilon)\},\qquad 0<\epsilon<1/2.
\]
There are matching examples, even **positive** rank-at-most-r additions to real diagonal C, in which *every pair* of (1+ε)-relative endpoint projectors must move by at least c_0 min{k,d−k,r log(2/ε)}. Thus this is a sharp worst-case single-transition theorem even allowing approximate old endpoints in the minimization, with no gaps, conditioning or update-amplitude assumptions. For ε=0, already a **single row append**, with both positive definite covariance matrices of condition number ≤6, can force Θ(min(k,d−k)) exact movement. The result applies to low-rank changes of rectangular data because rank(A_new* A_new−A_old* A_old)≤2 rank(A_new−A_old) (same dimensions after padding zeros). It treats all update signs, in particular deletions and replacements. This is a deterministic spectral construction, not a new running-time exponent, near-input update bound, or a repeated-online per-step guarantee from an arbitrary previous approximate output.

Direct prior: Woodruff and Zhou, *Consistent Low-Rank Approximation*, ICLR 2026 [published version](https://openreview.net/pdf?id=3sJ4zKToW6), §2.2 Lemma 2.1, [arXiv 2603.02148v1](https://arxiv.org/html/2603.02148v1), Lemma 2.3, claim the exact rank-one recourse ≤8. This same claim appears as Thm 7.33 in [Accelerating Scientific Research with Gemini, 2602.03837](https://arxiv.org/abs/2602.03837). The stated argument asserts that a subspace of the old invariant space orthogonal to the update vector is itself an invariant space, which is not generally true. Below is a fully quantified counterexample, not just a criticism of that argument. The exact bound is false even with strictly separated kth labels and PSD additions. No assertion here about unrelated results in those papers. We previously gave a corrected deterministic insertion-stream relative algorithm reaching the papers' reported near-optimal total target [public 74401c723d93634fbf3b6977fded8bdde2d80700](https://github.com/Zer0codestuff/fast-matrix-multiplication/commit/74401c723d93634fbf3b6977fded8bdde2d80700), without relying on the exact stability claim. The present independent sharp local stability/instability theorem answers what can actually be guaranteed under a general perturbation, and quantifies the essential role of relative tolerance.

Fresh direct December 2026 arXiv/GitHub/2025–26 searches on these papers, covariance rank-one projector motion, low displacement spectral projectors and approximate PCA recourse found no same-scope theorem or correction. Classical rank-one secular equations, rank interlacing, Ritz/Ky Fan, low-displacement Cauchy/Sylvester approximations (e.g. Beckermann–Townsend, [1609.09494](https://arxiv.org/abs/1609.09494)), and the two-step band rounding argument in the earlier public PCA package are credited. The new ingredient is the threshold movement count, the *bounded side* of the PSD cross equation (even when the other side is unbounded) and a sharp all-parameter lower family. No claim of novelty for the ordinary secular equation itself.

## 1. Dimension-free, scale-banded cross estimate

Suppose X is a rectangular contraction, D_x,D_y are nonnegative diagonal and
\[
 D_xX+XD_y=E,\qquad \operatorname{rank}E\le r.
\]
Assume all x_i≤c and all y_j≥δc, where c>0 and 0<δ<1. There is no upper bound on y_j. Partition x_i into [0,δc] and successive disjoint dyadic intervals (2^a δc,2^{a+1}δc], truncating the last at c. There are at most 2+ceil(log_2(1/δ)) nonempty groups. On [0,δc] choose s=δc/2; on each other interval [l,2l] take s=3l/2. For the corresponding row block X_g, still a contraction, set
\[
 W=E_g(D_y+sI)^{-1}
 =X_g+(D_{x,g}-sI)X_g(D_y+sI)^{-1}.
\]
It has rank ≤r and operator norm ≤4/3 because the ratio ||D_{x,g}−sI||/min_j(y_j+s)≤1/3 on *every* group. The convergent exact Sylvester expansion
\[
 X_g=\sum_{h\ge0}(-1)^h(D_{x,g}-sI)^h W(D_y+sI)^{-h}
\]
therefore gives ||X_g||_F≤(4/3)√r Σ_h3^{-h}=2√r. No sign/coefficient assumption on E; complex included. A rectangular block may be empty (contribution zero). Summing squared row norms yields
\[
 \|X\|_F^2\le4r(2+\lceil\log_2(1/\delta)\rceil). \tag{1}
\]
By transposing/adjoining, the same result holds if the bounded side is y and the unbounded side x≥δc. This argument avoids any dependence on spectral diameter or minimal gap inside a head or tail. A band bounded *below* but unbounded above on both sides would not justify it.

For orthonormal eigenvector banks U,V of C,B with respective eigenvalues λ,μ, X=U*V is a contraction. The displacement (λ_i−μ_j)X_ij=(U*(C−B)V)_ij has rank ≤r, so (1) applies to any separated blocks with differences equal, up to sign, to x_i+y_j.

## 2. Construction and upper bound, including ties and zero eigenvalues

Let c=λ_k(B). First suppose c>0. Set δ=ε/4, H the spectral projector of B onto eigenvalues > (1+δ)c and J the projector onto eigenvalues ≥ (1−δ)c. Then H≤J, rank H≤k≤rank J. Any physical rank-k Q with H≤Q≤J obeys
\[
 L_B(Q)-T_k(B)\le 2\delta c\,h\le\frac{2\delta}{1-\delta}T_k(B)<\epsilon T_k(B),
\]
where h=Σ_{j>k}v_j*Qv_j is the included bottom mass. Indeed the equal missing head mass is supported at λ_j(B)≤(1+δ)c, included bottom mass at λ_j(B)≥(1−δ)c. This proof includes cutoff ties, and T=0 forces h=0.

Bound a=tr H(I−P) and b=tr P(I−J). For a, in the old tail bank (choose eigenbasis adapted to P in ties) throw away labels λ_i(C)>c. Rank-r minmax interlacing λ_{k+r}(C)≤λ_k(B)=c, whenever the index exists, excludes at most r such labels, hence their squared overlap mass ≤r. For the remaining old tail rows, x=c−λ_i∈[0,c]. New forced columns satisfy y=μ_j−c>δc. Apply (1). For b, throw away old head labels λ_i(C)<c: at most r by λ_{k−r}(C)≥c, or trivially k≤r. Remaining old head rows have x=λ_i−c≥0, new forbidden columns y=c−μ_j∈[δc,c] using B≥0. Apply the adjoint form of (1), partitioning the **new** bounded side, with the minor modification for [δc,2δc] that x≥0 suffices since the band center≥3δc/2. Explicitly y_j≥δc, so no near-zero first interval is needed. Thus
\[
 a,b\le r+4r(2+\lceil\log_2(1/\delta)\rceil). \tag{2}
\]
Notice that even if c changes by an arbitrarily large factor, the thrown-away count is only r; no perturbative Weyl norm bound is involved.

If c=0, set H=proj ran B and J=I. Then rank B<k or rank B=k with kth positive contradiction, so rankB<k; P contains range C if rankC<k. Otherwise rank(C)−k≤r because rank C≤rank B+r. It follows that rank((I−P)B)≤rank((I−P)C)+r≤2r, hence a≤2r and b=0. The output must fit B exactly, which H≤Q ensures. This includes rank-deficient C and zero B.

For completeness the actual band-rounding construction is as follows. Put h0=rank H. Pick any (k−h0)-dimensional subspace F⊂ran P∩ker H (dimension≥k−h0). Let P'=H+proj F. Then ||P'−P||²_F=2a. In J∩ker H choose any (k−h0)-dimensional subspace F' containing the image JF; this is possible since rank J≥k. Let Q=H+proj F'. For an orthonormal basis f_l of F, Q captures squared norm at least ||Jf_l||² from each f_l, since Jf_l lies in F'. Therefore ||P'−Q||²_F≤2 tr(proj F)(I−J)≤2b. The squared triangle bound gives
\[
 \|P-Q\|_F^2\le4(a+b).
\]
All ranks are literal, no fractional output. Deterministic tie handling by fixed coordinate scanning/orthogonalization is sufficient. Any pair of rank-k projectors also has squared distance ≤2min(k,d−k). Combining with (2) proves the stated estimate. If the two original rectangular data matrices differ by rank r, their Gram change can be written A_old*E+E*A_new. This has rank≤2r, proving the claimed transfer. A row insertion/deletion by padding a previously absent row is a rank-one Gram update directly.

## 3. Exact stability counterexample with bounded condition

Take m≥1, t_j=100^{1−j}, j=1,…,m, H_0=diag(t_1,…,t_m,−t_1,…,−t_m). Let a have the identical positive component sqrt(t_j)=10^{1−j} on the two coordinates of each pair. The old/new covariance are
\[
 C=2I+H_0,\qquad B=C+aa^*.
\]
These are rational real positive definite, C eigenvalues in [1,3], B eigenvalues in [1,3+2Σ_j t_j]⊂[1,6], hence both spectral condition numbers ≤6. On the active H_0+aa* the secular function is
\[
 f(z)=1+\sum_{i=1}^{m}\frac{2t_i z}{t_i^2-z^2}.
\]
It is strictly increasing between poles as the derivative of each original term t_i/(±t_i−z) is positive. For z=u t_j with 2≤u≤3, the absolute contribution of all i≠j is <1/10: for i<j it is at most 7t_j/t_i (since t_i≥100t_j), for i>j at most 2t_i/t_j; each geometric sum ≤1/99. The j term at 2t_j is −4/3 and at 3t_j is −3/4. Thus f(2t_j)<0<f(3t_j), giving a distinct positive eigenvalue z_j∈(2t_j,3t_j). There are exactly m positive and m negative eigenvalues: rank-one interlacing permits at most one extra positive and on [0,t_m) all summands nonnegative so no extra zero or positive root there; all λ at poles are ruled out because a_i≠0 and distinct H_0 eigenvalues (eigen-equation on that coordinate implies a*v=0, then v supported there and orthogonal to a is impossible). Alternatively the positive count follows by continuity along H_0+saa*, since det at zero never vanishes (a*H_0^{-1}a=0).

For the eigenvector proportional to (H_0−z_j I)^{-1}a, its original negative partner contributes squared norm t_j/(t_j+z_j)^2≥1/(16t_j). Its total squared unnormalized norm is <2/t_j: own two coordinates total ≤(1+1/9)/t_j; larger pairs sum ≤3Σ_{i<j}1/t_i≤3/(99t_j), smaller pairs ≤Σ_{i>j}t_i/t_j²≤1/(99t_j) (both denominators at least 1.99t_j). Each new top eigenvector therefore has mass ≥1/32 in the old tail. The two exact top-m projectors have literal squared distance
\[
 2\|(I-P_C)P_B\|_F^2\ge m/16. \tag{3}
\]
Both gaps are ≥2t_m (old exactly 2t_m, new smallest top z_m>2t_m and bottom z<0). This is not a tie-breaking artifact. In fact for m>128, (3) contradicts the stated universal 8. The construction permits arbitrary m and condition-number bound 6; exponentially fine spectral gaps are different from poor conditioning.

To implement with actual integer row data, multiply Gram matrices by L=100^{m−1}. The update sqrt(L)a is literal integer, and the old diagonal entries 2L±Lt_j are positive integers. Each such integer is a sum of four integer squares by Lagrange, so the exact old Gram is the sum of at most 8m integer one-coordinate row outer products. Appending exactly the single integer row gives B scaled by L, preserving relative costs, projectors and condition number. One can instead use the explicit decomposition L−Lt_j=99Σ_{h=m−j}^{m−2}100^h with 99=9²+4²+1²+1², plus L (and 2L+Lt_j is immediately a sum of three squares). No numerical reconstruction or arbitrary real input is necessary. A large row bound is allowed. The finite checker uses rational secular endpoint inequalities for every label up through m≥129 and tests actual integer Gram identities separately.

## 4. Matching lower for the relative law

For PSD covariance A with gap g=λ_k−λ_{k+1}>0 and exact top-k projector P_A, every (1+ε)-relative P satisfies
\[
 \frac g2\|P-P_A\|_F^2\le L_A(P)-T_k(A)\le\epsilon T_k(A). \tag{4}
\]
This follows by subtracting λ_{k+1} from all eigenvalues in the equal missed/included mass formula. In the block of §3, both tails ≤2m, both gaps ≥2t_m. Hence each relative endpoint's distance from its exact counterpart is at most sqrt(2εm/t_m). If ε≤t_m/1024, each distance ≤sqrt(m)/16 (since 2/1024<1/256). The triangle inequality and (3) give distance between arbitrary relative outputs ≥sqrt(m)/8, squared ≥m/64.

For all sizes, put s=min(k,d−k), u=min(r,s). If r=0 the bound is exactly zero; otherwise u≥1. For ε≤1/1024 pick
\[
 m=\min\{\lfloor s/u\rfloor,\,1+\lfloor\log_{100}(1/(1024\epsilon))\rfloor\}.
\]
Use u disjoint identical blocks of §3, append u rows, one supported in each block. Add k−um unchanged diagonal entries equal to 7, and d−k−um unchanged zero entries. Both matrices have exactly the desired top-rank cutoff and gap ≥2t_m (all active new eigenvalues <6); exact distances add, total tails ≤2um. Inequality (4) applies **globally**, including arbitrary non-block-diagonal, nonexact endpoint projectors. Thus distance²≥um/64. Here um=Ω(min{s,r log(2/ε)}) with absolute constants (floor of x≥1 is≥x/2, and the clipped logarithm is comparable up to an absolute factor, including 1/1024). This is an existence statement for rank-at-most-r positive additions, with literal square PSD covariances and integer row realizations by same scale.

For 1/1024<ε<1/2, the logarithm is bounded by an absolute constant; use u copies of C=diag(4,1), B=diag(4,16), rank-one update 15 on second axis. Unaffected high labels 17, zero padding as above. True tails u and 4u, gaps 3 and 12; by (4) each approximate endpoint has distance²≤(2ε/3)u≤u/3 from its respective exact one. The exact endpoints are orthogonal on active pairs with distance sqrt(2u), so arbitrary relative endpoints have distance at least (sqrt2−2/sqrt3) sqrt(u)>0. This gives Ω(u), the required bound. The update 15 is a sum of at most four integer squares, or a single real row sqrt(15), sufficient for the real PSD rank-r lower; if desired a rational single row use instead 16 added to 1 (giving 17, gap 13), and pad with 18. The latter preserves all stated inequalities and gives literal integer update 4.

Consequently the optimal single-transition law is complete for arbitrary rank, accuracy and dimensions. It is an essential correction to exact-subspace stability, and the low-rank update scope covers insertions/deletions and matrix modifications. It does NOT assert the same asymptotic worst-case per-update bound for an online sequence starting from arbitrary approximate past choices, nor does the pairwise lower imply a total-stream lower by adding squared distances across long intervals. The separate public insertion stream theorem provides actual cumulative recourse guarantees.

## 5. Exact controls

The checker evaluates secular signs, explicit root-free norm envelopes and Gram realization, physical cross-block displacement on different real and Gaussian-rational orthonormal bases, exact geometric truncated Sylvester identities including the bounded-side swap, actual band construction and relative endpoint gaps, and finite all-parameter floor/margin controls. It does not infer asymptotic conclusions from numerical pictures. Use bash replay.sh with Python 3 and SymPy (PYTHON override allowed); all rational identities are exact.
