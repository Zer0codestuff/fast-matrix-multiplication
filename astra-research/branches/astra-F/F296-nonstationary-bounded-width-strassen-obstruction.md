# F296 — Any fixed-width, even time-dependent, orientation schedule misses the true D791 Strassen rate

**Main result.** For the same exact seven-product Strassen seed and actual Frobenius coefficient table of F295, every fixed-width orientation controller has a larger worst-word growth rate than the optimum \(m\). **The transitions and orientations may now vary arbitrarily with depth**; they need not be stationary, periodic, computable, or even drawn from a bounded collection of whole controllers. Only the number \(q\) of distinguishable states at each level is bounded. The gap is uniform over all such depth sequences and initial states at fixed \(q\). In contrast F293/F295 attain \(C m^L\) at all depths using one deterministic tree of unbounded state width. These are fixed-seed coefficient results, not new rank or base bounds.

A width-\(q\) controller at level \(i\) gives each state an orientation \(g_{i,s}\) and each of its \(r\) products a deterministic next state \(f_i(s,t)\), not depending on the input or on the output word. We may pad smaller layers with unused states. A list of width-\(q\) abstract states need not have the same meaning between levels. Thus the theorem also rules out every orientation tree whose fixed number of layer-specific state types determines its children types and orientations.

## 1. Normalized transfers contract at a non-Archimedean place

More generally take a positive algebraic table \(b\) on \(d\) output labels with mean \(m>0\). Write \(a=b/m\), in a fixed number field \(\mathbb K\) of degree \(n\), and assume there is a fixed embedding in \(\overline{\mathbb Q}_p\) such that **every** normalized atom has \(v_p(a[x,t])\ge1\), including zero with infinite valuation. The level-\(i\), letter-\(x\) matrix is
\[
 A_{i,x}[s,s']=\sum_{t:f_i(s,t)=s'}a[g_{i,s}^{-1}x,t] .
\]
Then \(\frac1d\sum_x A_{i,x}\) is row-stochastic at every level, and all entries of \(A_{i,x}\) have \(v_p\ge1\). For any finite window beginning just before level \(i=1\), and word \(w=x_1\cdots x_\ell\) in that window, put
\[
 v_w=A_{1,x_1}\cdots A_{\ell,x_\ell}{\bf1},\qquad v_{\varnothing}={\bf1}.
\]
Every coordinate has valuation at least \(\ell\). Starting a window in a probability row vector \(\sigma\), its normalized word mass is \(\sigma v_w\); the probability of \(w\) in the induced possibly time-inhomogeneous hidden Markov process is \(d^{-\ell}\sigma v_w\). This law is valid for any real probability \(\sigma\); its denominators or valuations are not assumed bounded. F295 gives \(v_2(b)\ge-4\), \(v_2(m)=-5\) for the actual D791 seed, so the assumption holds with \(p=2\).

**Qualitative argument.** If there were exactly uniform windows of arbitrarily long lengths with arbitrary initial probability vectors, compactness of the simplex and of the depth-wise finite choices of layer descriptions would give one infinite depth sequence and a real \(\sigma\) with \(\sigma v_w=1\) for every finite word \(w\). The vectors \(v_w\) lie in \(\mathbb K^q\), so a finite span basis allows replacement of this real \(\sigma\) by an algebraic solution: solve the independent basis equations over \(\mathbb K\), and agreement on the span follows from the real solution. This algebraic vector has bounded local denominator depth and cannot evaluate to 1 vectors of valuation tending to infinity. Thus a finite window already has a uniformity obstruction against arbitrary initial real distributions. The following exact argument quantifies it.

## 2. Cramer rank-growth bound on the window length

Fix a positive integer \(D\) with all \(Da[x,t]\) algebraic integers. Fix an integer \(H\ge 2,D\) so every conjugate of each \(D A_{i,x}\) has absolute maximum row-sum norm \(\le H\), uniformly over all layer choices; for example bound the sum of absolute conjugate atoms at each row independently of their routing. Then \(D^\ell v_w\) is entrywise algebraic integral and every conjugate's maximum coordinate magnitude is \(\le H^\ell\). Define integers
\[
 T_0=0,\qquad
 T_{j+1}=1+n\big(\lceil\log_2(q!)\rceil+qT_j\lceil\log_2 H\rceil\big),\qquad K_q=T_q .
\]
Using \(n\) or any integer upper bound for the field degree is valid. These are finite but conservative lengths.

For a proposed window of length \(K_q\), let \(V_\tau=\operatorname{span}_{\mathbb K}\{v_w:|w|\le\tau\}\). It starts at rank one and never exceeds \(q\). So for some \(j<q\), \(V_\tau=V_L\) at \(\tau=T_j,L=T_{j+1}\). Choose a basis \(v_{w_1},\ldots,v_{w_s}\) of \(V_\tau\) with lengths \(\ell_i\le\tau\) and \(s\) pivot coordinates. Let \(\Delta\ne0\) be the determinant of their pivot entries after scaling row \(i\) by \(D^{\ell_i}\), hence an algebraic integer. Every conjugate has absolute value \(\le s!H^{s\tau}\). Therefore
\[
 v_p(\Delta)\le\log_p|N_{\mathbb K/\mathbb Q}(\Delta)|
 \le n\log_2(s!H^{s\tau}).
\]
The first inequality holds because the norm is the product over all \(p\)-adic embeddings, with all summands of its valuation nonnegative. Let \(\lambda\) supported on the pivot coordinates evaluate each chosen **unscaled** \(v_{w_i}\) to one. Solve the integer-scaled equations with right-hand entries \(D^{\ell_i}\). Its entries have valuations \(\ge-v_p(\Delta)\) by Cramer. For **any** \(w\) of length \(L\), \(v_p(\lambda v_w)>0\) by choice of \(L\). Thus \(\lambda v_w\ne1\). But \(v_w\in V_\tau\), so any exact uniform initial \(\sigma\) would agree with \(\lambda\) on \(v_w\). Contradiction.

## 3. Quantitative defect, uniformly over all starting laws

Write \(v_w=\sum_i c_i v_{w_i}\) for the selected word of length \(L\). If \(\Delta_i(w)\) replaces pivot row \(i\) by the corresponding row of \(D^L v_w\), then
\[
 c_i=D^{\ell_i-L}\Delta_i(w)/\Delta,\qquad
 1-\sum_i c_i=\frac{E}{D^L\Delta},\qquad
 E=D^L\Delta-\sum_iD^{\ell_i}\Delta_i(w).
\]
The algebraic integer \(E\ne0\) since \(1-\sum_i c_i=1-\lambda v_w\ne0\). Each conjugate of \(E\), as well as the sum of absolute real denominator terms \(D^L|\Delta|+\sum_iD^{\ell_i}|\Delta_i(w)|\), is at most \((s+1)s! H^{s\tau+L}\), by the determinant expansion termwise. Uniformly set \(G_q=(q+1)q! H^{(q+1)K_q}\). Using the nonzero integer norm of \(E\) gives \(|E|\ge G_q^{-(n-1)}\); hence
\[
 \frac{|1-\sum_i c_i|}{1+\sum_i|c_i|}\ge G_q^{-n}.
\]
For **any** real probability row vector \(\sigma\), among \(w,w_1,\ldots,w_s\) there must consequently be one normalized word mass differing from 1 by \(\ge G_q^{-n}\), since \(\sigma v_w=\sum_i c_i\sigma v_{w_i}\). The corresponding probability discrepancy is at least \(d^{-K_q}G_q^{-n}\) in that marginal of the full \(K_q\)-word distribution. Total variation of the full law from uniform is at least half that much, and Pinsker gives a uniform relative entropy deficit
\[
 D(P_{K_q}\Vert U^{\otimes K_q})\ \ge\
 \epsilon_q=\tfrac12\,d^{-2K_q}G_q^{-2n}>0.
\]
No premise concerned the true state distribution at the start of this window. For an arbitrary long depth sequence, break its emitted output into consecutive length-\(K_q\) windows. Each unconditional window distribution starts with some probability vector and has that deficit; subadditivity across windows yields \(L\log d-H(P_L)\ge\lfloor L/K_q\rfloor\epsilon_q\). The worst normalized weight is \(d^L\max_w P_L(w)\ge\exp(\lfloor L/K_q\rfloor\epsilon_q)\). Thus the **original** rate from any starting state satisfies
\[
 \liminf_{L\to\infty}W_L^{1/L}\ \ge\ m\exp(\epsilon_q/K_q)>m.
\]
This handles nonstationary layered choices directly; no fixed class, stationary state distribution, or periodicity argument is used. Nor does it prohibit a schedule with width increasing slowly in \(L\), or claim the explicit gap sharp.

## 4. Explicit constants and scope for D791

The F295 replay gives \(J=8256184349257115392\), with all \(Jb[x,t]\) and \(Jm\) algebraic integers, \(m<5\), and \(\max_x\sum_t b[x,t]<23\). In the three-radical expression for \(m\), let \(m_\nu\) denote all eight independent choices of signs for the three positive real square roots (each root evaluated with the same sign wherever it recurs). All \(m_\nu\) are nonzero, verified by real square-root intervals; each \(Jm_\nu\) is integral and has modulus \(<5J\). Their product is a nonzero rational integer (invariant under all actually permitted sign automorphisms, or expand in the formal sign-symmetric ring). Take \(D=|\prod_\nu Jm_\nu|\). Then \(Da[x,t]\) is integral, because its conjugate is, up to sign, \(Jb^\iota[x,t]\) times the seven other \(Jm_\nu\) values. One can take \(H=23J(5J)^7\) and \(n=8\) in `2–3. The lower is mainly structural; the explicit positive gap is small and not intended for estimating performance at a practical \(q\).

The attached replay reconstructs the eight sign product exactly, bounds the row-sum norm uniformly over embeddings, and tests the variable-layer pivot/Cramer identity on small genuinely changing transfer tables. F295 already checks true v₂ values and exact two-level Brent for the same Strassen seed. The new mechanism is nonstationary finite-width rank growth, not another application of a stationary asymptotic or a new numerical base. It also rules out width bounded by \(q\) **only for each candidate depth-\(L\) tree separately**: the window bound is finite and uniform and hence requires no compatibility between such trees. No publication.
