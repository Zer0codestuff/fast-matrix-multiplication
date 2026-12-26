# Complete high-confidence additive trace estimation in every Schatten norm from nuclear to Frobenius

December 26, 2026. **Exact-real theorem.** Let $1\le p\le2$, $n\ge1$, $0<e<1/2$, $0<\eta\le1/10$, and $L=\log(1/\eta)$. For every fixed unknown real square matrix $A$, require $|t-\operatorname{tr}A|\le e\Vert A\Vert_{S_p}$ with probability at least $1-\eta$. The optimal CAPPED worst-case query budget is
$$
 \Theta_p\left(\min\{n,(\sqrt L/e)^p+L/\log(2+eL^{1/p})\}\right). \tag{T}
$$
The upper uses fully pre-issued vectors if both $A$ and $A^T$ queries are admitted; for forward-only queries it uses one adaptive range-projection phase. On arbitrary symmetric matrices the pre-issued upper is forward-only. The lower holds for arbitrary measurable adaptive two-sided queries and uncharged exact computation, already on real symmetric inputs. For PSD $p=1$ the [PSD theorem](../psd/README.md) additionally gives forward-only NONADAPTIVE upper. No general nonsymmetric forward-only nonadaptive sharp claim, finite-word or hardware claim.

**Prior gate:** [Woodruff–Zhang–Zhang, Optimal Query Complexities for Dynamic Trace Estimation, NeurIPS2022, arXiv:2209.15219](https://arxiv.org/pdf/2209.15219), introduction Question 1, §4 Thm4.2 and Appendix B.1, already proves the real adaptive lower for the first term in its relevant small-error regime and the upper $O((\sqrt L/e)^p+L)$; explicitly discusses the unresolved additive log-confidence cost. [Jiang–Pham–Woodruff–Zhang, NeurIPS2021, arXiv:2111.00664](https://arxiv.org/pdf/2111.00664) proves the older PSD bound and nonadaptive high-confidence lower with a logarithmic loss. The [PSD theorem](../psd/README.md) establishes its sharp frontier with an ordered Wishart bound and an adaptive hidden-block likelihood, reused here as independently audited lemmas. We give an actual general signed/nonsymmetric upper, not an inaccessible spectral truncation, plus the full lower for arbitrary $p$. Fresh Dec26 arXiv/GitHub/2025–26 searches found no equal-scope general static confidence frontier. The real-RAM and finite-bit lower bounds in the 2022 comparator are distinct; this is exclusively an exact-real query result. The ordinary two-sided one-pass regression used below is specifically [Tropp–Yurtsever–Udell–Cevher, arXiv:1609.00048, Algorithm 3, equation (4.3)](https://arxiv.org/pdf/1609.00048); [Epperly–Tropp–Webber, XTrace, arXiv:2301.07825v2](https://arxiv.org/html/2301.07825v2) gives the related exchangeable variance analysis, not the sharp high-confidence frontier. See [the distinct nonadaptive forward-only restriction](../forward-only/README.md). The standard Gaussian product and concentration bounds are credited to Halko–Martinsson–Tropp arXiv:0909.4061 §§9–10 and standard Gaussian Lipschitz concentration; the group residual exact identity is the classical generalized Nyström/one-pass sketch regression (HMT §5.5, §11). We do not claim those sketch constructions themselves are novel.

## 1. Rare-event two-norm range approximation

Use integer $q=4r\ge4$. For an $r\times s$ standard Gaussian $G$ with $s\ge4r$, write ascending eigenvalues $\lambda_i$ of $GG^T$. The proof of the PSD companion §1 works verbatim with width $s$ instead of $q$: its density ratio exponent is $E_k=k(s-r+k)/2\ge3sk/8$, exact upper log-width coefficient $-E_k-k/2$, and the $O(sk)$ Stirling remainder follows from cancellation of at most $4k$ terms. Thus $\Pr(\lambda_k\le as)\le(Ca)^{csk}$ for absolute sufficiently small $a$. Split $G^\dagger=J_g+J_b$ at $\lambda_i\ge a_0 s$, where $Ca_0\le1/2$. Good operator norm is $\le C/\sqrt s$. For $u\ge1$ use thresholds $a_k=\min(a_0,k^2/u)$; absent all small-eigenvalue events, every bad eigenvalue satisfies $\lambda_k\ge sk^2/u$. Summing inverse eigenvalues yields
$$
 \|J_b\|_F\le C\sqrt{u/s},\qquad
 \Pr(\text{failure})\le C\exp[-cs\log(2+u)]. \tag{1}
$$
For the union bound, below $k=u^{1/4}$ the threshold is at most $u^{-1/2}$; above it $k\log(1/(Ca_k))\ge k\log2$. This gives the stated logarithmic exponent, absorbing the factor $r$; bounded $u$ is immediate. The zero-row case is exact. This Frobenius inverse-tail version, unlike a bound on the smallest singular value multiplied by $\sqrt r$, loses no baseline square-root factor.

Let $T=\Vert A\Vert_{S_p}$, nonzero. Draw a standard Gaussian $n\times q$ bank $\Omega$. Let $Q$ have orthonormal columns spanning $A\Omega$, and $E_0=(I-QQ^T)A$. Rank $\le r$ gives $E_0=0$ almost surely. Otherwise use a fixed singular coordinate basis $A=U\operatorname{diag}(\Sigma_1,\Sigma_2)V^T$ with top $r$ positive singular values, and the split Gaussian bank $V^T\Omega=(G;\Omega_2)$. In left singular coordinates the range contains $[\Sigma_1;\Sigma_2\Omega_2G^\dagger]$. Hence for either norm $\Vert\cdot\Vert_*$ equal to Frobenius or operator,
$$
 \|E_0\|_*\le \|\Sigma_2\|_*+\|M_1G^\dagger\|_*,\quad M_1=\Sigma_2\Omega_2.
$$
Indeed subtract the trial matrix with range columns just specified and coefficient $[I,0]$, then contract by the orthogonal residual projector. The tail satisfies $\Vert\Sigma_2\Vert\le T/r^{1/p}$ and $\Vert\Sigma_2\Vert_F\le T r^{1/2-1/p}$, the latter by $\sum_{i>r}\sigma_i^2\le\sigma_{r+1}^{2-p} T^p$. Gaussian operator product mean $C(\Vert\Sigma_2\Vert_F+\sqrt q\Vert\Sigma_2\Vert)$, Frobenius mean $\le\sqrt q\Vert\Sigma_2\Vert_F$, and Lipschitz constant $\Vert\Sigma_2\Vert$ for both norms give, for every $u\ge1$,
$$
 \|M_1\|\le CTu^{1/4}q^{1/2-1/p},\quad
 \|M_1\|_F\le CT(q^{1-1/p}+\sqrt u\,q^{1/2-1/p})
$$
with exceptional probability $Ce^{-cq\log(2+u)}$ (deviations $C\sqrt q\,u^{1/4}\Vert\Sigma_2\Vert$ and $C\sqrt{qu}\Vert\Sigma_2\Vert$, respectively). Multiply good $J_g$ by its operator norm, and bound the bad product by $\Vert M_1\Vert\Vert J_b\Vert_F\le CTu^{3/4}q^{-1/p}$ using (1). We have uniformly
$$
 \Pr(\|E_0\|>CTu q^{-1/p}\ \text{OR}\ \|E_0\|_F>CT(q^{1/2-1/p}+u q^{-1/p}))
 \le Ce^{-cq\log(2+u)}. \tag{2}
$$
All banks are actual finite maps on exact-real matrices; no unknown norm T is needed to choose the sketch.

## 2. A fully pre-issued actual nonsymmetric estimator

Independently draw $\Psi$ of width $4q$ and $q$ final standard Gaussian vectors $g_i$ up front. Obtain $A\Omega, A^T\Psi, Ag_i$. For actual $Q$ as above with $k\le q$ columns let $H=\Psi^TQ$. Conditional on $\Omega$, $H$ is standard $(4q)\times k$ Gaussian and full column rank almost surely. Define the actual reconstructible matrix and residual
$$
 \widehat A=QH^\dagger\Psi^T A,\qquad E=A-\widehat A=E_0-QH^\dagger\Psi^TE_0. \tag{3}
$$
The identity uses $H^\dagger H=I$. Zero range rank gives $E_0=A$ with the same bound almost surely. T=0 is exact. To obtain the SAME residual tail as (2), use the intermediate test parameter $v=\sqrt u\ge1$ in (2) and (1) for $H^T$. Conditional on $E_0$ satisfying (2) at $v$, the independent Gaussian product $M_2=\Psi^TE_0$ has operator mean $C(\Vert E_0\Vert_F+\sqrt{4q}\Vert E_0\Vert)$ and Frobenius mean $\le\sqrt{4q}\Vert E_0\Vert_F$. Both Lipschitz constants at most $\Vert E_0\Vert$. Deviations $C\sqrt{qv}\Vert E_0\Vert$ bound both simultaneously by
$$
 \|M_2\|\le CTv^{3/2}q^{1/2-1/p},\quad
 \|M_2\|_F\le CT(q^{1-1/p}+v^{3/2}q^{1/2-1/p}) .
$$
Failure at most $Ce^{-cqv}$. These probability bounds and the (1) event for $H^\dagger$ are combined by a union bound, not by an unnecessary independence assumption. Good part of $H^\dagger$ costs inverse operator $C/\sqrt q$; bad part inverse Frobenius $C\sqrt{v/q}$ costs at most $CTv^2q^{-1/p}=CTu q^{-1/p}$ in Frobenius. Contractivity of Q and sum in (3) give (2) for $E$ (adjust constants) since $\log(2+\sqrt u)\ge\tfrac12\log(2+u)$.

Return the computable trace
$$
 t=\operatorname{tr}(H^\dagger\Psi^TAQ)+(1/q)\sum_i[g_i^TAg_i-g_i^T\widehat A g_i].
$$
Every term uses only pre-issued queries. For a forward-only ADAPTIVE upper, instead query $AQ$ after observing $A\Omega$, choose $\widehat A=QQ^TA$, and use $\operatorname{tr}(Q^TAQ)$ plus the same correction using $QQ^TAg_i$. This has residual $E_0$ without the regression step. Both versions use at most $6q$ queries. On symmetric inputs $A^T\Psi=A\Psi$ entails no transpose oracle.

Conditional on both initial banks, the final sample average is the centered Gaussian quadratic estimator of $E$. Use its symmetric part, whose norms are at most the corresponding norms of $E$, and the chi-square mgf: failure is at most $2\exp[-c\min(e^2T^2q/\Vert E\Vert_F^2,eTq/\Vert E\Vert)]$. Exact zero residual causes no failure. Put $D=\min(e^2 q^{2/p-1},\log(2+e q^{1/p}))$. If $D\le1$, then $D=e^2 q^{2/p-1}$ (if the logarithm is below one, then $e q^{1/p}<0.719$ and the variance term is smaller). Use (2) at $u=1$; the conditional exponent at least $c e^2 q^{2/p}=cqD$, since $e q^{1+1/p}\ge e^2 q^{2/p}$. If $D\ge1$, choose $u=e q^{1/p}/D\ge q^{1-1/p}/e>2$. Then the conditional exponent is at least
$$
 cq\min\{(q^{1-2/p}/e^2+1/D^2)^{-1},D\}\ge c' qD .
$$
Also $\log(2+u)\ge c\log(2+e q^{1/p})\ge cD$ by $D\le\log(2+e q^{1/p})$. Thus failure $Ce^{-c\min(e^2 q^{2/p},q\log(2+e q^{1/p}))}$ in all regimes. Taking $q$ a sufficiently large multiple of the sum in (T) suffices: for $x=eL^{1/p}$, $q\ge L/\log(2+x)$ gives $\log(2+e q^{1/p})\ge c\log(2+x)$ by the elementary $\log(2+x/(\log(2+x))^{1/p})\ge c\log(2+x)$. If this width is comparable to n, use exact coordinate reconstruction; all constants are uniform on the stated p interval if desired.

## 3. Complete adaptive lower, all p

Restrict all hard instances to symmetric d-by-d active blocks, with known zero padding to n. Fix the algorithm seed. Orthogonalize queries and grant redundant answers for free; fewer than d/8 independent queries leave m>=7d/8 free dimensions. The Gaussian innovations/hidden-block likelihood lemma is exactly PSD companion §§4–5: for normalized GOE W (offdiag variance 1/d, diag 2/d), given the actual transcript the unexposed complementary block is independent GOE with matching variance; its trace $Z\sim N(0,2m/d)$ is independent of its traceless part. The observable exposed symmetric block has norm <=32 except probability .01, since the total original GOE norm <=16 except .01 and exposure removes a principal block. Conditional traceless residual norm <=32 has probability >=.99 by the same Gaussian bound. These probability bounds do not condition the input law on being norm-bounded.

**Variance term.** Use actual A=W, no deterministic public shift is necessary for additive signed error. Conditionally consider two trace intervals $Z\in\pm[h,h+1]$ with $h=150e d^{1/p}+1/4$. On the good exposed+traceless norm event both actual matrices satisfy
$$
 \|A\|_{S_p}\le64d^{1/p}+|Z|m^{1/p-1}\le64d^{1/p}+h+1.
$$
The scalar trace change is added to the same exposed trace; the acceptance intervals around the two ranges are disjoint because $h>e(64d^{1/p}+h+1)$ for $e<1/2$, $d\ge1$. Thus conditional failure at least $c\exp[-C(1+e^2 d^{2/p})]$, using the Gaussian density on either interval and independent traceless-block event. For bounded L choose the dimension constant so $ed^{1/p}\le.001$; each such interval has probability above .15. Averaging, picking $d$ a sufficiently small constant multiple of $\min(n,(\sqrt L/e)^p)$ and applying the no-query floor for bounded integer dimensions proves the first term. The floor uses two scalar multiples of the same coordinate projector with disjoint error intervals. For larger L the exponential comparison with $\eta=e^{-L}$ is strict by choice of constants. This extends/also recovers 2209.15219 Thm4.2 (in its regime).

**Very high confidence.** Use directly the adaptive actual-transcript likelihood from audited PSD companion §5 (same hidden-complement enrichment), with normalized null $A_0=\sigma(17I+W)$, uniform independent unit u, $\sigma=\min(1,(264 e d^{1/p})^{-1})$. On null event $\Vert W\Vert\le16$, $\Vert Pu\Vert\le a\sigma$ for $a=1/16$, P the algorithm query span and R=I-P, probability at least $c(c\sigma)^j$ for j<=d/8 queries, since the null transcript, seed and full W are independent of u. Set $\Delta=uu^T-Ruu^TR$, $W'=W-\Delta/\sigma$. The alternative actual planted distribution $A_1=\sigma(17I+W')+uu^T$ now shares the same transcript (and estimator) in the exact enriched coordinates, and equals $A_0+Ruu^TR$ pointwise under this change. Its likelihood against the reference law is at least $\exp(-Cd)$ on this event, because $\Vert\Delta\Vert_*,\Vert\Delta\Vert_F\le3a\sigma$ (nuclear norm here), and the exposed Gaussian likelihood is exactly $\exp(d\langle W,\Delta\rangle/(2\sigma)-d\Vert\Delta\Vert_F^2/(4\sigma^2))$. The unexposed noise coordinates have ratio one, so this applies to actual full-matrix trace failures. As both actual matrices are SPD, $\Vert A_0\Vert_{S_p}\le33\sigma d^{1/p}$ and $\Vert A_1\Vert_{S_p}\le\Vert A_0\Vert_{S_p}+g$, where trace gap $g=\Vert Ru\Vert^2\ge1-a^2$. The tolerance intervals are disjoint: $(1-e)g>2e\Vert A_0\Vert_{S_p}$ since LHS >=.498 and RHS <=.25. For the same output at least one failure follows; if null failure is at most eta, planted failure probability at least $e^{-Cd}(c(c\sigma)^j-\eta)$. All probabilities refer to actual unconditioned fixed-input laws averaged over seeds. Take d a sufficiently small constant multiple of $\min(n,L/\log(2+eL^{1/p}))$. Then $d\le L$ and $d\log(2+ed^{1/p})\le cL$, and this planted failure exceeds eta once L exceeds a constant. Smaller dimensions use the no-query floor. The two lower costs combine by maximum within factor two, also after dimension saturation. No static norm certificate, finite-bit or dynamic confidence theorem is implied.

## 4. Exact regression and algebraic checks

The separate deterministic checker uses rational matrices to exercise the actual generalized regression map, adaptive one-sided projector trace and correction, tail-scale algebra at rational test points, and disjoint tolerance/gap guards. It checks identities, not Gaussian concentration numerically. The probabilistic bounds are proved in §§1–3; the main PSD companion separately checks actual Wishart normalization factors and adaptive hidden-matrix likelihood identities.
