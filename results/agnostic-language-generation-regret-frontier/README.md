# Finite-Littlestone agnostic language generation: sharp universal time power and high-dimension minimax rate

## Results and exact scope

We use the deterministic generator game of Li, Raman and Tewari, *No-Regret Language Generation*, [arXiv:2610.23641v1](https://arxiv.org/pdf/2610.23641v1), October 2026, Definitions 2.3–2.4 and Theorem 4.1. On a countable universe \(X\), every language \(h\) has infinite positive support (UUS). At round \(i\), the generator emits \(a_i\) not previously demonstrated; the adversary then emits \(b_i\) not previously demonstrated. The \(a_i\)'s need not be distinct and \(b_i=a_i\) is legal. The signed regret against \(h\) is \(\sum_i[h(b_i)-h(a_i)]\). Denote its minimax value by \(S_T(H)\), their \(SMF_T(H)\). Write \(M_T(H)\) for their realizable mistake minimax, restricting the demonstrations to a single language.

**Theorem.** There is an absolute constant \(C\) such that, for every UUS class with finite Littlestone dimension \(d\), \(S_T(H)\le C\min\{T,\sqrt{dT}\}\). One deterministic anytime generator attains this bound simultaneously at every time. For \(d=0\) the value is zero.

1. For each fixed integer \(r\ge2\) there is one countable UUS class of dimension at most \(2r+2\) with \(S_T(H)\ge c_r T^{(r-1)/(2r)}\) for all sufficiently large \(T\). The same class has \(M_T(H)=O_r(\log(2+T))\), by the realizable theorem of Li–Raman–Tewari. Thus a polynomial agnostic–realizable separation already occurs at bounded finite Littlestone dimension (e.g. at most six). In particular
\[
\inf\{\alpha\ge0:\ \forall H\text{ of finite Ldim and UUS},\
S_T(H)=O_H(T^\alpha)\}=\tfrac12.
\]
The lower-bound classes have an explicit point set and incidence rule; they are not horizon-dependent.
2. More generally, for every fixed \(r\ge2,k\ge1\) there is a single countable UUS class of dimension at most \(k(2r+1)+2\) with
\[
 S_T(H)\ge c_r k(T/k)^{(r-1)/(2r)}
\]
for \(T/k\) sufficiently large depending only on \(r\).
3. There are absolute constants \(c,C_0,T_0>0\) such that for integers \(T\ge T_0,\ d\ge C_0\log(2+T)\), a finite UUS class of dimension at most \(d\) has \(S_T(H)\ge c\min(T,\sqrt{dT})\). Thus the full two-parameter minimax is constant-factor sharp throughout this regime. For each fixed \(d\) a disjoint countable union (budgeting one dimension for the union) can realize these guaranteed horizons in the same class.

This does **not** assert the exact worst-case power for each individual fixed \(d\), nor a computationally efficient generator, real-model benchmark, or language-model quality/speed gain. It concerns a mathematical online language-generation protocol. The new lower argument transfers signed discrepancy, which cannot simply be forced by an online-prediction adversary: generated examples can repeat freely, and every demonstrated point is permanently removed from the legal action set. Private infinite tails ensure UUS without supplying the generator a common safe output. The adversary below accounts for every such escape.

## 1. Log-free upper, including deterministic output and anytime

Let \(K\) be the closure of \(H\) in \(\{0,1\}^X\), with the product topology. It is compact, and every finite trace of \(K\) is a trace of \(H\). Thus \(K\) has the same Littlestone dimension, since a finite shattered tree uses only finitely many query points. Closure need not preserve UUS; we only use \(K\) for the minimax relaxation, not the available outputs.

Let \(\mathcal F=\{f_{a,b}:f_{a,b}(h)=h(b)-h(a),\ a,b\in X\}\), including the zero function. All its functions are continuous on \(K\) and bounded by one in absolute value. For continuous \(u\) define
\[
R_s(u)=\sup_{\mathbf f,\mathbf f'}\mathbb E_\epsilon\sup_{h\in K}
\left(u(h)+\sum_{j=1}^s\epsilon_j(f_j(\epsilon_{<j})(h)-f'_j(\epsilon_{<j})(h))\right),
\quad R_0(u)=\sup_h u(h).
\]
Here the supremum is over two full binary trees of depth \(s\) with nodes from \(\mathcal F\); \(\epsilon_j\) are independent uniform signs. This functional is convex, monotone pointwise and translates by additive constants.

The following elementary minimax inequality holds:
\[
\inf_{p\in\mathcal P(K)}\sup_{f\in\mathcal F}
   [ R_{s-1}(u+f)-p f]\le R_s(u),\qquad pf=\int_K f\,dp.
\]
To see it, exchange the infimum and the supremum over finite-support probability laws \(\mu\) on \(\mathcal F\), using the compact convex space of probability measures and Sion's minimax theorem (equivalently, finite-family minimax followed by compactness). For any such \(\mu\),
\[
\begin{aligned}
 \inf_p \mathbb E_f[R_{s-1}(u+f)-p f]
 &=\mathbb E_fR_{s-1}(u+f)-\sup_h\mathbb E_f f(h)\\
 &\le\mathbb E_fR_{s-1}(u+f-\mathbb E_{f'}f')\\
 &\le\mathbb E_{f,f'}R_{s-1}(u+f-f')\\
 &=\tfrac12\mathbb E_{f,f'}[R_{s-1}(u+f-f')+R_{s-1}(u-f+f')]\\
 &\le R_s(u).
\end{aligned}
\]
The second inequality is Jensen's inequality for a finite mixture. The last inequality follows by fixing the pair at the root and attaching approximately optimal separate descendant trees to the two signs. Compactness gives a minimizing \(p\); alternatively approximate it at a summable cost.

At each round with \(s\) rounds left, let \(u\) be the accumulated signed reward function. Choose \(p\) by this inequality. Emit an actual unseen \(a\) whose \(p[h(a)]\) is within \(1/T\) of the supremum over unseen points (the first such point in a fixed enumeration suffices, with a strict tolerance). The adversary's legal \(b\) belongs to that very same set. Hence \(p f_{a,b}\le1/T\) for every adversarial response. Apply the inequality:
\[
 R_{s-1}(u+f_{a,b})\le R_s(u)+1/T.
\]
Iterating to \(R_0\) shows worst-case regret at most \(R_T(0)+1\). This is a deterministic actual action despite the use of measures to find it.

For a fixed pair of reward trees, expand each difference \(f_j-f'_j\) into four binary evaluations with coefficients \(+1\) or \(-1\). The supremum of a sum is bounded by the sum of the suprema. A negative fixed sign coefficient can be eliminated by flipping that Rademacher sequence and relabeling the predictable query tree. Each of the four resulting expectations is bounded by the unnormalized sequential Rademacher complexity of \(K\). The sharp binary Littlestone bound of Alon–Ben-Eliezer–Dagan–Moran–Naor–Yogev, *Adversarial Laws of Large Numbers and Optimal Regret in Online Classification*, [arXiv:2101.09054](https://arxiv.org/pdf/2101.09054), Lemma 6.4 and the argument in §12.2, gives at most \(C_1\sqrt{dT}\) for each term. Thus \(R_T(0)\le4C_1\sqrt{dT}\). Taking the trivial \(T\) bound gives the stated result for \(d\ge1\); for \(d=0\) all hypotheses agree everywhere, so always emit an unseen positive point.

For anytime use consecutive epochs of lengths \(1,2,4,\dots\), with the same global rule excluding all previously demonstrated points. The relaxation is independent of which points have already been excluded. For incomplete epochs, the bound for their full length still holds: \(R_s(u)\ge\sup_h u(h)\) using zero reward differences. Completed and partial epoch bounds sum geometrically to \(O(\sqrt{dT})\) and the trivial \(T\) cap continues to hold.

## 2. A projective discrepancy gadget at bounded dimension

Fix \(r\ge2\) and a prime power \(q\). In projective space over \(\mathbb F_q\) of projective dimension \(r\), there are
\[
 N=1+q+\cdots+q^r
\]
points and the same number of hyperplanes. Let \(F\) have rows indexed by hyperplanes and columns by points, with entries indicating incidence. A point lies in \(1+\cdots+q^{r-1}\) hyperplanes; two distinct points lie together in \(1+\cdots+q^{r-2}\). These counts follow by choosing a nonzero annihilating functional, modulo scalar, on the quotient by the corresponding one- or two-dimensional vector span. Consequently
\[
 F^{\mathsf T}F=q^{r-1}I+\lambda J,\qquad
 \lambda=\sum_{i=0}^{r-2}q^i.
\]
Every integer vector \(z\) therefore satisfies \(\max_L|(Fz)_L|\ge q^{(r-1)/2}\|z\|_2/\sqrt N\).

On these core points use the \(2N\) languages consisting of each hyperplane and its complement. Give each language its own disjoint countably infinite private tail (all other languages label it zero). Extend all languages by zero outside this block. Each has infinite support.

For the family with a fixed sign, realizable online classification is possible with at most \(r\) mistakes. Maintain the span of points known incident to the true hyperplane; predict non-incidence on points outside the current span and incidence on those inside (translate the prediction to the fixed sign). Each mistake adds an independent incident point. When the span reaches vector dimension \(r\), the hyperplane is known. Before that, predict zero on all tails; the first positive tail specifies the complete language, and can cost at most one mistake after at most \(r-1\) earlier mistakes. Noncore points outside the block are always zero. The same rule works without the tails for core signs.

A realizable online classifier with mistake bound \(r\) excludes a shattered tree of depth \(r+1\): the adversary follows the branch disagreeing with each prediction. Thus each sign family has Littlestone dimension at most \(r\). The sequential Sauer–Shelah bound implies the union of the two signs has dimension at most \(2r+1\). Indeed on a tree of depth \(2r+2\), each sign can realize at most \(\sum_{j=0}^r\binom{2r+2}{j}<2^{2r+1}\) paths. This bound follows from the usual tree recursion with one child having dimension at most \(r-1\), and Pascal's identity.

Now run the first \(t=\lfloor N/4\rfloor\) rounds against an arbitrary deterministic generator. On each round, independently choose a uniform core point among those not already demonstrated (fresh random draw conditional on history). The generator is unrestricted except for the actual legality rule. At round \(i\le t\), at most \(i\) distinct core points have ever been emitted, including the current output. Of the \(N-i+1\) remaining points, at least \(N-2i+1\) have never been emitted. Hence conditional probability at least \(1/2\) is assigned to a point that was never generated. Once demonstrated, that point can never be generated later. Let \(U\) count these unmatched demonstrated points. There is a legal realization with \(U\ge t/2\).

Let \(g_x\) count the actual generated core occurrences, \(B\) be the set of demonstrations, \(z_x=g_x-\mathbf1_{x\in B}\), and \(m=t-\sum_xg_x\) count noncore emissions. Then \(\sum z=-m\) and \(\|z\|_2^2\ge U\). These identities include repeated generation and outputs anywhere outside this block. Each noncore emission belongs to at most one of the block's \(2N\) languages. If \(\tau_L,\bar\tau_L\) are their private tail emission counts, their actual core-phase regrets are
\[
 -(Fz)_L-\tau_L,\qquad m+(Fz)_L-\bar\tau_L.
\]
Thus maximum regret is at least \(D-m\), where \(D=\max_L|(Fz)_L|\). The average over all block languages is \((Nm-\sum_L(\tau_L+\bar\tau_L))/(2N)\ge m/4\), since the counts sum to at most \(m\). The maximum is therefore at least \(D/5\). For \(N\ge8\), \(t\ge N/8\) so \(D\ge q^{(r-1)/2}/4\); in particular regret at least \(q^{(r-1)/2}/20\) is forced.

For a larger horizon, choose the witnessing language after this initial phase and demonstrate fresh points of its infinite private tail in every remaining round. Each remaining regret increment is nonnegative. This padding works for every fixed horizon-dependent deterministic generator, since no assumption about its future decisions was made.

For fixed \(r\), form one countable disjoint union of these blocks for \(q=2^j,\ j\ge1\); languages in one block label every other block zero. Every positive restriction \(H|_{x=1}\) is contained in one block of dimension at most \(2r+1\), so full dimension at most \(2r+2\). At any sufficiently large \(T\) choose largest \(q\) with \(\lfloor N(q)/4\rfloor\le T\). Since \(N(2q)\le2^rN(q)\) and \(q^r\le N(q)\le2q^r\), we have \(q^r\ge c_r T\). This proves the claimed all-horizon lower. Li–Raman–Tewari Theorem 6.1 bounds its realizable value by \(O_r(\log(2+T))\). Dividing by the latter scale yields a polynomial separation up to the logarithm; no lower bound on this class's realizable value is necessary.

For every exponent \(\alpha<1/2\), choose a fixed \(r>1/(1-2\alpha)\) (and \(r\ge2\)). The resulting one class cannot satisfy \(S_T=O_H(T^\alpha)\), while §1 gives exponent \(1/2\) for all finite-dimensional UUS classes. This proves sharpness of the uniform time power.

## 3. Direct product and arbitrary output allocation

Use \(k\) disjoint projective cores with the same \(r,q,N\), and allow an independent signed hyperplane choice on each. A full language is a vector of those \(k\) choices, plus its own disjoint infinite tail. Each core-only signed class has Ldim at most \(2r+1\), as above. Apply its standard optimal online classification rule independently on each core, with total core mistake count at most \(k(2r+1)\), and predict zero on private tails until a positive identifies the full language. Hence block dimension at most \(k(2r+1)+1\). The countable disjoint union over \(q=2^j\) adds at most one.

Run \(t=\lfloor kN/4\rfloor\) rounds. If the generator emits a core point of component \(j\), choose a uniform remaining core point in that component for the demonstration. Such a point exists because the generator's point was legal. Otherwise select any nonempty component by a fixed rule and choose a uniform remaining core point there. All demos are distinct; the total core budget suffices.

Let \(t_j\) be the number of draws from component \(j\), and \(G_j\) the number of emissions in that core. The strategy ensures \(G_j\le t_j\). For the first \(\min(t_j,\lfloor N/4\rfloor)\) local rounds, at most the local round index many core points have ever been generated there, because all earlier emissions there caused local draws. The same conditional unmatched probability is at least \(1/2\). Taking expectations on the indicators of these predictable early-round events gives
\[
 \mathbb E\sum_j U_j\ge \tfrac12\mathbb E\sum_j\min(t_j,\lfloor N/4\rfloor)
 \ge \tfrac{t}{16}\ge kN/128
\]
for \(N\ge8\). The middle inequality uses \(t_j\le N\) and \(\lfloor N/4\rfloor\ge N/8\). There exists a realization achieving this total.

Define \(z_j\) and \(m_j=t_j-G_j\ge0\) by the local analogues in §2. For each \(j\), the best core regret among its signed choices is at least
\[
 \max_L|(Fz_j)_L|
 \ge q^{(r-1)/2}\sqrt{U_j/N}
 \ge q^{(r-1)/2}U_j/N .
\]
Choose each signed hyperplane independently to achieve its local maximum. The core regrets add, so the resulting full language has core regret at least \(D=kq^{(r-1)/2}/128\). Noncore emissions total \(m=\sum_jm_j\); they can subtract at most \(m\). On the other hand, uniform average over the \((2N)^k\) full languages gives core regret \(m/2\), since the two signs at each point average to \(1/2\). Tail membership average is at most \(m/(2N)^k\). Hence maximum actual regret at least \(\max(D-m,m/4)\ge D/5\). Pad with private positive demos to the desired horizon. Choosing the largest \(q\) with \(\lfloor kN(q)/4\rfloor\le T\) gives the claimed \(c_r k(T/k)^{(r-1)/(2r)}\).

## 4. Sharp large-dimension minimax via dense sign witnesses

Here a finite, non-explicit-in-polynomial-time construction suffices. Set \(N=4T\) and let \(v=\min(d-2,\lfloor N/16\rfloor)\). Assume \(T\) exceeds a universal constant and \(d\ge C_0\log(2+T)\) with \(C_0\) large enough that \(v\ge 8\log_2(N+1)\). We will construct a bank of \(2^v\) sign rows \(\epsilon\in\{-1,1\}^N\) such that for every integer \(z\) with \(\|z\|_1\le N/2\) and at least \(N/8\) coordinates equal to \(-1\),
\[
 \max_\epsilon|\epsilon\cdot z|\ge\sqrt{vN/8}/16.
\]
For a single such \(z\) let \(U\ge N/8\) be the number of coordinates equal to \(-1\). For a random uniform sign row their contribution is a sum \(S_U\) of \(U\) independent signs, independent of the sum \(R\) on the other coordinates. Let \(s\) be the least integer of the parity of \(U\) at least \(\sqrt{vU}/16\); then \(s<\sqrt{vU}/16+2\). For either sign of \(R\), choosing \(S_U\) with the same sign and magnitude \(s\) implies \(|S_U+R|\ge s\). Thus conditional success probability at least \(2^{-U}\binom U{(U+s)/2}\).

For completeness, the central binomial probability is at least \(1/(U+1)\), since it is maximal. The ratio of the probability at \(s\) to the central probability is the product over \(i=1,\ldots,j\), where \(j=(s-(U\bmod2))/2\), of
\[
 \frac{\lfloor U/2\rfloor-i+1}{\lceil U/2\rceil+i}.
\]
Each factor is at least \(1-4i/U\). Since \(v\le U\), for \(U\ge64\) we have \(j\le U/8\) and \(4i/U\le1/2\). Using \(\ln(1-x)\ge-2x\), the product is at least \(\exp(-4j(j+1)/U)\). As \(j\le\sqrt{vU}/32+1\), the exponent is at least \(-v/128-20/U\), by \((a+1)(a+2)\le2a^2+5\). In particular the success probability is at least
\[
 p=\frac{2^{-\lceil v/2\rceil-1}}{N+1}.
\]
The number of integer vectors under consideration is at most \(2^N\binom{N+\lfloor N/2\rfloor}{N}\le2^{3N}\) (choose absolute magnitudes by stars and bars, then signs). Independently sample \(2^v\) rows. The probability of any failure is at most \(2^{3N}\exp(-p2^v)<1\) since \(p2^v\ge2^{v/2-2}/(N+1)\ge(N+1)^3/4\). Therefore the required finite bank exists; exhaustive search would also specify a bank.

For each sign row include both binary core languages \((\mathbf1+\epsilon)/2\) and \((\mathbf1-\epsilon)/2\), treating labels as separate languages even if core patterns repeat, by giving each a disjoint infinite tail. Family size \(2^{v+1}\) implies Ldim at most \(v+1\le d-1\) by counting distinct full paths. Run \(T=N/4\) draws as in §2. There is a realization with \(U\ge T/2=N/8\) unmatched coordinates; then \(\|z\|_1\le2T=N/2\). For a witnessing row, the maximum core regret across its two signs is
\[
 \frac{m+|\epsilon\cdot z|}{2}\ge\sqrt{vN/8}/32.
\]
Uniform average over all languages has core regret \(m/2\); total private tail membership counts at most \(m\), giving actual average at least \(m/4\). As before \(\max(D-m,m/4)\ge D/5\) for \(D=\sqrt{vN/8}/32\). Since \(v=\Theta(\min(d,T))\) here, the desired absolute constant lower bound follows. In particular at these horizons the log-free upper of §1 is sharp both in \(d\) and \(T\), not merely as a universal time exponent.

For each fixed \(d\) the disjoint union of the at-most-\((d-1)\)-dimensional hard families at its eligible integer horizons preserves dimension at most \(d\) by the positive-restriction argument. This is a countable UUS family; no finite-time claim on finding the sign bank is made.

## 5. Prior-art gate and interpretation

The exact same deterministic generation game is from Li–Raman–Tewari (October 16, 2026). Their Theorem 6.2 gives \(O(\sqrt{dT\log(1+T/d)})\), and §6.3, p.21 (PDF p.22) explicitly leaves the agnostic lower and optimal dependence on \(d,T\) open. Their realizable Theorem 6.3 and Appendix E give a sharp logarithmic lower, including independent components and a countable disjoint union; we use the elementary disjoint union trick as credited there, not as novelty. Earlier unrestricted-language agnostic/realizable separations in that paper do not establish polynomial regret at fixed finite Littlestone dimension. The log-free Rademacher estimate is the older 2021 online-classification result cited above; its transfer in §1 uses a deterministic actual generated example and same legal action set for both moves. It is not a new binary classification theorem. Classical projective incidence/discrepancy is also not new; the new mechanism is permanently unmatched demonstrations and control of signed regret even with arbitrary repeated outputs and private infinite-support escapes. Section 4 adds the dense-witness regime, with the corresponding elementary discrepancy motivation in Alon et al., Theorem 13.2 for their different online sampling problem.

Prior searches December 29, 2026: arXiv and GitHub exact title, agnostic generation + signed mistake forcing + Littlestone + discrepancy lower, and projective hyperplane families. The current [generation-in-the-limit paper map](https://github.com/pengzhang91/generation-in-the-limit-lib), #43, lists LRT26b, not a corresponding enhanced same-game result. No equal-scope result found; the exact optimal low-fixed-\(d\) minimax remains open. This is abstract learning theory, not a practical LLM tokenizer, constrained decoder, numerical optimizer or hardware performance claim.

`verify.py` performs exact finite controls of the projective incidences, Littlestone dimensions, permanent deletion identities, literal randomized adversary paths, signed private-tail regret debits, a direct product and the dense witness estimates. Replay uses standard Python integer and rational arithmetic. These checks do not replace the general proofs.

## Independent reproduction and scope note

The original manifest was checked and exact default Python replay independently reproduced the recorded evidence byte-for-byte. The ledger records 838,755 exact controls/counters; these finite checks supplement the proof. The low fixed-dimension agnostic minimax rate is not characterized exactly; the universal power and high-dimension regime are the claims.
