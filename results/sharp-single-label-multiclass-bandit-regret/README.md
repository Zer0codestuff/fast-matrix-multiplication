# Sharp single-label bandit multiclass regret in dimension, alphabet size and horizon

## 0. Main theorem and scope

In the standard *single-label* multiclass online classification game, the learner sees \(x_t\), predicts a label \(a_t\) from a \(K\)-element alphabet, and receives only \(\mathbf1\{a_t=y_t\}\). The loss is \(1-\mathbf1\{a_t=y_t\}\). An oblivious adversary chooses the labeled sequence before the learner's randomization. Regret is the expected excess loss compared with the best \(h\in H\) on the realized sequence. Learners may be improper and use arbitrary computation and randomization.

Let \(\mathcal V(d,K,T)\) denote the supremum of this minimax value over all classes of multiclass Littlestone dimension at most \(d\) and alphabets of size at most \(K\). For all integers \(3\le d\le T,\ K\ge3\), we prove with universal constants
\[
 \boxed{
 \mathcal V(d,K,T)=\Theta\!\left(
 \min\left\{T,\sqrt{\frac{KdT\log(eKT/d)}{\log(2K)}}\right\}\right).
 }
\]
For \(d\ge T\) the value has order \(T\). The lower bound already holds for i.i.d. labeled examples (the learner may know the context law and finite list of candidate data-generating laws), and uses one countable class for each \(d,K\), independent of the horizon. The class for \(d=3\) has bandit Littlestone dimension between \(K-1\) and \(K+1\). In particular a *fixed* finite-alphabet, finite-bandit-dimension class can require \(\Omega(\sqrt{T\log T})\), answering the logarithm question in the single-label bandit model of Raman et al. rather than the different apple-tasting model. The full joint formula shows that the logarithmic horizon penalty is divided by the logarithm of the alphabet size; e.g., for polynomially many labels in \(T/d\), the rate is \(\Theta(\min(T,\sqrt{KdT}))\).

The theorem concerns statistical regret, not computational efficiency of the learner or measured ML performance. It excludes the genuinely binary ambient alphabet \(K=2\), for which correctness feedback reveals the label, and does not settle the low-dimensional cases \(d=1,2\). The exact lower uses a new two-level stopped likelihood argument for a hidden color and a hidden affine point; it is not the binary apple-tasting lower alone. The sharp upper uses the exact logarithmic wealth drift of importance-weighted exponential weights for one-hot gains; the usual requirement \(\eta/p_a\le1\) loses the key \(\log K\).

## 1. Sharp sparse-gain expert upper

First take \(N\ge2\) indexed deterministic experts. Their predictions can depend on contexts revealed so far; for every fixed labeled sequence their predictions are fixed. Let \(q_j\) be the current probability mass of experts predicting label \(j\). Choose
\[
 L=\log(2K),\qquad \gamma=4\eta K/L,\qquad
 p_j=(1-\gamma)q_j+\gamma/K
\]
with \(0<\eta\le L/(8K)\). Draw \(a\sim p\), observe the correctness bit \(B\), and multiply each expert's positive weight by \(\exp(\eta B\mathbf1\{\text{expert predicts }a\}/p_a)\). Initialize equal weights.

Fix the current true label \(y\) and past history. If \(a\ne y\) there is no weight update; otherwise the multiplicative change in total wealth is \(1+q_y(e^{\eta/p_y}-1)\). Thus the conditional expected log-wealth increment divided by \(\eta\) is
\[
 \frac{p_y}{\eta}\log(1+q_y(e^{\eta/p_y}-1)).
\]
To bound the excess above the learner's conditional reward \(p_y\), use \(z=\eta/p_y\le L/4\), \(\log(1+u)\le u\), \(q_y/p_y\le1/(1-\gamma)\), and \(q_y-p_y\le\gamma\):
\[
\begin{aligned}
 \frac{p_y}{\eta}\log(1+q_y(e^z-1))-p_y
 &\le q_y-p_y+q_y(e^z-1-z)/z\\
 &\le \gamma+\frac{\eta}{1-\gamma}\frac{e^z-1-z}{z^2}\\
 &\le \gamma+\eta(2K)^{1/4}
 \le C\eta K/L.
\end{aligned}
\]
The third inequality is the integral remainder bound \((e^z-1-z)/z^2\le e^z/2\) and \(\gamma\le1/2\). The last follows, for instance, from \(\log u\le(4/3)u^{3/4}\) for \(u\ge1\). This estimate uses that exactly one label can have positive gain. There is no approximation of a large importance-weighted exponent by its quadratic Taylor polynomial.

For each fixed expert the expected log-weight increment divided by \(\eta\) is exactly its correctness indicator. The total wealth dominates that expert's wealth. Summing and taking expectations gives expected regret to every fixed expert at most
\[
 \frac{\log N}{\eta}+C\frac{\eta KT}{\log(2K)}.
\]
For an oblivious sequence the best expert is fixed independently of the learner's random tape. Optimize \(\eta\) and use the trivial \(T\) bound when the required learning rate exceeds \(L/(8K)\). The resulting bound is \(O(\min\{T,\sqrt{KT\log N/\log(2K)}\})\).

For a general multiclass class with Ldim at most \(d\), use the exact finite online expert cover. A nonempty version space \(V\) predicts a label whose fiber \(V|_{h(x)=j}\) has maximal Ldim (the standard optimal algorithm, SOA); if \(h\in V\) predicts a different label, restriction to that fiber decreases Ldim by at least one. Guess at most \(d\) round indices and a label at each index, force the expert to predict that label at that round and restrict its own version space, and otherwise follow SOA without updating. Invalid guesses or empty spaces can be assigned arbitrary predictions. This defines at most \(N=\sum_{i=0}^d\binom Ti K^i\) indexed experts using only the observed context history and their fixed index. For every \(h\) and actual context sequence, the expert that guesses precisely the SOA disagreements with \(h\), with the correct overriding labels, agrees with \(h\) at every round. The dimension decreases at most \(d\) times, proving coverage. For \(1\le d\le T\), \(\log N\le d\log(eKT/d)\). Apply the expert bound. This also applies if the ambient labels are arbitrary but the effective number of hypothesis predictions at a context is bounded by \(K\): mix uniformly over these predictions, and if the true label is outside them all comparator gains and updates are zero. No adaptive-adversary comparator guarantee is asserted.

## 2. A fixed three-dimensional policy class with color

Write \(k=K-1\ge2\), use labels \(0,1,\ldots,k\), and consider an affine field block \(q=2^j\), \(j\ge1\). The hidden point is \(\theta\in\mathbb F_q^3\), the hidden color \(c\in[k]\), and a context is \(X=(u,b)\) uniform on \((\mathbb F_q^3\setminus\{0\})\times\mathbb F_q\). Define
\[
 I_\theta(X)=\mathbf1\{\langle u,\theta\rangle=b\},\qquad
 h_{\theta,c}(X)=c\,I_\theta(X).
\]
Include the policy \(h_0\equiv0\). Make one countable disjoint union of these blocks over all \(q=2^j\), with each nonzero policy supported on a single block (predicts zero on the others). This single class depends only on \(k\).

Every nonzero restriction at a query chooses the block, identifies its color, and restricts \(\theta\) to an affine plane of dimension at most two. Thereafter at a context where a nonconstant split is possible, the nonzero branch decreases affine dimension by at least one: if every remaining point already satisfied the affine equation, the label would be constant. An arbitrary shattered binary multiclass tree has a nonzero branch at its root, and then one may follow nonzero branches until there can be no further nonconstant split. Thus Ldim at most three. It is at least three, using the three coordinate equations with right side zero in any one block and a fixed nonzero color. The exclusion of degenerate normals \(u=0\) is important: it prevents a color-only split from costing an additional dimension.

The bandit Ldim is between \(k\) and \(k+2\). At one context all \(k+1\) labels are represented; a deterministic realizable bandit learner needs \(k\) mistakes in the worst case just to find the constant correct label. For the upper, first predict zero until a mistake identifies the supporting block and a satisfied affine equation. Maintain the affine space of all points satisfying the equations learned by mistakes on zero, and the set of possible colors. When the current block's equation holds for the entire affine space, predict any remaining color; each error then rules it out. Otherwise predict zero; a mistake adds a nonredundant affine constraint. At most three independent equations are learned, and at most \(k-1\) colors excluded. This gives \(k+2\) mistakes even when other contexts appear. The equivalence of deterministic realizable bandit mistake bound and bandit Ldim is the standard theorem of Daniely et al. (as restated in Raman et al. 2024, Theorem 7).

### Selective incidence with strict nonzero normals

For each point \(E I_\theta=1/q\). For distinct points \(\theta,\theta'\),
\[
 E I_\theta I_{\theta'}=\frac1q\frac{q^2-1}{q^3-1}<\frac1{q^2},
\]
since their difference annihilates exactly \(q^2-1\) nonzero normals. Thus the covariances of distinct indicators are nonpositive. This suffices for the weighted selective-incidence bound used below (Dewasurendra's binary construction uses independence with degenerate normals included).

If \(w_\theta\ge0\), \(m=\sum w_\theta\), \(b=\max w_\theta\), and \(S(X)=\sum w_\theta I_\theta(X)\), then
\[
 E S=m/q,\qquad \operatorname{Var}(S)\le bm/q.
\]
For every measurable \(a(X)\in[0,1]\),
\[
 E[aS]\le \frac{2m}{q}Ea+b,\qquad
 E[aS^2]\le \frac{2m^2}{q^2}Ea+\frac{2bm}{q}.
\]
For the first inequality when \(m>0\), use \((S-2m/q)_+\le (S-m/q)^2/(m/q)\); the case \(m=0\) is trivial. The second follows from \(S^2\le2(m/q)^2+2(S-m/q)^2\). The squared version enables control of a whole color's likelihood, not just individual hypotheses.

## 3. Single-label reward laws and the two-level stopping proof

All reward distributions below generate a single true label, then the learner sees only its chosen label's correctness bit. Let \(P_0\) be the base law, with fresh uniform \(X\) as in §2 and conditional label probabilities
\[
 p_0=2/5,\quad p_a=3/(5k)\quad(a\in[k]).
\]
In law \(P_{\theta,c}\) the probabilities are identical except on \(I_\theta(X)=1\), where they become
\[
 p'_0=2/5,\quad p'_c=1/2,\quad p'_a=1/[10(k-1)]\quad(a\notin\{0,c\}).
\]
These sum to one. The base optimal policy is \(h_0\), and under the planted law the policy \(h_{\theta,c}\) is pointwise optimal; in both laws every suboptimal prediction costs at least \(1/10\) in expected reward. The learner may know the laws but not the chosen hidden parameters. Fix its horizon \(n\), and let \(U_0=\mathbb E_0\sum_t\mathbf1\{a_t\ne0\}\). If \(U_0\ge n/q\), the base regret alone is at least \(n/(10q)\).

Assume next \(U_0<n/q\). Include any learner random tape in the common reference transcript (independent of the hidden parameters), or equivalently use common conditional action kernels. For fixed \(\theta,c\) let \(L^{\theta,c}_t\) be the likelihood ratio of the observable transcript through time \(t\) under \(P_{\theta,c}\) versus \(P_0\). These ratios are nonnegative \(P_0\)-martingales starting at one. Exact context and action factors cancel. They change only on observed nondefault hits \(I_\theta=1\); the update factor then depends only on the chosen label, color and observed bit. Let \(H_q=\sqrt q>1\) and \(\tau_{\theta,c}\) be the first \(t\) for which \(L^{\theta,c}_t\ge H_q\) (infinity if never reached within the horizon). For \(N=q^3\), define each color's *pair-stopped mixture*
\[
 M^c_t=\frac1N\sum_{\theta}L^{\theta,c}_{t\wedge\tau_{\theta,c}},
 \qquad \tau_c=\inf\{t:M^c_t\ge2\}.
\]
These are again nonnegative base martingales. Stop the likelihood for the true latent pair at \(\min(n,\tau_{\theta,c},\tau_c)\). Call a pair active before round \(t\) if both stopping times are at least \(t\). Expectations \(\mathbb E_\star\) below refer to uniform \((\theta,c)\) followed by the corresponding planted law. The goal is to show that with constant probability the true pair remains active throughout; the two different stopping controls are necessary.

### 3.1 Selective hit counts before either stop

At a reference history before round \(t\), let
\[
 w_{\theta,c}=\frac1{Nk}\mathbf1\{\text{pair active at }t\}L^{\theta,c}_{t-1}.
\]
Each weight is at most \(H_q/(Nk)\), and the sum over \(\theta\) for one color is at most \(2/k\) by the color stopping rule. Write \(a_c(X)\) for the learner's probability of predicting color \(c\), and \(a_+(X)=\sum_c a_c(X)\). The first selective-incidence inequality of §2 applied separately to each color yields a bound on the total expected active *correct-color hits*
\[
 V=\mathbb E_\star\sum_t
 \mathbf1\{\text{active},\ a_t=c,\ I_\theta(X_t)=1\}
 \le \frac{4U_0}{qk}+\frac{nH_q}{N}.
\]
Indeed the reference conditional probability is integrated against the unnormalized weights, and \(\sum_c Ea_c=Ea_+\). No posterior division occurs. For total active nondefault hits \(Z\), aggregate the weights over colors before using the same inequality. Now maximum weight at most \(H_q/N\), total mass at most two, and
\[
 Z\le \frac{4U_0}{q}+\frac{nH_q}{N}.
\]
These estimates allow arbitrary adaptive action selection after observing the context.

### 3.2 Bound probability that the pair likelihood reaches its threshold

Use \(P^\mathrm{stop}\) and \(P_0^\mathrm{stop}\) for the joint stopped transcript including the uniformly drawn latent pair, sampled independently in the reference. Under base law the probability that the pair threshold is reached before or at the color stop is at most \(1/H_q\), by the stopped likelihood martingale (or the maximal inequality applied to each fixed pair).

On an active correct-color hit the forward Bernoulli KL divergence is at most \(\log(2k)\). On an active wrong-color nondefault hit it is at most \(C/k\). To verify: \(\mathrm{kl}(1/2,3/(5k))\le\log(2k)\) by dropping the nonpositive second term; for \(p'=1/[10(k-1)]<p=3/(5k)\), \(\mathrm{kl}(p',p)\le\log((1-p')/(1-p))\le p/(1-p)\le C/k\). Default feedback and nonhit feedback do not differ. Chain rule on the stopped transcript (append an absorbing symbol after stopping) gives
\[
 D(P^\mathrm{stop}\|P_0^\mathrm{stop})
 \le \log(2k)V+(C/k)Z
 \le C_1\left(\frac{U_0\log(2k)}{qk}
              +\frac{nH_q\log(2k)}N\right).
\]
The binary data-processing bound for the pair-threshold event with planted probability \(P_1\) gives
\[
 P_1\log H_q-\log2\le
 C_1\left(\frac{n\log(2k)}{q^2 k}
              +\frac{nH_q\log(2k)}N\right).
\]

### 3.3 Bound probability that the color mixture reaches its threshold

This is the separate martingale control that keeps the exploratory cost of the \(k\) possible colors in the bound. Fix \(c\) and stop \(M^c\) at \(\tau_c\). Under \(P_0\), before either stop, its increment is
\[
 S_c(X)(R^c_a(B)-1),\qquad
 S_c(X)=\frac1N\sum_{\theta\ {\rm active}}
                    L^{\theta,c}_{t-1}I_\theta(X)
\]
where \(B\) is the observed bit and \(R^c_a\) is the likelihood factor on a hit. For all other summands the increment is zero, including pair-stopped terms even if their stopped likelihoods overshot \(H_q\). Conditional on action and context, the factor minus one has mean zero. Its second moment is the Bernoulli chi-square divergence \((p'_a-p_a)^2/[p_a(1-p_a)]\): at most \(Ck\) for \(a=c\), at most \(C/k\) for other nondefault actions, and zero for default. These estimates follow directly from the displayed probabilities; for every \(k\ge2\), \(p_a\le.3\).

For \(S_c\) the weights have maximum \(H_q/N\) and total at most two. The second selective-incidence bound in §2 gives, for any action probability \(a(X)\),
\[
 E[aS_c^2]\le(8/q^2)Ea+4H_q/(Nq).
\]
Therefore the conditional variance of the stopped color's increment is at most
\[
 C_2\left(
  \frac{k}{q^2}Ea_c+
  \frac{1}{kq^2}E(a_+-a_c)+
  \frac{kH_q}{Nq}\right).
\]
If already color-stopped it is zero, so the bound remains valid. Sum over colors, take base expectations and sum over time. Orthogonality of martingale differences yields
\[
 \sum_c E_0\big[(M^c_{\tau_c\wedge n}-1)^2\big]
 \le C_3\left(\frac{kU_0}{q^2}+\frac{k^2 nH_q}{Nq}\right).
\]
We use the squared bound rather than any uniform cap on the overshoot of the color mixture.

Let \(P_2\) be the planted probability that the true color stop occurs no later than its pair stop and by time \(n\). For a fixed color, at the color stopping time the joint contribution from true points that have not stopped earlier is bounded by the sum of *all* pair-stopped likelihoods, namely \(NM^c_{\tau_c}\). More explicitly, on \(\{\tau_c\le\tau_{\theta,c},\tau_c\le n\}\), changing measure at \(\tau_c\) multiplies the reference measure by \(L^{\theta,c}_{\tau_c}=L^{\theta,c}_{\tau_c\wedge\tau_{\theta,c}}\). Averaging over points and colors,
\[
 P_2\le\frac1k\sum_c E_0[
 M^c_{\tau_c\wedge n}\mathbf1_{\{\tau_c\le n\}}]
 \le\frac2k\sum_c E_0[(M^c_{\tau_c\wedge n}-1)^2]
 \le C_4\left(\frac n{q^3}+\frac{k nH_q}{Nq}\right).
\]
The second inequality holds pointwise on the event \(M\ge2\), since \(M\le2(M-1)^2\). This argument accounts for large pair-likelihood jumps and arbitrary overshoot of \(M^c\), without assuming normalized weights remain flat after observation. Ties at the two stopping times can be included in both upper bounds.

### 3.4 Regret and parameter selection

Let \(W=\mathbb E_\star\sum_t\mathbf1\{\text{active}\}\). At a fresh round, conditional on the true pair and past, the context is still uniform, so expected active true hits are \(W/q\). The number of active correct decisions on these hits is \(V\). Expected regret relative to the pointwise optimal planted policy is nonnegative on all other rounds, even after stopping, and at least \(1/10\) for each missed hit. Hence
\[
 \mathbb E_\star{\rm Reg}_n\ge (W/q - V)/10.
\]
Choose \(s=n/k\), \(L_s=\log(2+s)\), \(L_k=\log(2k)\). In the large-horizon regime \(s\ge\max\{S_0,(2k)^{16}\}\), with an absolute sufficiently large \(S_0\), take \(q\) to be the smallest power of two at least \(A\sqrt{sL_k/L_s}\), with a sufficiently large absolute constant \(A\). Then \(q\le2A\sqrt{sL_k/L_s}\), \(L_s\le s^{1/8}\) after increasing \(S_0\), and \(q\ge A s^{7/16}\), so \(\log H_q\ge L_s/8\) for sufficiently large \(s\). Also \(k\le s^{1/16}\). These elementary estimates imply
\[
 \frac{nL_k}{kq^2}\le L_s/A^2,\qquad
 \frac{nH_q L_k}{N}\le
 \frac{kL_s}{A^2\sqrt q}\le L_s/A^2.
\]
Further
\[
 \frac n{q^3}\le\frac{kL_s}{A^2L_k q},\qquad
 \frac{k nH_q}{Nq}\le\frac{k^2 L_s}{A^2 L_k q^{3/2}}.
\]
The right sides tend uniformly to zero as \(S_0\) increases, since \(q\ge As^{7/16}\), \(L_s\le s^{1/8}\), \(k\le s^{1/16}\). First choose \(A\) large enough for \(P_1\le1/8\), then \(S_0\) large enough for that bound and \(P_2\le1/8\). The bounds are independent of \(k,n\) within this regime. Now \(W\ge3n/4\), while \(V\le4n/(q^2k)+n/q^{5/2}\le n/(4q)\). Consequently the uniform planted regret is at least \(n/(20q)\). In the other branch \(U_0\ge n/q\), the base regret is at least \(n/(10q)\). Including the base law with probability one half and the uniform planted prior with probability one half gives a *single* hard prior against every learner, with nonnegative conditional expected regret everywhere. Thus for this regime the three-dimensional class forces
\[
 \Omega(n/q)=\Omega\left(\sqrt{kn\,\frac{\log(2+n/k)}{\log(2k)}}\right).
\]
Every example distribution in this argument is exactly i.i.d. conditional on its one chosen latent parameter.

## 4. Remaining regimes: star restriction and small horizons

The same fixed class contains a single-deviation star for an arbitrary number \(m\) of contexts, by taking a field block \(q\ge m\), fixing \(u=(1,0,0)\), and using \(m\) distinct \(b\)'s. A point with first coordinate \(b\) has exactly that one exceptional context. Use the same base/plant reward probabilities, now with the independent uniform context over the \(m\) chosen contexts. Hidden pair consists of one exceptional \(b\) and one color \(c\). Each law has its pointwise optimal policy in the fixed class.

For \(n\ge k\) choose \(m=\lceil A_1\sqrt{n/k}\rceil\) with an absolute large \(A_1\). If the base expected nondefault count \(U_0\ge n/m\), the base regret is at least \(n/(10m)\). Otherwise average the reverse KL \(D(P_0\|P_{b,c})\) over all \(mk\) alternatives. On correct-color hits reverse KL is at most \(\log2\); on other nondefault hits it is at most \(p\log(p/p')\le C/k\) with \(p/p'\le6\). The conditional base action kernel is shared by all alternatives; averaging over hidden \(b,c\), each nondefault action is a correct-color hit with probability \(1/(mk)\) and a wrong-color hit with probability \((k-1)/(mk)\). Hence average reverse KL at most \(C U_0/(mk)\le Cn/(m^2 k)\le C/A_1^2\). By Pinsker and Jensen the average total variation between observable history laws is at most \(1/4\) for large \(A_1\).

Under the base law averaged over alternatives the count of predictions \(a=c\) on \(X=b\) is exactly \(U_0/(mk)\le n/(mk)\). For comparison with the planted count, condition on the past before each fresh current context. Its marginal probability \(X=b\) is \(1/m\) under both laws, and the action kernel on that fixed context is shared. Thus the difference in expected counts for a given alternative is at most \((n/m)\) times total variation of full history laws (the corresponding prefix TV is no larger). Average planted correct predictions on the exceptional context are therefore at most \(U_0/(mk)+n/(4m)\le n/(2m)\) by \(m\) large enough. Expected regret at least \(n/(20m)\) follows. Again the half-base half-uniform-plant prior works against every learner. This adapts the Erez et al. 2024 singleton star but uses wrong-color probabilities of order \(1/k\) on the exceptional context, not \(1/k^2\), eliminating a logarithmic loss in the reverse KL.

For \(n\le k\), restrict to one fixed context and uniform hidden color among the \(k\) possible correct nonzero labels, with deterministic reward. Before the first success, every trial is a miss with no distinguishing feedback among untested colors. Expected mistakes on the first \(\min(n,\lfloor k/2\rfloor)\) trials are at least half that number. This gives \(\Omega(n)\) for \(n\le k\), including \(k=2\). It is a hard prior with a pointwise optimal policy in the same class.

The resulting one-block lower throughout the smaller-horizon regime is \(\Omega(\min(n,\sqrt{kn}))\). In this regime \(s=n/k<\max(S_0,(2k)^{16})\), so \(\log(2+s)/\log(2k)\) is bounded by a universal constant. Combining §3 with this section proves for every \(n\ge1\) a rate
\[
 \Omega\left(\min\left\{n,
  \sqrt{\frac{k n\log(e k n)}{\log(2k)}}\right\}\right).
\]
Indeed for \(n\ge k\), \(\log(e k n)=1+2\log k+\log(n/k)\), and for \(n<k\) the displayed expression is already capped at \(n\) up to constants.

## 5. Dimension direct product and sharp frontier

For \(3\le d\le T\), take \(m=\lfloor d/3\rfloor\) independent copies of the fixed three-dimensional class, on disjoint domains, and permit every product policy. Optionally add \(d-3m\) independent binary dummy points (given no probability in the lower) to get Ldim exactly \(d\). Dimensions add: a realizable classification rule on each component gives the upper mistake bound, and concatenating shattered trees gives the lower. The alphabet is shared.

For the i.i.d. lower, choose a uniform component independently at each round, let \(n=\lfloor T/(2m)\rfloor\ge1\), and independently select the one-block hard prior of §§3–4 at horizon \(n\) for each component. Conditional on the latent choices in all components, examples are i.i.d. on their union. A component receives at least \(n\) visits with probability bounded below by an absolute positive constant: this follows from Paley–Zygmund for its binomial count of mean \(T/m\ge3\). Conditional on the component order, all other latent parameters and random observation tapes can serve as private independent randomness for the learner on the first \(n\) visits to the considered component. The component prior gives its Bayes lower under every such algorithm. Expected regret against the pointwise optimal product is nonnegative on all remaining rounds. Summing over components gives at least a constant times \(m\) times the one-block lower. Since \(d/5\le m\le d/3\) and \(T/(4m)\le n\le T/(2m)\), this is of the asserted order
\[
 \min\left\{T,\sqrt{KdT\log(eKT/d)/\log(2K)}\right\}.
\]
For \(d\ge T\) one may instead use \(d\) independent binary points with uniform context and independently chosen hidden deterministic labels: each first visit incurs expected mistake \(1/2\), and the expected number of distinct points among \(T\) draws is at least \(T/2\). The comparator is perfect. For fixed \(d,K\) the class in the product construction is countable and independent of \(T\).

For any i.i.d. law used above, expected regret against the empirically best comparator is at least expected regret against the planted pointwise-optimal comparator. Averaging over the hard prior and sequences therefore proves the corresponding lower against oblivious sequences as well; one need not assume adaptive adversaries or learner restrictions. The upper and lower match up to universal constants. The binary ambient case \(K=2\) has qualitatively different feedback and is not included.

## 6. Primary comparators and novelty gate (December 29, 2026)

- Daniely and Helbertal 2013, *The Price of Bandit Information in Multiclass Online Classification*, via Raman et al. 2024 [primary PDF](https://proceedings.mlr.press/v237/raman24a/raman24a.pdf), §3, Theorem 2 and §5. Their upper is \(O(\sqrt{L(H) C T\log(TC)})\) for effective label count \(C\), and they explicitly leave optimal agnostic dependence and the necessity of the logarithmic gap open. The dimension-based realizable simulation and finite expert conversion are credited to this literature; we change the sparse-gain wealth analysis and supply a matching new joint lower.
- Erez, Cohen, Koren, Mansour and Moran, *The Real Price of Bandit Information in Multiclass Classification* [COLT 2024 primary](https://proceedings.mlr.press/v247/erez24a/erez24a.pdf), §1.3 and Appendix B. Their finite-policy-class characterization is up to logarithmic factors; §1.3 asks for structured possibly infinite classes. Their singleton-star hard family motivates our smaller-regime restriction with modified probabilities. The high-horizon logarithmic part is not obtained by that star.
- Dewasurendra, *The Logarithmic Price of Bandit Feedback: Binary Policies and Agnostic Apple Tasting* [primary PDF](https://mltheory.dev/p/the-logarithmic-price-of-bandit-feedback-binary-policies-and-agnostic-apple-tasting.pdf), §§2–4. This recent result resolves the binary apple-tasting/two-action contextual bandit logarithmic gap with affine-incidence point likelihood stopping. We credit that precursor explicitly. In the present single-label \(K\)-class problem a naive point+color extension has uncontrolled color mass and does not give the right joint \(K,T\) rate. The new mechanism is the additional stopped mixture for each color and a second-moment selective-incidence inequality to prevent early color localization, together with the one-hot gain logarithmic improvement in the expert upper. We use only nonzero normals to preserve dimension three with color. This establishes the full joint worst-case rate, not just a ternary transfer of their binary construction.
- Chase–Ito–Mehalel, [arXiv:2511.00257](https://arxiv.org/abs/2511.00257), tight general bandits-with-expert-advice regret, allows arbitrary simultaneous gains/losses (not one-hot correctness). Its unrestricted dense-reward lower cannot be applied to this model. Ashkezari–Ben-David [arXiv:2610.32339](https://arxiv.org/abs/2610.32339) resolve full-information multiclass regret; that model observes the entire label. Erez et al. [arXiv:2605.29645](https://arxiv.org/abs/2605.29645) resolves stochastic sparse contextual-bandit PAC *sample complexity*, not cumulative regret. No claim to improve their solved PAC objective.
- Searches of arXiv, current 2025–26 preprints, author pages and GitHub for joint Littlestone/alphabet single-label bandit regret, log-\(K\) sparse-gain expert upper and multiclass extensions of the binary likelihood lower did not find an equal-scope theorem. The mathematical rate here is sharp for \(d\ge3,K\ge3\) under oblivious play; the missing \(d=1,2\), efficient implicit-class computation, and adaptive realized-comparator guarantees are not claimed.

The accompanying exact verifier checks finite-field incidence, multiclass shattering/realizable constraints, actual stopped-likelihood moments and events on finite feedback trees, sparse-gain wealth bounds on rational grids, and single-label probability/KL control ingredients. These finite checks support but do not replace the general proof.

## Independent reproduction and scope note

The original manifest was checked and exact default Python replay independently reproduced the recorded evidence byte-for-byte. The ledger records 903,696 exact controls/counters; these finite checks supplement the proof. The stated sharp regret range is d≥3, K≥3, and T≥d, against the oblivious comparator. The lower uses an i.i.d. adversary. No computational efficiency assertion is made.
