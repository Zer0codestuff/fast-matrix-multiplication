# The dimension-dependent oracle-query exponent in agnostic online classification

Independent research checkpoint — 2026-12-29. Candidate theorem; not peer-reviewed. The model is abstract binary classification with exact offline oracles, and not a claim about a numerical optimizer, model training time, or measured hardware performance.

## 1. Main result and scope

Let \(D\ge1\) and \(d=D-1\). There is a known family \(\mathcal F_D\) of ordinary binary concept classes, each having **both VC dimension and Littlestone dimension exactly \(D\)**, such that the minimax expected regret with a worst-case expected total of \(Q\ge0\) oracle calls over \(T\ge1\) rounds satisfies

\[
\begin{aligned}
 R_{\rm cons}(T,Q,D)&\asymp
 \min\{T,\sqrt{DT}+T(1+Q)^{-1/D}\},\\
 R_{\rm weak}(T,Q,D)&\asymp
 \min\{T,\sqrt{DT}+T(1+Q)^{-1/D}+(T-Q)_+\}.
\end{aligned}
\tag{1}
\]

Here the first oracle **returns an entire consistent concept**, if one exists, otherwise explicitly reports infeasibility; arbitrary evaluations of returned concepts are free. The second oracle reports only whether the queried dataset is realizable. Both allow arbitrary finite queries on the domain, not merely examples already seen. In the first model the guarantee is required for every admissible oracle selection rule. The lower bound uses a particular deterministic, admissible selection rule. The constants in (1) are universal, including when \(D\) varies.

By contrast, the **same family** can be learned under an unrestricted agnostic empirical-risk-minimization (ERM) oracle, returning a minimizing concept even for an unrealizable query, with
\[
 R_{\rm erm}(T,Q,D)\le C\min\{T,\sqrt{DT}+T/(1+Q)\}.
\tag{2}
\]
We do not claim a matching ERM lower bound for this family.

The exponent lower bound \(cT(1+Q)^{-1/D}\), in combination with the statistical term, holds even with a finite domain of \(T+D\) points, a finite class, a fixed sequence of distinct active points known in advance, and an oblivious label distribution. The separate \((T-Q)_+\) weak-oracle term uses the ordinary online model with adaptive fresh contexts. The upper bounds apply to the usual nonanticipating adaptive adversary, with no restriction on the contexts, including repeats. Expected regret is to the best single concept **on the actual realized transcript**, and the query budget is worst-case expected over the same family, oracle selections and adversaries. No restriction is imposed on the amount of uncharged local computation or the finite size of a query.

In particular, for fixed \(D\), regret \(O_D(\sqrt T\,\operatorname{polylog}T)\) requires \(Q\ge T^{D/2-o(1)}\) consistent-search or decision calls in general. More quantitatively, if \(D\le T\) and the desired regret \(R=o(T)\) is above the statistical floor, then \(1+Q\ge(cT/R)^D\) for a universal constant \(c>0\). No fixed-degree polynomial in \(T\) suffices for obtaining a square-root-in-\(T\) regret rate uniformly over all finite Littlestone dimensions, even with access to full consistent witnesses; the prefactor in the desired regret may be any fixed function of \(D\). For \(D=\Theta(\log T)\) and regret \(O(\sqrt{DT})\), the lower bound is \(\exp(\Omega(\log^2 T))\) calls, whereas on this very family (2) uses \(O(\sqrt{T/D})\) optimization calls. For small fixed \(D\), this directly distinguishes the information in a feasible witness from an optimizer that must return a concept beating every sparse alternative.

The proof below introduces a rank-like hidden-support threshold that is invisible to every consistency query until \(D\) distinct positive anchors coincide. The matching adaptive upper algorithm is not based on enumerating all realizable prefixes: it uses the positive-mass residual after deleting the \(D-1\) largest point multiplicities, and an anchor-discovery hazard measured on actual residual increments.

**No broader claim:** (1) is a sharp characterization on the displayed hard family. Its lower bounds apply to arbitrary-class oracle learning because the family is contained there. Its upper bounds do not close the general arbitrary-class exponent gap.

### Model

In each round an adversary selects \((x_t,y_t)\) based on the public past, before the learner's fresh round-\(t\) randomness; the learner sees \(x_t\), may query oracles, outputs \(\widehat y_t\in\{0,1\}\), observes \(y_t\), and may make more queries. The cost of querying is the number of oracle calls, including any calls before the first prediction. Queries are finite lists of labeled points, with repetitions allowed and interpreted literally. There are finitely many calls almost surely whenever the expected cost is finite. We allow all returned proper concepts to be evaluated anywhere. A query returning a concept is not separately charged for these value evaluations. A learner need not be proper. Write \(L_T(h)=\sum_{t=1}^T1[h(x_t)\ne y_t]\) and define regret as \(\sum_t1[\widehat y_t\ne y_t]-\min_{h\in\mathcal H}L_T(h)\). The finite value of the minimum is attained since possible empirical losses are integers.

## 2. A hidden-support class with exact dimensions

Use two disjoint countably infinite sets \(U,W\), with the fixed known set \(B_0=W\), domain \(X=U\sqcup W\). For any subset \(A\subseteq X\), abbreviate its indicator by \(1_A\). Set
\[
 \mathcal H_0=\{1_A:|A|\le d\}\cup\{1_{B_0}\},\qquad
 \mathcal H_B=\mathcal H_0\cup\{1_B\},\quad B\subseteq U .
\tag{3}
\]
The learner knows the family \(\mathcal F_D=\{\mathcal H_B:B\subseteq U\}\); \(B=\varnothing\) gives \(\mathcal H_0\). It does not know \(B\). The construction also makes sense on finite \(U,W\) with \(|W|\ge D\).

To show \(VC(\mathcal H_B)\ge D\), take \(D\) distinct points in \(W\). All labelings other than the all-ones vector have at most \(d\) positives and arise from the sparse concept family. The all-ones vector arises from \(1_{B_0}\).

To prove the upper bound on Littlestone dimension, for every \(x\) the positive branch \((\mathcal H_B)_{x\to1}\) consists of the sparse concepts containing \(x\), and at most one extra concept \(1_{B_0}\) or \(1_B\), because the two exceptional supports are disjoint. For \(d=0\), this positive branch has size at most one, hence dimension at most zero. For \(d\ge1\), the sparse positive branch has dimension at most \(d-1\): a depth-\(d\) shattered tree would have an all-positive path with \(d\) distinct queried points different from the fixed point \(x\), which would require at least \(d+1\) positives in a size-\(d\) support. In a shattered tree a point whose label has already been fixed on the path cannot branch both ways again. Adding one extra concept to a class of dimension at most \(d-1\) raises its dimension by at most one: in any depth-\((d+1)\) shattered tree, one root branch excludes that single extra concept yet has shattered depth \(d\). Thus every positive branch has dimension at most \(d\). A depth-\((d+2)\) shattered tree is impossible. Together with the VC lower bound and \(VC\le Ldim\) this proves \(VC=Ldim=D\), including for \(\mathcal H_0\).

There is an exact query threshold. Discard inconsistent duplicate labels (an impossible query for every class), and let \(P,N\) be the disjoint sets of positively and negatively labeled points. If \(|P|\le d\), the baseline concept \(1_P\) realizes the query. Otherwise the only possible realizers are \(1_{B_0}\) and \(1_B\). Consequently, a consistency query differs from its answer on \(\mathcal H_0\) only if
\[
 |P|\ge D,\qquad P\subseteq B,\qquad N\cap B=\varnothing.
\tag{4}
\]
For the search oracle choose the deterministic tie-breaker that gives \(1_P\) whenever \(|P|\le d\), gives \(1_{B_0}\) if that is feasible and the preceding rule did not apply, then gives \(1_B\) if feasible, else returns failure. Under \(\mathcal H_0\) omit the \(1_B\) case. Even the entire returned concept and its arbitrary point evaluations then reveal no hidden information before a query satisfies (4). The choice is a valid consistent search oracle, not an agnostic ERM oracle.

## 3. Exponent-\(D\) lower bound, even oblivious and transductive

We first prove the oracle-budget term on a fixed length-\(T\) sequence of distinct points \(x_1,\ldots,x_T\in U\). These points can be known to the learner at the outset. Choose \(B\) by independent Bernoulli-\(p\) membership bits on \(U\), with \(0<p\le1/32\); alternatively take finite \(U=\{x_1,\ldots,x_T\}\) and \(|W|=D\). Conditional on \(B\), draw labels independently:
\[
 \Pr(y_t=1\mid x_t\in B)=1,\qquad
 \Pr(y_t=1\mid x_t\notin B)=r:=\frac{1/2-p}{1-p}.
\tag{5}
\]
Unconditionally the labels are independent fair bits. Given an observed positive label, the posterior membership probability is \(2p\); given a negative label it is zero. For an unseen label it remains \(p\). These posterior membership bits are independent across points, conditional on the observed labels. In particular even a known future context does not reveal its membership. The hidden comparator \(1_B\) has expected loss \((1/2-p)T\).

Consider the **baseline execution** on \(\mathcal H_0\), using the canonical baseline responses from Section 2, the same \(x_{1:T},y_{1:T}\) and the same learner random tape. The baseline execution has no access to the realized \(B\). Its expected loss is exactly \(T/2\), because every current label is an independent fair bit prior to its prediction, including after any baseline oracle calls before that prediction. The baseline's expected query count is at most \(Q\): \(\mathcal H_0\) belongs to the identical promised family and has the identical dimensions, and fair labels are a valid adversarial distribution. This use of an admissible baseline class is important for **expected**, rather than hard-capped, query budgets.

On the baseline path, condition on the learner random tape and the labels seen at the moment of each query. Its query and all prior baseline answers are functions only of this information. For a query with at least \(D\) distinct positive points, the conditional probability that even its first \(D\) positive points all belong to \(B\) is at most \((2p)^D\), by the posterior product law above (points outside \(U\) have hidden membership zero). Arbitrary negative constraints can only reduce the probability of a separating response. Queries with fewer positive points never separate. The same argument applies to queries after the label and to arbitrary finite query lengths. Accordingly, the probability of at least one potential separating query along the full baseline path is at most
\[
 \delta \ \le\ (2p)^D\mathbf E N^0\ \le\ Q(2p)^D
\tag{6}
\]
by summing the conditional probabilities up to the random finite query count. This is a union bound on the baseline transcript, not a posterior independence claim conditional on previous genuine negative search responses.

Couple the actual execution on \(\mathcal H_B\) to the baseline. Their predictions, random tape, labels and history agree until a first separating answer; the first such query must lie on the baseline path. Let \(E\) be the event of a first separation during the game, and let \(E_t\subseteq E\) be the event of separation before prediction at round \(t\). Even if after the first separation the actual learner receives the complete hidden \(1_B\) and optimizes its predictions without further calls, the following bound holds.

Let \(a^0_t,a_t\) denote the two actual binary predictions. They coincide outside \(E_t\). Conditional on \(B\), the two prediction histories and all current pre-prediction oracle interactions, but not \(y_t\), the label law in (5) is unchanged because \(x_t\) is fixed in advance and the oracle only depends on the concept class, not the label noise. For \(x_t\in B\) the absolute mean signed label bias is \(1\), and otherwise it is \(p/(1-p)\). Thus the expected cumulative improvement of the true prediction loss over the baseline prediction loss is at most
\[
 \mathbf E[1_E Z]+\frac{pT}{1-p}\Pr(E),
 \qquad Z=|B\cap\{x_1,\ldots,x_T\}|.
\tag{7}
\]
This follows by first conditioning on the pre-prediction event \(E_t\) to bound \(\mathbf E[(a_t-a^0_t)(2y_t-1)]\), then using \(E_t\subseteq E\). In particular we do not condition the current label on the future event \(E\).

The random variable \(Z\) is binomial \((T,p)\) under the original draw, regardless of oracle interactions. Cauchy–Schwarz gives
\[
 \mathbf E[1_E Z]\le pT\delta+\sqrt{pT\delta}.
\]
From (5)–(7), the expected regret to \(1_B\), and therefore to the best class member, is at least
\[
 pT-\left(1+\frac1{1-p}\right)pT\delta-\sqrt{pT\delta}.
\tag{8}
\]
This accounting is essential: a bound by \(T\Pr(E)\) would lose an entire power of the sparsity exponent.

Choose \(p=1/[32(1+Q)^{1/D}]\). Then \(\Pr(E)\le(1/16)^D\le1/16\). When \(pT\ge1\), (8) is at least \(pT/2\), since \(p\le1/32\) and \((1+32/31)/16+1/4<1/2\). When \(pT<1\), \(T(1+Q)^{-1/D}<32\), absorbed by the independent statistical lower bound below. Averaging over \(B\) and the label sequence yields a fixed class, a valid fixed oracle and an oblivious label sequence with at least the claimed expected regret for the learner. The learner may have known the entire fixed context sequence in advance and all \(T+D\) finite domain points in the finite version.

## 4. Statistical floor and a separate one-bit oracle cost

For \(D\ge2\), pick \(m=\min\{D-1,T\}\) distinct active points and allocate the \(T\) rounds among them as evenly as possible. On each round the label is an independent fair bit. All binary patterns on these \(m\) points occur in \(\mathcal H_0\). For a point appearing \(n\ge1\) times, the best fixed label has expected advantage \(\frac12\mathbf E|\sum_{i=1}^n\varepsilon_i|\) over the learner, at least \(c\sqrt n\) for a universal \(c>0\). For example \(S=\sum\varepsilon_i\) has \(\mathbf E S^2=n,\mathbf E S^4\le3n^2\), and Paley–Zygmund gives \(\Pr(S^2\ge n/2)\ge1/12\). Every learner's expected loss is \(T/2\) even with exhaustive oracle access. This gives \(\Omega(\min\{T,\sqrt{DT}\})\). For \(D=1\) use one point of \(W\), where both labels occur in \(\mathcal H_0\). All class dimensions are still exactly \(D\).

For the weak decision oracle only, there is also a simple missing-call lower bound. On the countable domain choose \(B\) by independent fair membership bits on \(U\), and label every context by \(1_B\) (realizable). At each round the adversary chooses an active point not used in previous contexts or in any previous finite queries. Such a point exists; a deterministic rule, e.g. the first available point in a fixed enumeration, suffices. Previous weak answers depend only on the finitely many membership bits of the points they queried, together with known baseline information. The fresh membership bit is independent of the prior history. The decision to make at least one query before the current prediction, or not to query at all, cannot depend on this fresh bit before a first query. Conditional on making no such query, the label is fair and expected error is \(1/2\). The number of rounds with a pre-prediction query is at most the total query count, so expected regret is at least \((T-Q)/2\), against the zero-error \(1_B\). Averaging selects a fixed class under an adaptive adversary. This proof is deliberately about a bit oracle: a previously returned hidden concept in the search model can already predict a fresh point.

Combining the lower bounds, taking their maximum and then using \(\max(a,b,c)\ge(a+b+c)/3\), proves the lower half of (1). In the small-\(pT\) case of Section 3 its oracle term is at most a universal constant, and the statistical term absorbs it. All constants are uniform. The exponent lower is valid for both consistency models; the missing-call bound uses adaptive online instance selection rather than fixed transductive contexts.

## 5. Matching adaptive anchor algorithm

We now prove upper bounds for the family (3), with its structure known. No label probability assumption from the lower bound is made. The data may be fully agnostic, and the contexts and labels may be chosen by an arbitrary nonanticipating adaptive adversary. The selection rule of the search oracle need not be canonical.

### 5.1 Learning the known baseline

The sparse class in (3) has the following elementary learner. Let
\[
 K_d=\{z\in\ell_2(X):0\le z_i\le1,\ \sum_i z_i\le d\}.
\]
At step \(t\), give label \(1\) probability \(z_t(x_t)\). Starting from \(z_1=0\), update after observing the label by
\[
 z_{t+1}=\operatorname{proj}_{K_d}(z_t+\eta(2y_t-1)e_{x_t}).
\]
The set is closed and convex: closedness of the nonnegative sum constraint follows by considering all finite partial sums. All updated vectors have finite support, since projecting a finite-support vector cannot introduce a positive unused coordinate (setting it to zero only decreases squared distance and preserves feasibility). Thus this is a finite water-filling update on already seen points, not an infinite optimization procedure or a call to a hidden oracle.

The projection inequality gives, against any sparse \(q=1_A\), on any interval of length at most \(T\) started at zero,
\[
 \sum_t(2y_t-1)(q(x_t)-z_t(x_t))\le\frac{d}{2\eta}+\frac{\eta T}{2}.
\]
This follows by expanding \(\|z_t+\eta(2y_t-1)e_{x_t}-q\|_2^2\) and telescoping. For \(d\ge1\) take \(\eta=\sqrt{d/T}\); for \(d=0\) always predict zero. The displayed sum is the actual fractional loss difference. Combine this learner and the known \(1_{B_0}\) with ordinary two-expert exponential weights (begin afresh at any designated boundary), to obtain a pathwise fractional regret \(O(\sqrt{DT})\) against every member of \(\mathcal H_0\), over any such interval. Adding one more expert later uses the same standard bounded-loss exponential-weights inequality with three predictors; for example the bound is \(\log(3)/\gamma+\gamma T/8\) with \(\gamma>0\). Random binary predictions are sampled only from the resulting fractional predictions; for any nonanticipating adversary, their expected actual losses equal the expected fractional losses on the actual histories.

### 5.2 The residual and the discovery hazard

Write \(\lambda=Q/T\). Before discovery, run the baseline learner just described. After each observed positive label at an active point \(x_t\in U\), make the following independent trials, using fresh randomness after that label is revealed. The number of trials is \(\lfloor\lambda\rfloor\) plus an independent Bernoulli random variable of mean \(\lambda-\lfloor\lambda\rfloor\). For each trial, sample \(D-1=d\) independent uniform indices from \(1,\ldots,T\), with replacement. Reject the trial if any sampled time is not strictly earlier than \(t\), is not a positively labeled active point, or if the resulting \(D\) point identities (including \(x_t\)) are not all distinct. Otherwise query all \(D\) points as positives. For \(D=1\), the trial just queries \(x_t\). A yes reply is a literal certificate that all \(D\) distinct active points are in the hidden \(B\): neither a sparse concept nor \(B_0\) can realize them. Whenever this occurs, save the anchor set and stop the discovery trials.

If the oracle returns a consistent concept, the returned concept must be \(1_B\) and can now be evaluated freely. With a bit-only oracle, once the \(D\) anchors in \(U\) are confirmed, adding any queried point \(x\) as positive to those anchors tests exactly \(x\in B\). The \(D\) anchors cannot be realized by any baseline concept. There is no ambiguity for \(B_0\) or for repeated anchors.

For the discovery analysis fix the actual hidden \(B\) (if none, no hidden comparator is needed). Let \(c_t(b)\) count the occurrences of positively labeled point \(b\in B\) in the first \(t\) rounds. Define
\[
 r_t=\sum_{b\in B} c_t(b)
      -\max_{A\subseteq B,\ |A|\le d}\sum_{b\in A}c_t(b).
\tag{9}
\]
Only finitely many points contribute; equivalently subtract the \(d\) largest positive counts. The residual is nondecreasing with increments in \(\{0,1\}\); at a positive occurrence in \(B\), the total increases by one and the top-\(d\) sum increases by zero or one, while other occurrences change neither. It is zero at time zero. We use its actual trajectory and never need to compute it in the algorithm.

Suppose that \(r_{t-1}\ge R\) for an integer \(R\ge1\), and \(y_t=1,\ x_t\in B\). Conditional on the entire history up to the discovery trials at \(t\), including those current values, the probability that a single trial discovers \(B\) is at least
\[
 a=(R/T)^{D-1}.
\tag{10}
\]
Indeed, at every one of the \(D-1\) independently sampled indices, exclude the current point identity and each previously successfully sampled distinct point identity. This removes at most \(D-1=d\) point identities from the earlier positive \(B\) occurrences. By definition (9), at least \(r_{t-1}\ge R\) eligible indices remain, even counting over the full horizon \(T\). Multiplying these conditional probabilities proves (10).

If the number of trials is as described above, the conditional probability of no discovery is at most
\[
 (1-a)^{\lfloor\lambda\rfloor}
 (1-(\lambda-\lfloor\lambda\rfloor)a)\le e^{-\lambda a}.
\tag{11}
\]
This applies for \(\lambda<1\) as well as arbitrarily large query budgets. The sample selections after each revealed label are independent of the adversary's preceding choices.

Let \(r_{\mathrm{pre}}\) be the residual at the end of the prefix **including** the round on which the anchors are first discovered, or the whole horizon if they never are. For \(r_{\mathrm{pre}}>2R\), there must be at least \(R\) increments from \(R\) to \(2R\) at positive occurrences in \(B\), without discovery on any of these increments. Conditional on each such increment being reached without prior discovery, (10)–(11) apply because the label and context have already been exposed. Iterating conditional failure probabilities at these chronological stopping times (a nonexistent next increment gives no contribution) yields
\[
 \Pr(r_{\mathrm{pre}}>2R)\le
 e^{-\lambda R(R/T)^{D-1}}
 =e^{-Q(R/T)^D}.
\tag{12}
\]
There is no independence assumption on the adversary's future labels or the selected increment times. Only the trial randomness, after the corresponding label, is new. For \(Q>0\), summing or integrating the monotone bound gives
\[
 \mathbf E r_{\mathrm{pre}}
 \le 2+2\sum_{j\ge1}e^{-Q(j/T)^D}
 \le 2+2T Q^{-1/D}\int_0^\infty e^{-u^D}\,du
 \le 2+4T Q^{-1/D}.
\tag{13}
\]
The integral is at most \(1+e^{-1}\) for \(D\ge1\), by splitting at one. Also \(r_{\mathrm{pre}}\le T\). Therefore this is \(O(1+T(1+Q)^{-1/D})\) uniformly, using the trivial bound for \(Q<1\). This removes a logarithmic loss that would result from trying to make one predetermined threshold succeed with high probability. The control is on expected residual itself.

### 5.3 Converting the residual to regret

On the entire pre-discovery prefix, choose the sparse concept \(1_A\) with \(A\subseteq B, |A|\le d\) consisting of the points with the largest positive counts. Its loss exceeds that of \(1_B\) by at most \(r_{\mathrm{pre}}\): the two concepts agree off \(B\) and on \(A\), and dropped points of \(B\) can add at most their positively labeled occurrences (negative occurrences only help). Hence the baseline learner incurs fractional loss at most the hidden comparator's loss plus \(r_{\mathrm{pre}}+O(\sqrt{DT})\) on this same realized prefix, by Section 5.1. This argument also applies if there is no discovery.

After discovery, restart the baseline learner and mix it with the now available hidden concept, using the three-predictor exponential-weights scheme from Section 5.1. With the search oracle, the hidden concept can be evaluated on every new context for free. With the bit-only oracle, before each subsequent prediction make the single membership query with probability \(\min\{1,\lambda\}\) independently; on other rounds the hidden predictor in the mixture outputs zero. Its excess loss over the actual \(1_B\) is bounded by the number of these skipped queries, whose expectation is at most \((T-Q)_+\). The mixture is well-defined and updated from observed fractional expert losses even when that hidden predictor used its default output.

For any baseline comparator in \(\mathcal H_0\), the two-interval regret bound is \(O(\sqrt{DT})\) on the realized sequence, against that same comparator. For the hidden comparator it is at most \(O(\sqrt{DT})+r_{\mathrm{pre}}\) plus the skipped-query debit. Thus it holds for the **best realized comparator**, without moving a minimum through an expectation. Combining with (13) gives the upper bounds in (1), capping by the trivial \(T\) guarantee.

The expected query count is at most \(Q\): on each before-discovery round the expected number of attempts is at most \(\lambda\), and actual queries are no more than attempts; in the subsequent rounds the expected weak membership query count is at most \(\min\{1,\lambda\}\le\lambda\), and search membership evaluations require zero calls. These cases are mutually exclusive within a round (the discovery prefix includes the anchor-discovery round). The expected bound thus holds for every adaptive adversary, not only in the hard distribution.

## 6. Optimization queries on the identical family

Agnostic ERM is qualitatively different. On any observed prefix, the exact empirical optimum over the known \(\mathcal H_0\) is available without queries: compare the loss of \(1_{B_0}\) with the all-zero loss minus the sum of the \(d\) largest positive empirical signed point counts (ignoring nonpositive counts). This is because choosing a sparse support adds the signed counts at precisely its selected point identities.

Choose at most \(\lfloor Q\rfloor\) evenly spaced prefix checkpoints, with maximum gap \(b=O(T/(1+Q)+1)\), including the gaps from time zero and to the final horizon. If \(Q\ge T\), use each round as a checkpoint; if \(Q<1\) the trivial bound suffices. Run the baseline learner until an ERM call on a checkpoint returns a concept whose literal empirical loss is strictly less than the computable optimum over \(\mathcal H_0\). This happens only when the returned concept is \(1_B\) and it must happen whenever \(1_B\) beats that optimum, since the oracle is a minimizing oracle on the entire labeled prefix even when it is inconsistent. Tie-breaking at equality is immaterial.

At the checkpoint just before discovery (or the final pre-horizon checkpoint if no discovery), \(1_B\) was not strictly better than the known baseline optimum. At any prefix ending at most \(b\) rounds later, the old best baseline comparator can increase its loss by at most \(b\) while the hidden comparator's loss cannot decrease. Hence the best baseline prefix loss is at most the hidden prefix loss plus \(b\). The same baseline learner regret bound applies to this entire realized prefix. Upon detection, restart and add the returned hidden concept as in Section 5.3. It is then freely evaluable. The two-interval argument proves (2) for full adaptive sequences, and needs neither an ERM tie-breaker assumption nor any learner knowledge of the hidden concept before strict improvement. Literal checkpoints, not sampling arguments, control the number of optimization calls.

## 7. Current primary-art comparison and boundaries

The following sources were checked before the proof and again against the final scope on December 29, 2026.

- Idan Attias, Steve Hanneke and Arvind Ramaswami, [Tradeoffs between Mistakes and ERM Oracle Calls in Online and Transductive Online Learning, arXiv:2506.00135v1](https://arxiv.org/abs/2506.00135) (NeurIPS 2025). The ordinary agnostic optimization-oracle model has an exponential-in-Littlestone-dimension lower bound for regret even with arbitrary finite query counts (Theorem 3.2); the transductive weak-oracle linear-query lower is Theorem 4.3. Neither gives the exponent \(D\) in the accuracy ratio for consistency decision or search, at fixed dimension.
- The same authors, [Regret-Oracle Complexity Tradeoffs in Agnostic Online Learning, arXiv:2605.07155v2](https://arxiv.org/abs/2605.07155v2) (revision November 25, 2026, NeurIPS 2026). Figure 1 and Theorem 4.5 display the gap between the dimension-dependent weak-consistency query upper and stronger optimization-oracle query lower; weak-consistency queries \(O(T^{d_{\rm VC}+1})\) suffice for a square-root-type regret upper with dimension-dependent constant. Theorem 5.1 gives a strong unrestricted-ERM lower \(\Omega(dT/Q)\) in the low-query range. Our lower is **not** a strengthening for that more powerful unrestricted oracle. It provides the degree-\(D\) necessity for both feasibility decision and consistent witness search, even given the full transductive context list, and a sharp decision/search tradeoff on a single common-dimensional family with a substantially faster agnostic optimizer. We do not replace their generic upper with our family-specific upper.
- Changlong Wu, [The Complexity of Oracle-Efficient Realizable Transductive Learning, arXiv:2611.28757v2](https://arxiv.org/abs/2611.28757v2) (November 24 revision). It establishes lower bounds with a stronger weighted-ERM oracle in realizable transductive learning, as a function of the number of hypotheses and the horizon. That is a different result, and we do not claim to improve it.
- Constantinos Daskalakis and Noah Golowich, [Is Efficient PAC Learning Possible with an Oracle That Responds ‘Yes’ or ‘No’?, COLT 2024](https://proceedings.mlr.press/v247/daskalakis24a/daskalakis24a.pdf), §2.3 and Appendix I. They distinguish weak consistency from the agnostic empirical-risk value oracle in the batch PAC model, including the difficulty of inferring the optimum from feasibility calls alone. Their Appendix I gives multiclass and regression oracle lower bounds, rather than the agnostic binary online dimension-dependent tradeoff established here.
- Earlier [Assos, Attias, Dagan, Daskalakis and Fishelson, Online Learning and Solving Infinite Games with an ERM Oracle, COLT 2023](https://proceedings.mlr.press/v195/assos23a.html) supplies the consistent-oracle model and realizable-to-agnostic baseline. The oracle names here have been spelled out explicitly because the ability to optimize even unrealizable datasets is the central distinction.

The proof is unconditional in the stated exact oracle model. It is not a cryptographic hardness result, a computational lower on numerical optimization, a lower for unrestricted agnostic ERM, or a claim that every class of dimension \(D\) is hard. There is no measured GPU or LLM improvement. The actual payoff is a dimension-dependent information barrier and a sharp three-level oracle separation for a concrete structured family, not a change to the unrestricted matrix-multiplication exponent.

## Reproduction

The companion standard-library verifier uses physical finite concept classes, exact ternary query checks, exhaustive finite posterior/coupled executions, literal anchor sampling counts, a failure-tree recursion, sparse projection and comparator checks, and exact checkpoint tests. Its JSON reports assertion counts separately from the actually evaluated exact dynamic-programming states. Run `bash replay.sh` after checking `SHA256SUMS`. These finite controls test the displayed formulas and algorithms; the mathematical generalizations are proved separately above.

## Independent reproduction and scope note

The original manifest was checked and exact default Python replay independently reproduced the recorded evidence byte-for-byte. The ledger records 3,394,868 exact controls/counters; these finite checks supplement the proof. The complete upper/lower query-regret tradeoff is for the constructed family; the generic statement is a necessary oracle-query lower bound, not a general matching upper. The verifier also reports 181,384 exact adaptive failure/residual DP states separately.
