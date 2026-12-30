# Sharp classwise noisy-online learning for every noise level

The classical log-horizon clean-mistake guarantee under a fixed nonzero noise rate leaves a large gap when the noise rate itself tends to zero or to one half. We obtain the complete noise, horizon, and cardinality curve for every fixed Littlestone rank, for **each** nontrivial class rather than just a worst-case family. The two mechanisms are different: low-noise confidence elimination with a rank witness and a hindsight-safe countable master; near-fair-noise causal sampled covers with likelihood aggregation. This is purely mathematical online binary classification, not a practical model or hardware claim.

## 1. Statement

Let $H$ be a nontrivial total binary class of finite ordinary Littlestone dimension $d\ge1$, of cardinality $N\in\{2,3,\ldots,\infty\}$. A single target $h\in H$ is fixed. At each time the context is presented before prediction; the learner sees only the noisy label
\[
Y_t=h(x_t)\oplus Z_t,\qquad Z_t\ \text{i.i.d. Bernoulli}(\gamma),
\]
where the flips are independent of target, learner's randomness, and all prior events and the present context/prediction. Contexts may be chosen adversarially, depending on the target and past feedback and actions, but not the fresh flip. The true mistake is measured against $h(x_t)$. This is fixed iid binary symmetric noise, **not** conditionally changing Massart noise.

For $0<\gamma<1/2$ write
\[
D=(1-2\gamma)\log((1-\gamma)/\gamma)>0,\quad a=\min(1,D),
\quad L=\min\{\log(eN),\log(e+Ta)\}.
\]
Interpret $\log(eN)=\infty$ for an infinite class. The optimal expected cumulative true mistakes, uniformly for **every** such $H$, satisfy
\[
\boxed{M_T(H,\gamma)=\Theta_d\left(\min\{T,\ 1+L/D\}\right).} \tag{1}
\]
Constants may depend on $d$ only, not the class, its cardinality, the rate, or the horizon. For all small noise rates $0\le\gamma\le 1/4$ a **single anytime algorithm not knowing $\gamma$ or $T$** attains the claimed upper (the case $\gamma=0$ has order one for fixed $d$). For $\gamma\ge1/4$ our other algorithm uses the known iid rate, but does not need the horizon. These results also hold for countably infinite or arbitrary nonempty domains/classes; algorithms are information-theoretic, not asserted computable. For the upper we give deterministic fractional predictions or randomized realizations independent of the present flip. The lower uses only fixed context sequences and iid flips.

At $\gamma=0$ the standard noiseless Littlestone result gives $\Theta(\min(d,T))$, and at $\gamma=1/2$ exact minimax $T/2$ is attained and necessary for a nontrivial class. A singleton class has zero true mistakes at every rate. No claim is made of sharp joint growing-$d$ dependence: the low-noise upper below is $O(2^d(1+\min\{\log(eN),d\log(e+T)\}/D))$. The near-half upper has an absolute-constant bound $O((1+\min\{\log N,d\log(e+TD)\})/D)$, clipped by $T$. A product lower is given in Section 5.

Thus if $d$ is fixed and $H$ infinite, at every fixed $\gamma\in(0,1/2)$ the true-mistake rate is logarithmic in $T$, whereas if $\gamma=T^{-c}$ for a fixed $c>0$ the number of mistakes is bounded in $T$. Near one half the log is $\log(e+T(1-2\gamma)^2)$, not $\log T$, and the linear regime is reached when $T(1-2\gamma)^2=O(1)$. For a fixed finite class the rate saturates at the cardinality-dependent noise scale, uniformly for arbitrary horizons.

## 2. Low noise: monotone confidence classes and their rank witnesses

The usual binary SOA chooses the label with higher rank of the corresponding version-space restriction, with fixed ties. A disagreement with a physical $h$ still in the version space lowers the rank if we restrict to that true label. Thus, for any context sequence of length $T$, there is an exact deterministic sequential cover of $H$ of size
\[
K_T\le \sum_{j=0}^{\min(d,T)}\binom Tj\le (T+1)^d.
\]
Use codes of at most $d$ prescribed indices; execute SOA without updating except flipping its prediction and restricting to that opposite label at each index in the code. The actual target is tracked by flipping precisely at its disagreements with the unflipped predictor. Rank drops on each such flip. Invalid codes can switch to any fixed binary predictor. These experts' predictions are causal in contexts, and a code selected after a realized context path can exactly match any fixed physical $h'$ along that path. This elementary cover is known; here it is used only to certify a uniform noise event.

For any comparator $g$ and true $h$, let $n_t(g)$ be their number of disagreements through time $t$ and $b_t(g)$ the number of iid flips on those disagreements. Their observable cumulative loss difference is
$L_t(g)-L_t(h)=n_t(g)-2b_t(g)$.
For $0<\gamma\le1/4$ let
\[
\kappa=\operatorname{kl}(3/8\,\|\,\gamma)>0 .
\]
This is within absolute constant factors of $D$: for $\log(1/\gamma)$ large use
$\kappa\ge(3/8)\log(1/\gamma)-\log2$,
and on the remaining bounded interval Pinsker's inequality gives a positive absolute lower bound because $3/8-\gamma\ge1/8$. The upper $\kappa\le\log(1/\gamma)$ follows directly from the Bernoulli KL formula, and $D\asymp\log(1/\gamma)$ on this range. For a fixed causal comparator, the disagreement indicator is predictable before the fresh flip. For
$\lambda=\log((3/8)(1-\gamma)/((5/8)\gamma))>0$,
\[
\exp\{\lambda b_t-\log(1-\gamma+\gamma e^\lambda)n_t\}
\]
is a nonnegative martingale even for adaptively presented contexts. At a prefix with $n_t\ge k$ and $b_t\ge(3/8)n_t$ it is at least $e^{\kappa k}$. The maximal inequality therefore bounds the probability of any such prefix by $e^{-\kappa k}$.

Use the union bound either over the $N$ actual hypotheses (if finite, for every time) or over the finite exact context code bank for the horizon $T$. The latter argument is uniform over all physical comparators and all prefixes of the realized context path: exact tracking on the entire path also tracks every prefix. Let $K_*$ be the smallest positive integer such that for every physical $g$ and every relevant prefix with $n_t(g)\ge K_*$ we have
\[
L_t(g)-L_t(h)> n_t(g)/4. \tag{2}
\]
Then with $Q=\min(N,K_T)$ on horizon $T$ (or $Q=N$ for infinite time and finite class),
\[
\Pr(K_*>k)\le\min(1,Qe^{-\kappa k}),\quad
\mathbb E K_*\le C(1+\log(eQ)/\kappa). \tag{3}
\]
For a finite horizon $K_*\le T+1$ automatically; for finite $N$ over infinite time it is finite almost surely by the displayed tail. At zero noise take $K_*=1$. The proof uses only independent fixed-rate flips; a candidate's predictions may depend on the past, but its current prediction is available before the fresh flip.

Fix an integer $K\ge1$. Define a monotone confidence learner $A_K$ as follows. Start with $C_1=H$, predict SOA of $C_t$, and, after observing the label, permanently discard every surviving $f$ for which some physical $g\in H$ has at least $K$ past disagreements with $f$ and
\[
L_t(f)-L_t(g)> n_t(f,g)/4.
\]
All comparisons use data already received. In the definition, $g$ need not itself have survived. If the set is empty use any fixed prediction subsequently. If $K\ge K_*$, (2) ensures the true $h$ is never discarded, and every survivor before each round disagrees with $h$ on fewer than $K$ past contexts (otherwise compare it with $h$). In particular this is a single monotone family of subsets, not a fluctuating near-ERM set.

Here is the useful deterministic argument. Divide the rounds into consecutive intervals of constant rank $r$ of the monotone confidence class before prediction. On such an interval ending at round $b$, choose $2^r$ actual surviving hypotheses witnessing a full depth-$r$ tree in $C_b$ (a singleton for rank zero). On any earlier wrong SOA prediction in the interval the true-label restriction of the then-current class has rank strictly less than $r$. The final witness bank is contained in that class by monotonicity; therefore at least one of its members also disagrees with the truth at that context, or else that restriction would contain the full witness. Each of these final surviving witnesses disagrees with the target on fewer than $K$ contexts before round $b$. There are at most $2^r(K-1)$ such wrong rounds before $b$, and at most one more at $b$. For rank zero the predictor is the retained target and no mistake occurs. Summing ranks (each occurs at most once) yields the pathwise bound
\[
M_T(A_K)\le (2^{d+1}+d)K\qquad (K\ge K_*). \tag{4}
\]
No estimate of the number of discarded hypotheses or their cardinality is needed.

## 3. Hindsight-safe anytime aggregation of confidence scales

It is important not to convert a rare exclusion of the truth to a loss of order $T$ with a horizon-dependent confidence parameter. Instead run the countably many learners $A_{2^j}$, $j=0,1,\ldots$, with normalized prior $\pi_j=2^{-j-1}$, and use ordinary exponential weights on their **observable** binary mistakes with learning rate $u=\log(4/3)$ (equivalently, multiply a mistaken expert's weight by $3/4$). The learner predicts the mixture of their binary labels. This one algorithm needs neither $\gamma$ nor $T$ for $0\le\gamma\le1/4$.

Write $w_{j,t}=\pi_j e^{-u L_t(A_{2^j})}$, $W_t=\sum_j w_{j,t}$, $W_0=1$, and let $p_t$ be its current mixture probability of a clean mistake. With true clean target $h$, put $\Phi_t=W_t e^{uL_t(h)}$. Conditional on the history and current context, the expectation of the one-step potential ratio is
\[
\mathbb E[\Phi_t/\Phi_{t-1}|\text{past},x_t]
=1-p_t+p_t((1-\gamma)e^{-u}+\gamma e^u)
\le 1-c_0p_t
\]
for the fixed positive absolute $c_0=1-\tfrac34\cdot\tfrac34-\tfrac14\cdot\tfrac43=5/48$. The identity uses the same iid noisy label for the whole expert bank. Conditional Jensen and $\log(1-c_0p)\le-c_0p$ show $c_0\mathbb E M_T\le-\mathbb E\log\Phi_T$. All countable sums converge (weights nonnegative bounded by priors, and the per-round observable loss is at most one).

On **every path**, simultaneously for every $j$,
\[
\log\Phi_T\ge\log\pi_j-u[L_T(A_{2^j})-L_T(h)]
\ge\log\pi_j-u M_T(A_{2^j}).
\]
The second inequality is pathwise since observable loss difference is zero if predictions agree with the clean target and at most one otherwise. Choose in hindsight the smallest $j$ with $2^j\ge K_*$; then $2^j<2K_*$ unless $K_*=1$, and $\log(1/\pi_j)=O(K_*)$. Combining (3),(4) gives
\[
\mathbb E M_T\le O\big(2^d(1+\log(eQ)/\kappa)\big). \tag{5}
\]
The selection depends on the noisy path, but no conditional-independence assertion about the selected expert is used: the comparison was pathwise before taking expectations. This is what permits an anytime finite-class bound even with rare misleading noise histories. On finite horizon $\log(eQ)\le O(\min(\log(eN),d\log(e+T)))$ and $a=\min(1,D)$ is bounded below by an absolute positive constant for $\gamma\le1/4$. Thus (5), together with the trivial horizon bound, gives the low-noise part of (1). For $\gamma=0$ the same master remains order one at fixed $d$, or ordinary SOA gives the usual noiseless bound if the rate is known.

## 4. Near-fair noise: causal ordinal sampling and nominal likelihood

For $1/4\le\gamma<1/2$, set $\Delta=1-2\gamma$. Then $\Delta\in(0,1/2]$, $D=\Delta\log((1+\Delta)/(1-\Delta))$ satisfies $2\Delta^2\le D\le(8/3)\Delta^2$ by integrating $2/(1-z^2)$, and $D<1$. A fixed expert which predicts a physical label $e_t$ is interpreted as the noisy Bernoulli law with parameter $\gamma+\Delta e_t$. Relative to the true target's noisy law, the conditional expected log-loss difference for a predictable expert is precisely $D$ times the clean disagreement indicator. We will use an approximate causal cover of the target whose expected disagreement is of order $d/D$, not $T$.

Independently draw a Bernoulli mask bit of probability $p=D$ **after** the present context is supplied. Do not reveal future bits to the learner or to the context adversary. Number sampled rounds by their ordinals. Define a countable bank of SOA codes indexed by finite sets of at most $d$ positive integer ordinals. A code follows its current version-space SOA, except on sampled rounds whose ordinals belong to the code: there it predicts the opposite label and restricts to that label. As before invalid codes use an arbitrary fixed predictor thereafter. All bank experts are defined causally, without knowing the future mask or horizon. There is a hindsight-selected code that tracks the true target by flipping whenever a sampled round has an unflipped disagreement with it. Its state retains $h$, so at most $d$ flips are used. Its actual present prediction agrees with the causal tracking procedure using the true $h$, current context, and currently sampled bit, regardless of the yet-unseen remainder of the chosen code.

Let $E_t$ be the unflipped disagreement at time $t$ in this target-tracking simulation. It is determined before the independent current mask; the context can depend on previous actions and feedback but has already been supplied. Hence
\[
p\,\mathbb E\sum_t E_t=\mathbb E[\#\text{sampled disagreements}]\le d,
\qquad
\mathbb E D_T(e_*,h)\le d/p. \tag{6}
\]
Here $D_T$ denotes the number of clean prediction disagreements, not the KL scalar $D$. This remains valid with adaptive contexts because ordinal codes never access future mask bits.

Give all codes a fixed prior as follows: draw a count $k$ uniformly from $\{0,\ldots,d\}$ and then $k$ independent positive integer indices with law $\rho(j)=1/(j(j+1))$; sort and remove duplicates. Every code $I$ has probability at least $(d+1)^{-1}\prod_{j\in I}\rho(j)$. With $U$ sampled rounds through the horizon, the target tracking code has
\[
-\log\pi(I_*)\le\log(d+1)+2d\log(U+1),\qquad
\mathbb E[-\log\pi(I_*)]\le\log(d+1)+2d\log(1+Tp).
\]
The latter is Jensen's inequality, since the independent mask count has mean $Tp$. No truncation or high-probability mask-size cap is needed.

Run Bayesian log-loss aggregation of their nominal Bernoulli laws and let $\hat q_t\in[\gamma,1-\gamma]$ be the resulting probability of noisy label 1. Predict the clean label according to which side of $1/2$ it lies. On every path the cumulative nominal log loss of the mixture is at most the loss of any code plus its negative log prior. This is the usual telescoping log-mixture identity, valid also for causal expert predictions depending on previously received contexts and feedback. Choose the code tracking the actual true target. Despite its hindsight index, its current prediction equals the predictable tracking procedure described above (before the fresh independent flip), and hence its **expected** excess nominal log loss over the true channel is $D\mathbb E D_T(e_*,h)$. By (6), the prior bound and $p=D$,
\[
\mathbb E\sum_t \operatorname{kl}(\gamma+\Delta h(x_t)\,\|\,\hat q_t)
\le d+\log(d+1)+2d\log(1+TD). \tag{7}
\]
The left equality with expected excess log loss is conditional on the present context, mask and mixture and uses the fixed iid noise channel. Whenever the thresholded clean prediction is wrong, $|\hat q_t-(\gamma+\Delta h(x_t))|\ge\Delta/2$, so Pinsker's inequality charges at least $\Delta^2/2$ to the corresponding KL. This proves an anytime upper $O(d\log(e+TD)/D)$. With finite $N$, Bayesian aggregation of the physical hypotheses themselves gives the cap $O(\log N/D)$ by the same individual regret identity and threshold bound. One may combine the two predictive mixtures with equal prior weight, if desired, to incur at most one additional log-loss bit and keep the minimum and the horizon-free construction. Finally the trivial always-fair guess bounds true mistakes by $T/2$. This proves the near-half upper in (1). We do not extrapolate (7) to unknown variable noise rates: the factor $D$ for approximate target code mismatches relies on the fixed iid channel.

## 5. Classwise lower and cardinality

The star number $s$ of a total binary concept class is the largest size of a finite set of points $x_1,\ldots,x_s$ with a center $h_0\in H$ and alternatives $h_i\in H$ that differ from $h_0$ only at $x_i$ on that set. We use the newly available cardinality theorem of *Shattering, Stars, and Thresholds*, [arXiv:2612.37345v1 Theorem 3 and §3.5](https://arxiv.org/html/2612.37345v1#S3.SS5):
for finite $H$, $N\le1+s+\cdots+s^d\le(1+s)^d$. Thus $s\ge N^{1/d}-1$; for infinite $H$ of finite rank, apply the same bound to arbitrarily large finite subclasses to obtain infinite $s$. Hanneke's earlier [COLT 2024 Theorem 6](https://proceedings.mlr.press/v247/hanneke24a.html) already establishes the infinite-class consequence and the weaker finite relation $sd\ge\log_2N$. Neither cardinality theorem is new here.

First, a repeated two-hypothesis comparison gives $c\min(T,1+1/D)$ true mistakes for every nontrivial $H$. Choose a context where two hypotheses disagree and let either be true with probability one half. Before predicting on repeat number $t$, the two feedback laws on the previous $t-1$ observations have KL $(t-1)D$. For $t-1\le 1/(8D)$ their total variation is at most one quarter by Pinsker, hence even the Bayes probability of a clean mistake is at least $3/8$. The first prediction always has error one half, including when $D$ is large.

For the logarithmic term use a physical star of size $M\le s$. Transform the baseline labels $h_0(x_i)$ to zero, which does not change the iid noise. The alternatives on these points become point-indicator targets. Give a learner even this star structure; choose one of the $M$ alternative targets uniformly. Present the points in $M$ consecutive blocks, each point repeated $k$ times, and then pad with any context. Both the context order and all repetition counts are fixed before the flips. At the start of block $i\le M/2$, conditional on any previous observed labels the posterior probability of target $i$ is at most $1/(M-i+1)\le2/M$, because all as-yet-unseen alternative targets have identical observed-label likelihood on previous blocks. Learner's private random bits add no information to this posterior. Its odds of target $i$ are at most $4/M$ for $M\ge4$. While observing this block its odds are multiplied by the likelihood ratio between the positive and negative BSC label laws.

Under target $i$, after $\ell$ previous labels in the block let their likelihood ratio be $A_\ell$; then $\mathbb E\log A_\ell=\ell D$. Also
$\mathbb E(\log A_\ell)_-\le1/e$, since under the negative label law the integrand is $A_\ell\log(1/A_\ell)$ on $A_\ell<1$. Thus $\mathbb E(\log A_\ell)_+\le \ell D+1/e$. If $M\ge64$ and $kD\le(\log M)/16$, Markov's inequality yields
\[
\Pr_{i}(\log A_\ell>\log(M/8))
\le\frac{\ell D+1/e}{\log(M/8)}<1/2\quad(\ell<k).
\]
On the complementary event posterior odds are at most one half, so the Bayes clean predictor predicts the negative baseline, incurring a true mistake on this positive block. The maximal bound holds regardless of previous labels by iid independence. At least half the target indices are in the first half, up to a universal rounding constant. Consequently every learner's expected true mistakes averaged over target and noise are at least $c k$; a fixed target then achieves at least this average. This argument applies also to randomized prediction policies, and uses no adaptive adversary. It is valid uniformly in $\gamma$, including noise tending to zero or one half.

To obtain the claimed scaling, put $a=\min(1,D)$ and $A=Ta$. Choose $M=\min(s,\lfloor\sqrt A\rfloor)$ when this is at least 64, and $k=\lfloor (\log M)/(16D)\rfloor$ when it is positive. For large $A$ the budget fits: $Mk\le(\sqrt A\log A)/(32D)\le A/a=T$, as $\log A\le32\sqrt A$ and $a\le D$. When $L=\min(\log(eN),\log(e+A))$ is larger than a suitable constant depending only on $d$, $M\ge64$ and $\log M\ge c_d L$, by the cardinality theorem and the square-root choice. If $L/D$ is also larger than a suitable constant depending only on $d$, the floor gives $k\ge c_d L/D$, otherwise the repeated two-hypothesis lower suffices. If $L$ is bounded, that same binary lower supplies a constant depending only on $d$ times the clipped expression. These cases prove
$M_T(H,\gamma)\ge c_d\min\{T,1+L/D\}$ for every nontrivial finite-rank class. All floor, small-horizon and noise endpoint cases are thus covered.

For growing $d$, use independent copies of the rank-one class of all point indicators on disjoint blocks (optionally with all-zero), and present each component for $\lfloor T/d\rfloor$ rounds. The product class has rank $d$: a complete tree of depth $d$ can query one point from each component, and the individual one-mistake SOAs combine to give at most $d$ realizable mistakes. A uniform independent star target in every component and its iid flips give the above lower separately in each component even after seeing the other components' data. With $d'=\min(d,T)$ this gives
\[
\Omega\left(d'\min\left\{T/d',\,1+\frac{\log(e+(T/d')\min(1,D))}{D}\right\}\right)
\]
for the worst class of rank at most $d$. This is not a claim that the exponential rank dependence of (5) is sharp.

## 6. Prior work and exact verification

The direct classical comparison is Ben-David, Pál and Shalev-Shwartz, *Agnostic Online Learning*, COLT 2009, [Theorem 3 and §4.3](https://david.palenica.com/papers/agnostic-online/agnostic-online.pdf): they prove the true-mistake upper $\min(\log N,d\log T)/(1-2\sqrt{\gamma(1-\gamma)})$ and show lower bounds for the exactly-$k$-positives class for fixed noise rate, explicitly leaving general-class lower bounds open. Their finite and infinite upper bounds are not uniform-sharp in $\gamma$ at either extreme. We credit their elementary exact rank code construction. Wu, Grama and Szpankowski, *Information-theoretic Limits of Online Classification with Noisy Labels*, [NeurIPS 2024](https://proceedings.nips.cc/paper_files/paper/2024/hash/cea5ebedc384c5f4b4ef6b6eb29c197f-Abstract-Conference.html) and their [ALT 2024 predecessor](https://arxiv.org/abs/2309.01698), study much more general unknown noise kernels and finite-class Hellinger bounds up to logarithmic cardinality factors. Their general noise guarantees and reductions to conditional distribution estimation are not claimed new here; the present theorem is narrower in noise model but gives the full fixed-rank cardinality/horizon/noise curve, including rates where the classical Hellinger denominator remains order one or the old $\log T$ is too large. The 2024 and December 2026 star/cardinality theorems are explicitly credited in Section 5. Searches for all-noise, Littlestone and noisy-online 2025–26 direct comparators did not identify an equal-scope statement. We do not claim new results on actual noisy training, privacy, oracle learning, conditional Massart noise, general kernels, or hardware.

The attached deterministic exact verifier uses standard-library integer and rational arithmetic, checking confidence rank witness and survivor bounds on actual finite classes, conditional Bernoulli exponential inequalities, the countable-master hindsight potential, causal ordinal masks and their actual tracking errors, likelihood/posterior identities and finite-star lower examples. These checks complement the proof, not replace it. Run bash replay.sh to regenerate an identical JSON.
