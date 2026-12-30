# First-order online learning for arbitrary bounded full-information games

Candidate theorem, 30 December 2026. Information-theoretic result. No training, hardware, runtime, privacy, or partial-feedback claim.

## 1. Statement and comparison

Let $H\ne\varnothing$ be a class of functions from $X$ to the action set $Z$, with outcomes $y\in Y$ and a loss $\ell:Y\times Z\to[0,1]$. After seeing $x_t$, the learner plays a distribution over actions, then sees the entire outcome $y_t$. Expected losses below are conditional on this distribution; an adversary may use the mixed action but not its current random draw. Let $D_\gamma=\mathrm{SM}_\gamma(H,\ell)$ be the sequential minimax dimension of Raman, Subedi and Tewari (ALT 2025, Definition 8). At $\gamma=0$, use their *strict* gap convention. All positive scales use gap at least $\gamma$.

Define the pointwise comparator envelope $m(x,y)=\inf_{h\in H}\ell(y,h(x))$, residual losses $g_h(x,y)=\ell(y,h(x))-m(x,y)$, and $G_*=\inf_{h\in H}\sum_t g_h(x_t,y_t)$. This residual is nonnegative and may be much smaller than the best hypothesis's total loss. Subtracting the envelope leaves regret unchanged. Write $\alpha=\inf\{\beta>0:D_\beta=0\}\in[0,1]$, allowing $\beta>1$. Let $R_r(T)$ be minimax expected regret for sequences of length at most $T$ with $G_*\le r$ (and $r=\infty$ means unrestricted). The announced parameters may be used.

**Theorem A.** With an absolute constant $C$,
$$
R_r(T)\le \min\left\{\alpha T,\ C\inf_{\gamma>0:D_\gamma<\infty}
[\gamma T+D_\gamma+\sqrt{D_\gamma(\min(r,\alpha T)+\gamma T)}]\right\}. \tag{1}
$$
In the expression for a zero dimension, the bound is just $\gamma T$. The first term always applies. If $D_0=d<\infty$, a single horizon- and budget-independent learner obeys, on every finite sequence,
$$
\sum_t \mathbb{E}_{z\sim p_t}\ell(y_t,z)-\inf_h\sum_t\ell(y_t,h(x_t))
\le C(d+\sqrt{d G_*}). \tag{2}
$$
For $d=0$ the regret is nonpositive. This guarantee is for predictable mixed-action loss on every actual data path, hence also for expected sampled regret under nonanticipating adaptive feedback.

**Theorem B.** Over all abstract games with $D_\gamma\le d$ for $\gamma>0$ and $D_\gamma=0$ for $\gamma>\alpha$, where $d$ is a positive integer and $0<\alpha\le1$, the worst-case $R_r(T)$ has order
$$
\min\{\alpha T,\ d+\sqrt{d\min(r,\alpha T)}\}. \tag{3}
$$
There are already finite games with full set-valued feedback, dimension exactly $d$ up to a scale in $[\alpha/2,\alpha]$ and zero above it, attaining this lower bound up to absolute constants. Lower sequences can be chosen obliviously and obey the comparator budget on every path. This includes the horizon-free first-order worst-class order in (2). Section 6 proves a stronger all-profile frontier, matching the worst-class envelope up to a power of a logarithm.

**Theorem C.** For every nonincreasing upper profile $D$, the worst-case minimax regret over all games with actual sequential minimax dimension bounded by $D$ is, within a factor $O(\log^{3/2}(2+T))$, the supremum of the plateau rates in (3) over every scale $\alpha=\gamma$ and $d=D_\gamma$. The entire first-order profile exponent is therefore determined. Section 6 proves this, including the general power-profile phase transition at $p=1$.

Direct prior gate (30 December 2026): [Raman, Subedi and Tewari, ALT 2025](https://www.ambujtewari.com/research/raman25unified.pdf), Definition 8, Theorem 11, Algorithms 1 and Section 4.3; [arXiv 2307.03816v2](https://arxiv.org/abs/2307.03816), latest listed revision February 2024. Their general upper rate includes a square root of the horizon times $D_\gamma\log T$, and does not give (1), (2), or the new all-profile theorem. [Unique Subedi's 2026 thesis](https://www.ambujtewari.com/theses/Unique_Subedi_Thesis_2026.pdf), Section 4.4, Theorem 20 (PDF page 89), directly retains the same general upper and threshold-time cover construction. The key rank-drop prediction is their MRSOA, which we use. [Ashkezari and Ben-David, arXiv 2610.32339v1 (October 23, 2026)](https://arxiv.org/html/2610.32339v1), Sections 5–7, gives the optimal ordinary multiclass rate by one-sided fractional covers, a finite expert minimax game and localized chaining. We use this architectural idea, with a different threshold- and loss-weighted cover, envelope shift, empirical variation bounds and a first-order chain. Their result is for single correct labels and a fixed horizon, not arbitrary bounded losses or the first-order residual rate. [Filmus, Hanneke, Mehalel and Moran, COLT 2023](https://proceedings.mlr.press/v195/filmus23a/filmus23a.pdf), Theorem 47 and Section E.4 gives the familiar optimal binary $k$-realizable rate via bounded-depth randomized Littlestone trees. Theorem 48 and its discussion address adaptation in that binary problem. We do not claim new binary fixed-budget rates. [Raman, Subedi and Tewari, COLT 2024](https://proceedings.mlr.press/v247/raman24b/raman24b.pdf), Theorem 15 treats agnostic full set-valued feedback. The earlier [public measure-shattering profile correction](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/0274be8e/results/sharp-measure-shattering-profile-correction) gives realizable lower banks; the new stopped-noise lower below is separate. Searches for sequential minimax dimension plus first-order, small-loss, and fractional covers, including arXiv/GitHub and 2025–26, found no equal-scope general result. No assertion about partial witness feedback.

## 2. A loss-weighted randomized cover

For a fixed scale $\gamma$ with finite dimension $d=D_\gamma$, write $d(V)=\mathrm{SM}_\gamma(V,\ell)$ for nonempty $V\subset H$. Given $V,x$, there exists a prediction measure $p(V,x)$ such that every nonempty threshold slice
$$
V_{y,\theta}=\{h\in V:\ell(y,h(x))\le\theta\}
$$
with $p\ell(y)\ge\theta+\gamma$ has rank below $d(V)$. Otherwise attach a depth-$d(V)$ subtree at every possible prediction measure to obtain depth $d(V)+1$, a contradiction. At $\gamma=0$ replace the gap by strict $p\ell(y)>\theta$, exactly as in the definition. Set $d(\varnothing)=-1$; empty slices will not be used. Fix one such $p$ for every $(V,x)$.

We work with expert surrogate losses
$$
 f(p;x,y)=(p\ell(y)-m(x,y))_+ .
$$
They lie in $[0,1]$. If the learner mixes expert distributions with weights $w_i$, its actual residual loss is at most $\sum_i w_i f_i$, since each expert residual is at most its surrogate. For any $h$, the positive deficit against $g_h$ is exactly $(p\ell(y)-\ell(y,h(x)))_+$. This is why subtracting the envelope and clipping the expert residual causes no problem, even for an improper prediction better than every hypothesis.

Fix public integer grids $J_t=2^t$, so $\delta_t=1/J_t$ and $\sum_t\delta_t\le1$. In state $V$ after outcome $y$ at time $t$, an eligible grid index $j\in[1,J_t]$ has threshold $\theta=m(x,y)+j/J_t\le1$, nonempty slice, and $p\ell(y)\ge\theta+\gamma$ (strict for scale zero). If selected, replace $V$ by the slice. Every update drops rank; a deterministic adviser can specify at most $d$ time-index pairs $(t,j)$ and attempt the indicated update, skipping an ineligible one. All other times it keeps its state. There are finitely many advisers for a finite horizon, even for arbitrary $X,Y,Z,H$. All aspects of the threshold computation are information-theoretic; this is not an efficient algorithm claim.

For a fixed rate $0<\lambda\le1/2$, also define a seeded adviser. At each time use an independent uniform seed in $[0,1]$, allocate probability $\lambda/J_t$ to each eligible index, and otherwise do not update. The seed sequence is chosen before the data. Its law on prediction paths defines an analysis prior; it need not assign fixed weights to the deterministic time-index advisers on all data histories. For each fixed seed, the prediction at time $t$ depends only on past outcomes and the current instance; the update uses the current outcome afterward. On every path the state and prediction are among the finite deterministic repertoire at that history. This distinction matters for the minimax step.

Fix a data sequence and $h$ with $\sum g_h\le r_0$. As long as $h\in V$, call an eligible threshold good when its slice contains $h$. Let $q_t$ be the number of good indices divided by $J_t$, if we take the hypothetical no-update prediction at that step. The total eligible index mass is at most $f_t$, and
$$
(f_t-g_{h,t})_+\le \gamma+\delta_t+q_t. \tag{4}
$$
Indeed, the good indices are precisely the available grid points at or above the loss of $h$ and at or below $p\ell(y)-\gamma$ (with a strict last endpoint at zero scale). Nonemptiness and rank drop are then automatic. Counting these points gives (4), including the missing grid point at $m$. Bad eligible index mass is at most $g_{h,t}$, though the proof only needs the total mass bound.

Let $a=\gamma T+1$, $s\ge d\ge1$, and $s_0=s/d$. Build a finite tree of good update paths. Starting at a prefix after an update, look ahead along the no-update trajectory. If its remaining good mass is below $s_0$, stop with the no-more-updates leaf. Otherwise take the first consecutive interval whose good mass reaches $s_0$. Branch at every good threshold in that interval, with the update at its indicated time and no update before it. Each branch has good mass at most $s_0+1$ up to the update. Each update keeps $h$ and drops rank. At depth $d$ no further good mass exists. For a shorter terminal path, the final no-update part has mass below $s_0$. Thus every leaf has
$$
F_h=\sum_t(f_t-g_{h,t})_+\le a+s+d,\qquad
\sum_t f_t\le r_0+a+s+d. \tag{5}
$$
Every full leaf probability includes the no-update factors. Since $-\log(1-\lambda f_t)\le2\lambda f_t$, their product is at least $\exp[-2\lambda(r_0+a+s+d)]$. The sum of the update factors alone over the outgoing edges of each internal node is at least $\lambda s_0$; counting disjoint seed events, a tree of depth at most $d$ has total such product at least $(\lambda s_0)^d$ when $\lambda s_0\le1$. This follows by induction from the leaves upwards and does not require equal depths.

Choose $\lambda=d/[2(r_0+a+s+d)]$. The prior $\nu_s$ on seeds then satisfies, for *every* data path and comparator with residual loss at most $r_0$,
$$
\nu_s\{F_h\le a+s+d\}\ge e^{-d}\left[\frac{s}{2(r_0+a+s+d)}\right]^d. \tag{6}
$$
This is the loss-weighted fractional cover. It avoids paying through the horizon for either skipped mistakes or discretized thresholds. Uniformly choosing a time and a threshold would not give (6).

## 3. Finite-game duality and empirical-variation chaining

For $\beta>\alpha$ take the rank-zero prediction of scale $\beta$ as an extra adviser. Its surrogate loss is at most $\beta$ for every outcome, by the rank-drop property and the definition of $m$. For $\beta>1$ any distribution works. Restrict data paths to those with $G_*\le r$, allow stopping at any earlier round, and use the finite expert repertoire of Section 2 including this extra adviser. At each history the learner may mix that repertoire.

The value of this game with surrogate losses and terminal payoff $-G_*$ is the supremum of the following dual values. An adversary chooses the next instance, then a finite-support distribution of the next outcome before seeing the learner's response; conditional on the public past and this instance, let
$$
b_t=\min_e\mathbb E_t f_{e,t}, \qquad B=\sum_t b_t.
$$
The dual payoff is $\mathbb E[B-G_*]$. To verify the statement, use backward induction on the remaining rounds. At an instance with a legal next outcome, the one-step expression minimizes over a finite simplex and maximizes over legal outcomes the linear mixture loss plus the continuation value. Separation of a compact simplex from finitely many conflicting halfspaces, or finite-dimensional minimax on finite subsets of outcomes followed by compactness, exchanges these operations with supremum over finite-support outcome laws. Approximate each supremum over instances and distributions and recurse. All values are bounded for fixed horizon. The stopping option has terminal payoff $-G_*$. Legal outcomes are those whose prefix remains within the comparator residual budget; any prefix of a legal sequence is legal. Thus the finite-support dual trees with arbitrarily small value error suffice; no compactness of the original prediction space is required. The actual residual loss is bounded by the surrogate mixture loss. A near-optimal deterministic mixed-action policy therefore gives the primal guarantee on all paths. In this analysis unused rounds after a stop can be padded with zero losses.

Always $B\le\beta T$. Define $r_0=\min(r+1,\beta T)$, using $\infty+1=\infty$. Only comparators $h$ with $G_h=\sum g_h\le r_0$ and $D_h=B-G_h\ge0$ need consideration. Indeed if $B-G_*>0$, take hypotheses with $G_h\downarrow G_*$ (not necessarily monotonically) eventually satisfying these constraints; limits suffice. If it is nonpositive no bound is needed. The shift by one is harmless for $d\ge1$ and avoids assuming the infimum is attained.

For the conditional outcome laws of this dual game, fix any predictable adviser or difference of two advisers, with scalar loss or loss difference $c_t\in[-1,1]$. Then
$$
\mathbb E\exp\!\left[\rho\sum_t(\mathbb E_t c_t-c_t)-2\rho^2\sum_t|c_t|\right]\le1,\quad 0<\rho\le1/4. \tag{7}
$$
For one step, $e^{-\rho c-2\rho^2|c|}\le1-\rho c$ by $\log(1+v)\ge v-v^2$ for $|v|\le1/4$. The conditional expectation of the exponentiated step is at most $e^{\rho\mathbb E_t c}(1-\rho\mathbb E_t c)\le1$. Iteration proves (7). Importantly its variance term is the observed absolute difference, not a bound proportional to $T$.

Set $R=r_0+a+d$, $s_j=R2^{-j}$ for $j=0,\ldots,J$, where $J$ is the largest integer with $s_J\ge a+d$. Thus $s_J<2(a+d)$, and $J\le\log_2(R/d)$. Use the cover prior $\nu_j=\nu_{s_j}$. For every comparator under consideration, its good set $\mathcal{G}_j$ in (6) has prior mass at least $\pi_j=\exp[-4d(j+1)]$. All its good advisers satisfy $F_h\le2s_j$ and total surrogate loss $L_e\le r_0+2s_j\le3R$.

Write $Z_e=\sum_t(\mathbb E_t f_{e,t}-f_{e,t})$ and $A_j=32(d+u)(j+1)$ for tail parameter $u\ge0$. Use (7) for each fixed seed at scale $j$ with $\rho=\min(1/4,\sqrt{A_j/(3R)})$. With probability at least $1-e^{-A_j}$ over data, it satisfies $Z_e\le2\rho L_e+A_j/\rho$. For a good adviser this implies
$$
 Z_e\le 20(\sqrt{RA_j}+A_j).
$$
Independently apply (7) for adjacent seed pairs at scales $j,j-1$, with $c=f_e-f_{e'}$. Set $q_j=10s_{j-1}+50(\sqrt{RA_j}+A_j)$ and $\rho=\min(1/4,\sqrt{A_j/q_j})$. The probability of violating $Z_e-Z_{e'}\le2\rho\sum|f_e-f_{e'}|+A_j/\rho$ is at most $e^{-A_j}$ for every fixed pair.

Here the seed laws are fixed in advance and independent of the dual data tree. At each fixed history a seeded adviser has a prediction among the finite list, hence $\mathbb E_t f_e\ge b_t$. All conditional integrals for a fixed seed are measurable on the finite-support history tree, and dependence on the seed is piecewise constant on finite interval partitions there. Fubini and Markov therefore imply that except on a common event of probability at most $e^{-u}$, the mass of violating individual seeds at every $j$ is at most $2^{-j-4}\pi_j$, and of violating adjacent pairs is at most $2^{-j-4}\pi_j\pi_{j-1}$. For example, the failure probability for a pair is at most $e^{-A_j}2^{j+4}e^{4d(j+1)+4dj}$; the sum of these bounds and the single bounds is below $e^{-u}$ for $d\ge1$. These mass statements are independent of $h$.

On this common event, fix any comparator with $D_h\ge0$. Draw the chain from the product of the $\nu_j$ conditioned on $\mathcal G_j$. The conditional bad probabilities sum to less than one, because dividing by the good-set masses costs no more than the displayed factors. Some chain $e_0,\ldots,e_J$ therefore meets all individual and pair concentration bounds. Moreover,
$$
\sum_t |f_{e,t}-g_{h,t}|=2F_h+G_h-L_e
\le4s_j+Z_e
$$
for a good adviser at scale $j$. The last step uses $G_h\le B$ and $B-L_e=Z_e-(\sum_t\mathbb E_t f_{e,t}-B)\le Z_e$. Consequently the empirical pair difference is at most $q_j$. The chosen chain has
$$
 Z_{e_j}-Z_{e_{j-1}}\le C_1(\sqrt{q_j A_j}+A_j).
$$
Also $D_h\le Z_{e_J}+2s_J$. Telescoping the centered increments gives
$$
 D_h\le C_2\left[a+d+\sqrt{RA_0}+A_0+
 \sum_{j=1}^J\big(\sqrt{s_{j-1}A_j}+R^{1/4}A_j^{3/4}+A_j\big)\right]. \tag{8}
$$
All three sums are bounded by $C_3\sqrt{Rd}(1+u)$: the first is geometric after extracting $\sqrt{R(d+u)}$; the second is at most a constant times $R^{1/4}(d+u)^{3/4}(1+J)^{7/4}$, and the third is at most a constant times $(d+u)(1+J)^2$. Use $x=R/d\ge1$, $J\le\log_2 x$, the bounded functions $x^{-1/4}(1+\log_2 x)^{7/4}$ and $x^{-1/2}(1+\log_2 x)^2$, and $d\ge1$.

The bounds apply simultaneously to all qualifying comparators, even the best comparator chosen after seeing all data. Integrate the tail $e^{-u}$ and take the infimum approximation described above. Every finite-support dual payoff is at most $C(a+d+\sqrt{Rd})$. The finite game reduction proves the same primal bound. Since $a=\gamma T+1$, absorb additive ones and $\sqrt{d^2}$ into $d$, then send $\beta$ down to $\alpha$. For $d=0$, the scale-$\gamma$ rank-zero prediction directly bounds regret by $\gamma T$. The cap $\alpha T$ follows separately from the extra adviser alone, taking the infimum of $\beta T$. This proves (1).

## 4. Horizon-free and budget-free

Suppose the *strict* zero-scale dimension is finite $d$. Use the same proof at $\gamma=0$, with rank-drop updates requiring strict gap, and omit the extra scale-$\beta$ adviser. Take $r_0=r+1$ for any finite known budget; no use of $B\le\beta T$ is needed for comparators with $G_h\le r+1$. The bound for all sequences of length at most $T$ whose best residual does not exceed $r$ is $C(d+\sqrt{dr})$, independent of $T$, for $d\ge1$. The same dyadic grids $J_t=2^t$ and fixed choices of $p(V,x)$ are used for every horizon. At any finite history the set of possible adviser measures from time-index update choices is finite and independent of the eventual horizon.

For the fixed-budget infinite-horizon assertion, take the product of closed finite simplices of mixture policies indexed by every finite history and next instance. This product is compact by Tychonoff's theorem. For each fixed finite data path satisfying the budget, the constraint that the sum of surrogate mixture losses minus $G_*$ is at most $C(d+\sqrt{dr})$ is closed: it involves only finitely many policy coordinates, the advisers' predictions being independent of the mixture policy. Every finite collection of these constraints is satisfiable by the finite-horizon result at their maximum length. Compactness gives a single policy obeying them all. This is an existence result, not an efficient infinite-state representation.

To remove the budget, restart fixed-budget policies at budgets $r_i=2^i d$, beginning with $i=0$. After each feedback compute the infimum residual of the best hypothesis just in the current epoch. End the epoch at its first value strictly above $r_i$. For every completed epoch the prefix before its last step is within the budget, and that last step adds at most one to regret against any comparator. For the last incomplete epoch the budget holds. The global best residual is at least the sum of the separate epoch minima, since every global hypothesis has at least that much residual. Hence the largest active budget is at most $2(G_*+d)$. Regret against the global best is at most the sum of the local best-regret bounds, and the geometric sum of $d+\sqrt{d r_i}+1$ is $O(d+\sqrt{dG_*})$. When $d=0$, strict zero-scale rank zero gives a pointwise dominating prediction. This establishes (2), without assuming attainment of the infimum.

## 5. Sharp plateau lower bound

The upper direction of (3) follows from (1) by taking $\gamma\downarrow0$ and using $D_\gamma\le d$. Here is an actual finite-game lower construction.

Choose $K=\max(2,\lceil1/\alpha\rceil)$ and $\alpha'=1/K\in[\alpha/2,\alpha]$. There are $d$ contexts, each with a disjoint bank of $K$ labels including two distinguished labels $a_i,b_i$. Hypotheses independently choose one of those two labels per context. The outcome family consists of all banks minus one label (the bank is revealed); loss is binary nonmembership. A bank other than the context's own has loss one for all hypotheses, and cannot have a positive gap against any of them. At the context's own bank, the pointwise envelope of the loss is zero. This finite set-valued game is also a bounded-loss game. Its SM dimension at positive scales agrees with measure shattering: an edge of positive gap necessarily has comparator loss zero.

On any product version space, only unfixed coordinates can support positive rank. At scale above $1/K$, uniform prediction on the corresponding bank prevents a gap of that scale; on fixed coordinates the known label prevents it at every scale. For a free coordinate and scale at most $1/K$, every measure has some exclusion with miss probability at least $1/K$ and a nonempty consistent slice. This follows by averaging the excluded-label masses, with the missing mass outside the bank included in every loss. A depth equal to the number of free coordinates follows by querying them once each. Conversely the uniform measure on the two distinguished labels at a free coordinate permits a positive gap only upon excluding one of them, so a branch chosen against that measure fixes the coordinate. Thus $D_\gamma=d$ exactly for $0<\gamma\le1/K$ and zero above.

At one bank with $t$ visits, a realizable oblivious adversary chooses one distinguished label uniformly as the target and never excludes it. Independently each round it excludes the other distinguished label with probability $2/K$, and each filler with probability $1/K$. Until a distinguished exclusion appears the two targets remain equally likely. On that event every label in the bank has exclusion probability $1/K$, outside labels fare worse. The expected regret is at least
$$
\frac12[1-(1-2/K)^t]\ge c\min(1,t/K). \tag{9}
$$
The best comparator has zero loss on every realized sequence. This is the earlier realizable bank lower, included for clarity.

The new agnostic lower needs a hard residual budget, not just an expected budget. For integer $k\ge1$, sample uniform independent exclusions of labels in the bank until $\tau$, the earlier of a deterministic cap $m_0\le t$ and the first time that both distinguished labels have exclusion counts at least $k$. When stopped, choose a distinguished label of smaller count and pad the remaining visits with outcomes that do not exclude it. The entire sequence is sampled without access to learner predictions. Its comparator loss never exceeds $k$, and padding cannot decrease learner regret against that selected comparator.

Let $N_a,N_b$ be the counts up to $\tau$, $D=N_a-N_b$. Each not-yet-stopped round has conditional expected learner loss at least $1/K$. Wald's elementary predictable-stopping identity gives $\mathbb E(N_a+N_b)=2\mathbb E\tau/K$. Therefore expected regret before padding is at least $\mathbb E|D|/2$. Suppose $\min(k,t/K)\ge8$, and take $m_0=\min(t,\lfloor Kk/4\rfloor)$. Then $m_0/K$ is at least a constant times $\min(k,t/K)$ and at least one. The probability of stopping before $m_0$ is at most $m_0/(Kk)\le1/4$ by Markov on the hypothetical untruncated count of label $a$. Thus $\mathbb E\tau\ge3m_0/4$.

The walk increment before stopping is $+1,-1,0$ with probabilities $1/K,1/K,1-2/K$. It has conditional mean and third moment zero. Expanding its square and fourth power at each predictable active step yields
$$
\mathbb E D^2=2\mathbb E\tau/K,\qquad
\mathbb E D^4\le12m_0^2/K^2+2m_0/K.
$$
For the second inequality bound the preceding active second moment by the unconditional untruncated $2(s-1)/K$. Interpolation $\mathbb E|D|\ge(\mathbb E D^2)^{3/2}/(\mathbb E D^4)^{1/2}$ gives $\Omega(\sqrt{\min(k,t/K)})$. Smaller $\min(k,t/K)$ needs only (9), within an absolute factor of the target when $t/K\ge1$; if $t/K<1$ the linear regime already follows from (9).

If $\alpha'T\lesssim d$, distribute the visits as evenly as possible among at most $d$ banks and use (9) independently. This gives $\Omega(\min(\alpha'T,d))$. Otherwise, with at least a constant number of $K$-sized visits per bank, use all $d$ banks with $\lfloor T/d\rfloor$ visits each. For $r<d$ the realizable lower is already sufficient. For $r\ge d$ give each bank budget $k=\lfloor r/d\rfloor$ and use the stopped lower (or (9) when its scale is small). The product hypothesis incurs at most $dk\le r$ errors on every full sequence and regrets add across blocks, even when the learner uses all prior blocks. If a fixed length $T$ is required, pad at a single context with outcomes that preserve a selected best comparator. The sum is
$$
\Omega(\min\{\alpha'T,\ d+\sqrt{d\min(r,\alpha'T)}\}).
$$
Using $\alpha'\ge\alpha/2$ proves (3). All lower distributions are independent of the learner, so averaging supplies fixed adversarial input sequences.

## 6. The all-profile exponent frontier

The one-scale infimum in (1) is useful for first-order learning but can be a polynomial overestimate for a genuinely multiscale class. In fact there is a stronger bound controlled by a single profile functional. Write
$
\Psi(D,T,r)=
\sup_{\gamma>0:D_\gamma>0}
\min\{\gamma T,\ D_\gamma+\sqrt{D_\gamma\min(r,\gamma T)}\},
\tag{10}
$
where a positive infinite dimension makes the minimum $\gamma T$, and the empty supremum is zero. Only $\gamma\le1$ can contribute. With absolute constants,
$
 R_r(T)\le C\log^{3/2}(2+T)\,\Psi(D,T,r). \tag{11}
$
The matching lower envelope over games described by any nonincreasing upper profile is $c\Psi(D,T,r)$, so all profile exponents, jointly with the noise budget, are sharp. More precisely, for a nonincreasing $D:(0,1]\to\mathbb N_0\cup\{\infty\}$, the supremum of the minimax regret over games whose actual dimension is bounded pointwise by $D$ is between $c\Psi(D,T,r)$ and (11). The lower may choose a game at the given parameters. This is a polylogarithmic equivalence, not a constant-factor claim for arbitrary multistep profiles. The plateau case (3) has no logarithmic loss.

### 6.1. Starting scale and easy cases

Let $\psi=\Psi(D,T,r)$ for the actual profile, and $\alpha$ its top nonzero scale as before. If $\alpha T<1$ then $\psi=\alpha T$ because $d_\gamma\ge1$ at every contributing scale, so the cap proves (11). This also covers $\alpha=0$. Otherwise $\psi\ge1$, taking a supremum of scales below $\alpha$.

Use the extra adviser at scale $\beta=2\alpha$ with surrogate loss at most $\beta$ (any adviser works if $\beta>1$). The dual game's cumulative best response is $B\le2\alpha T$. Use the residual cutoff
$
 S=\min(r+1,2\alpha T).
$
All positive-regret comparators approximating the best may be taken to have residual loss at most $S$ as in Section 3. Thus $1\le S\le2T$.

Fix absolute constants $C_0=C_1=2^{20}$ and $C_2=2^{24}$. If $\psi\ge S/C_2$, choose scale $\gamma T=2C_2\psi$. When this is at least $\alpha T$, the cap suffices. Otherwise $\gamma<\alpha$, $S=r+1$ (because $2C_2\psi\ge2S$), and $\gamma T\ge r$. By (10), $d_\gamma+\sqrt{d_\gamma r}\le\psi$, since $\gamma T>\psi$. Apply (1), with $d_\gamma$ finite. The term $\sqrt{d_\gamma\gamma T}$ is $O(\psi)$ because $d_\gamma\le\psi$. Hence this case gives an $O(\psi)$ bound.

It remains to consider $\psi<S/C_2$. In particular $S>2$, $r\ge S-1\ge S/2$ (or $r=\infty$). Choose
$
s_j=S2^{-j},\quad \gamma_j=s_j/(4T),\quad d_j=D_{\gamma_j},
\qquad j=0,1,\ldots.
$
Since $S\le2\alpha T$, the $\gamma_j$ are strictly below $\alpha$ and $d_j\ge1$. They are nondecreasing. All $\gamma_j T\le r$. At $j=0$, since $\gamma_0 T=S/4>\psi$, equation (10) gives $d_0+\sqrt{d_0 S/4}\le\psi$. Thus $d_0\le4\psi^2/S<S/C_0$.

Let $J_*$ be the largest index for which $d_j(j+1)\le s_j/C_0$. This exists, is finite, and the inequality holds at every preceding index. For $j\le J_*$ use Section 2's cover at scale $\gamma_j$, with $r_0=S$, $a_j=s_j/4+1$, and its cover parameter $s=s_j/4$. The guards give $s\ge d_j$ and
$
 F_h(e_j)\le a_j+s+d_j\le s_j,\qquad
 \nu_j(\mathcal G_j(h))\ge \pi_j:=e^{-8d_j(j+1)}. \tag{12}
$
For the mass bound the ratio in (6) is at least $2^{-j}/16$, as $S$ dominates the denominator. The grid family and state predictors at each different $\gamma_j$ are fixed in the finite adviser bank. Include all these finite repertoires for $0\le j\le J_*$ in the dual game, together with the extra adviser. There is no need for the version spaces at different scales to be nested.

### 6.2. Self-bounding centered increments across ranks

For the dual law write $Z_e$ as before. Fix a tail parameter $v\ge0$. Use $J(v)$ equal to the largest $1\le j\le J_*$ with $s_j\ge C_1(v+1)$, or zero if none. Set $A_j=64(d_j(j+1)+v)$.

For scale zero apply (7) to the individual seeds using $\rho=\min(1/4,\sqrt{A_0/(2S)})$. By (12), all good advisers there have $L_e\le2S$, so a nonviolating one satisfies $Z_{e_0}\le C_3(\sqrt{SA_0}+A_0)$. For every adjacent pair of scales $1\le j\le J(v)$ use (7) with
$
 \rho_j=\sqrt{A_j/s_{j-1}}\le1/8 .
$
Indeed $A_j\le64(s_j/C_0+s_j/C_1)$ by the two guards, and $s_{j-1}=2s_j$. The sequence $\rho_j$ increases at least geometrically by $\sqrt2$, since $A_j$ increases, so $\sum_{j=1}^{J(v)}\rho_j\le(1-2^{-1/2})^{-1}/8$. All these choices depend on the deterministic profile and tail parameter, not on the data. The game itself includes all scales through $J_*$ and does not depend on $v$.

As in Section 3, Fubini, Markov and $\pi_j$ give a single event except with probability $e^{-v}$. On it, every qualifying comparator admits a chain of good advisers, nonviolating at the base and at every adjacent pair. The individual bad mass threshold is $\pi_0/16$, and pair threshold is $\pi_j\pi_{j-1}2^{-j-4}$; $A_j$ dominates their inverse-logarithms, so the union bound works. Condition on the good sets only for chain existence. The expert predictions remain causal.

This time do not first upper bound the empirical variation by separate absolute martingale bounds at every scale. Let $I_e=G_h-L_e$ be the improvement of an adviser on the comparator. On a path where $D_h=B-G_h\ge0$, dual best response implies $I_e\le B-L_e\le Z_e$. Consequently the empirical pair difference itself satisfies
$
\sum_t|f_{e_j,t}-f_{e_{j-1},t}|
\le 2F_h(e_j)+2F_h(e_{j-1})+I_{e_j}+I_{e_{j-1}}
\le 3s_{j-1}+Z_{e_j}+Z_{e_{j-1}} .
$
Combining this actual, self-bounding variation with (7) gives
$
(1-2\rho_j)Z_{e_j}
\le (1+2\rho_j)Z_{e_{j-1}}
   +6\rho_j s_{j-1}+A_j/\rho_j. \tag{13}
$
This avoids a square root of the full residual budget at each fine scale. The product of the multipliers $(1+2\rho_j)/(1-2\rho_j)$ is bounded absolutely: their logarithms are at most a constant times $\rho_j$, whose sum was bounded above. Since $D_h\le F_h(e_{J(v)})+Z_{e_{J(v)}}$, iteration from the base gives
$
D_h\le C_4\left[s_{J(v)}+\sqrt{SA_0}+A_0+
\sum_{j=1}^{J(v)}\sqrt{s_{j-1}A_j}\right]. \tag{14}
$

### 6.3. Summing by the profile rather than the horizon

For $j\le J_*$, equation (10) and $d_j\le s_j/C_0$ give $\psi\ge\sqrt{d_j s_j}/4$. In particular $\psi\ge\sqrt S/4$. At the next index the dimension guard fails. Even if $d_{J_*+1}=\infty$, (10) implies
$
\psi\ge c_0\min(s_{J_*+1},\sqrt{s_{J_*+1}d_{J_*+1}})
\ge c_1 s_{J_*+1}/\sqrt{J_*+2},
$
using $d_{J_*+1}(J_*+2)>s_{J_*+1}/C_0$. Thus $s_{J_*}\le C_5\psi\sqrt{J_*+2}$. The case of an infinite dimension just uses the first argument of the minimum. The tail truncation has $s_{J(v)}\le\max(s_{J_*},2C_1(v+1))$, including the choice of zero when no finer scale passes. Also $J_*=O(\log(2+T))$, since $s_{J_*}\ge C_0$, $S\le2T$.

Split each $A_j$ into its dimension term and tail term. The deterministic dimension contributions in (14) are bounded by $C_6\psi\sum_{j=0}^{J_*}\sqrt{j+1}$, using $\sqrt{d_j s_j}\le4\psi$ and $d_0\le S/C_0$. The tail contributions are bounded by $C_7(v+1+\sqrt{Sv})$ since the $\sqrt{s_j}$ form a geometric series. As $\psi\ge1$ and $\psi\ge\sqrt S/4$, integrating the common-event failure bound $e^{-v}$ gives $\mathbb E(B-G_*)\le C_8\psi (1+J_*)^{3/2}$. This establishes (11) by the same finite-game induction.

### 6.4. Matching lower profile and polynomial dimensions

For an arbitrary nonincreasing upper profile and any $\gamma$ with positive profile value $d$, take the plateau construction of Section 5 with $\alpha'=\gamma$ as its requested top scale and dimension $d$. Its actual top scale is in $[\gamma/2,\gamma]$, with no rank above it. Hence its actual dimension does not exceed the specified upper profile at any positive scale. If $d=\infty$, take a finite integer dimension sufficient to make the lower order $\gamma T$ in (3). Scale rounding changes (3) by at most an absolute factor. Taking the supremum over $\gamma$ proves the lower envelope in (10). No extra structure is imposed on the profile apart from monotonicity and nonnegative integer/infinite values.

For example, with $r=\infty$ and a power profile $D_\gamma\asymp\gamma^{-p}$ at small $\gamma$, $p>0$, the universal rate exponent is
$
\max\{1/2,p/(p+1)\}.
$
The upper has at most the $\log^{3/2}(2+T)$ overhead in (11). Indeed for scales where $D_\gamma\le\gamma T$, the minimum in (10) is within constants of $\sqrt{T\gamma D_\gamma}$, and where $D_\gamma\ge\gamma T$ it is $\gamma T$. The change occurs near $\gamma\asymp T^{-1/(p+1)}$. If $p\le1$, the largest order is $\sqrt T$ at a fixed positive scale; if $p>1$, the largest order is $T^{p/(p+1)}$ near the change of regimes. This improves the generic single-scale agnostic exponent $(p+1)/(p+2)$ for every $p>0$.

There is also one fixed countable bank game attaining this power exponent for all large horizons. Use banks of sizes $K_i=\max(2,\lceil i^{1/p}\rceil)$ with independent two-label hypotheses for every context $i$. The rank argument from Section 5 gives $D_\gamma=\#\{i:1/K_i\ge\gamma\}\asymp\gamma^{-p}$ at small scales. For $p\le1$, repeatedly visit the first bank and use the stopped lower with a budget at least the horizon; its regret has order at least $\sqrt T$. For $p>1$, allocate about $T^{1/(p+1)}$ visits to each of about $T^{p/(p+1)}$ initial banks, with absolute constants depending on $p$. Their sizes are at most a constant times the visits, so (9) gives a constant per bank even under realizability. These fixed-class examples match the exponent. The statement about arbitrary profile envelopes is stronger in its parameter uniformity and includes all intermediate $r$.

## Reproduction

The accompanying standard-library Python verifier checks literal weighted threshold banks and seeded update-law probabilities on rational finite games, empirical-exponential one-step inequalities by exact rational Taylor bounds, exact stopped random-walk distributions and their second/fourth moments, the geometric ledgers, actual rational rearranged self-bounding recurrences, and the arbitrary-profile cutoff and scale-entropy guards. These are finite reproducibility controls; the general proof above is analytic and combinatorial. No performance measurement is claimed.
