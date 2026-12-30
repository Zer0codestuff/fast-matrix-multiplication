# A multiscale obstruction and sharp critical-profile regret for sequential minimax learning

30 December 2026. Pure abstract full-information game theory; no trained model, implementation performance, GPU or privacy claim.

## 1. Main results and comparison

Use the positive-scale sequential minimax dimension \(D_\gamma=\mathrm{SM}_\gamma(H,\ell)\) of Raman--Subedi--Tewari (ALT 2025, Definition 8): at an internal instance, the adversary has a continuation for every learner prediction measure \(p\); the continuation is a pair \((y,\theta)\) with \(p\ell(y)\ge\theta+\gamma\), restricting the version space to \(\{h:\ell(y,h(x))\le\theta\}\). A depth-zero tree requires a nonempty version space. Let \(m(x,y)=\inf_h\ell(y,h(x))\), \(G_*=\min_h\sum_t(\ell(y_t,h(x_t))-m(x_t,y_t))\) when the minimum is attained, and \(R_r(T)\) denote minimax mixed-action regret on paths of length at most \(T\) with \(G_*\le r\).

The previously published profile frontier [1156bc35](https://github.com/Zer0codestuff/fast-matrix-multiplication/commit/1156bc35), Theorem C, defines
\[
\Psi(D,T,r)=\sup_{\gamma>0:D_\gamma>0}\min\{\gamma T,D_\gamma+\sqrt{D_\gamma\min(r,\gamma T)}\}.
\]
It proves a plateau lower and an all-game upper \(O(\Psi\log^{3/2}(2+T))\), with no constant-factor assertion for arbitrary profiles. We show that the logarithmic gap is genuinely necessary, not just a proof loss.

**Theorem A (one fixed critical-profile game).** There is a single explicit game, with binary losses, finite-support prediction distributions, and a countable instance space, for which \(D_\gamma=\Theta(1/\gamma)\) as \(\gamma\downarrow0\), and, for every integer \(T\ge1\) and \(0\le r\le T\),
\[
 R_r(T)=\Theta\!\left(\sqrt T\, [1+\log_+(r/\sqrt T)]\right).
\]
Here \(\log_+(x)=\max(0,\log x)\) for \(x>0\), and is zero for \(x=0\). Constants are absolute. For its actual profile \(\Psi(D,T,r)=\Theta(\sqrt T)\) uniformly over \(r\in[0,T]\). Thus in the unrestricted case the ratio is \(\Theta(\log T)\); a log-free plateau-supremum formula is false. The matching upper is for this fixed game, not for every critical-profile game.

**Theorem B (arbitrary profile lower).** Let \(D:(0,1]\to\mathbb N_0\cup\{\infty\}\) be any nonincreasing upper profile. Set \(\gamma_j=2^{-j}\), \(C_j=\min(T,D(\gamma_j))\) for \(j\ge0\), \(C_{-1}=0\). Over games whose actual dimension is pointwise at most \(D\), the worst-case unrestricted regret at horizon \(T\) is at least an absolute constant times
\[
 \Phi(D,T)=\sum_{j\ge0}\min\{T\gamma_j,\sqrt{T\gamma_j C_j}\}.
\]
Unlike the plateau supremum, this is a simultaneous multi-scale lower bound. No claim that this is a universal matching upper is made.

Primary prior gate, 30 December: [Raman, Subedi, Tewari, ALT 2025](https://www.ambujtewari.com/research/raman25unified.pdf), Def. 8 and Thm. 11, and Subedi's [2026 thesis](https://www.ambujtewari.com/theses/Unique_Subedi_Thesis_2026.pdf), §4.4, establish the general framework, not the simultaneous OR construction or this logarithmic lower. [Ashkezari--Ben-David, arXiv:2610.32339v1](https://arxiv.org/html/2610.32339v1), §§5--7, gives ordinary single-label fixed-horizon regret using one-sided fractional chaining; our game is different. The public bounded-loss SM result above gives the sharp finite strict-zero-scale first-order theorem and all-profile exponent, but only a single-plateau lower; its §6 critical exponent leaves logarithms. We use its credited finite-game duality and empirical-variation ideas for the upper on our explicit game. We do not claim a new ordinary multiclass or partial multiclass first-order theorem, which that stronger result already implies. The new mechanism is simultaneous tests of all scales in one bounded OR loss rather than spending disjoint rounds at separate scales. Current arXiv/GitHub/2025--26 searches for one-sided chaining and SM profile lower found no equal-scope OR superposition.

## 2. OR game and literal dimension control

At levels \(j=0,1,\ldots\), let \(K_j=8\cdot 2^j\), \(\alpha_j=1/K_j\), and let \(n_j\) be a nonnegative integer (for Theorem A, \(n_j=2^j\)). A level with zero variables is omitted. At every variable \((j,i)\), \(1\le i\le n_j\), hypotheses independently choose one of the two distinguished bank labels 0,1. A context \(x\) specifies a finite set of active levels and one variable index at each active level. The hypothesis action \(h(x)\) is a tuple of labels, one per level, using the designated variable's distinguished choice when active and label 0 otherwise. The action space is the product of the banks. An outcome \(y\) specifies finitely many levels and one excluded label at each of those levels; the empty outcome is allowed. Loss is one if the action matches **any** of these exclusions, and zero otherwise. The outcome need not have the same active set as the context. If an outcome excludes the default label at an inactive level, every hypothesis and each learner expert used below has loss one. Otherwise some hypothesis avoids every exclusion and the envelope is zero. Thus envelope subtraction is exact, with no change of regret. For lower paths all tested levels are active. The action tuple may be infinite but each prediction distribution used in the proof is supported on finitely many tuples, since a context has finitely many active levels.

Every nonempty zero-loss restriction at a context is a product of the remaining distinguished choices: excluding one distinguished label at an active variable fixes the other, while excluding a filler does nothing. An exclusion of an already fixed label or inactive default makes the zero slice empty. For a threshold with nonempty slice and a positive gap, \(0\le\theta<1\), so the slice is exactly a zero-loss restriction. Consequently the reachable nonempty version spaces in any positive-scale shattering tree remain products.

For \(\gamma\in(0,1]\), take \(b=\max\{j:2^{-j}\ge\gamma\}\). Call levels \(j\le b\) coarse. In a product version space predict the fixed labels at fixed variables, pick one allowed distinguished label at each active free coarse variable, and use uniform independent labels at active free fine variables; all inactive levels predict the default. This is an allowed finitely supported distribution. If a valid nonempty zero slice does not exclude any chosen free coarse label, its prediction loss is at most
\[
\sum_{j>b}\alpha_j=2^{-b}/8<\gamma
\]
(the strict inequality also holds at dyadic endpoints). It cannot give the required positive gap against this distribution. Thus any legal continuation against the specified distribution must fix at least one free coarse variable, and can never unfix a variable. Induction on the number of free coarse variables bounds the shatter depth by
\[
 D_\gamma\le\sum_{j\le b} n_j. \tag{1}
\]
For \(\gamma>1\) all ranks are zero. This argument uses a witness prediction for every reachable product state, not assumptions about a learner's actual choices.

Conversely, using just level \(j\), query its variables in succession. Against every prediction measure the largest marginal label probability in that bank is at least \(1/K_j=\alpha_j\). Exclude a label attaining it. A nonempty zero slice exists (at an unqueried variable both distinguished choices remain); if a distinguished label is excluded choose the other. The gap at threshold zero is at least \(\alpha_j\). This supplies a shattering tree of depth \(n_j\) at every \(\gamma\le\alpha_j\). For \(n_j=2^j\), (1) gives \(D_\gamma\le 2/\gamma\), and for \(0<\gamma\le1/8\) choose \(j\) with \(\alpha_j\ge\gamma>\alpha_{j+1}\) to get \(D_\gamma\ge n_j>1/(16\gamma)\). At fixed scale \(\gamma=1/8\), \(D_\gamma\ge1\). Splitting the supremum defining \(\Psi\) at \(\gamma=T^{-1/2}\), using \(r\le T\), gives \(\Psi=O(\sqrt T)\): below the split use \(\gamma T\), above use \(D_\gamma+\sqrt{D_\gamma\gamma T}\). A lower uniform in \(r\) follows by choosing \(\gamma\) on the dyadic bank scale of order \(1/\sqrt T\), so both \(D_\gamma\) and \(\gamma T\) are of order \(\sqrt T\). Constants cover small \(T\).

## 3. Simultaneous all-scale lower

Fix any finite set of nonzero levels and \(1\le n_j\le T\) at each. Use all of them at each of \(T\) rounds, with a fixed deterministic schedule visiting every variable at level \(j\) either \(\lfloor T/n_j\rfloor\) or \(\lceil T/n_j\rceil\) times. Exclusions at every level and round are independent uniform bank labels. For **every** learner action, even conditioned on the previous outcomes and the announced randomized prediction, the probability of zero loss is
\[
 P_0=\prod_j(1-\alpha_j).
\]
This follows from actual independence of the simultaneous exclusions, not independence of the learner's action coordinates.

Choose an offline comparator separately at every variable to be the distinguished label with fewer exclusions during its \(m\) visits (tie deterministically to 0). Let \(N_0,N_1\) be the two counts and \(U=N_0-N_1\). Exchangeability of these visits gives the comparator's probability of avoiding exclusion at any one of them as
\[
 1-\alpha_j+\delta_{j,i},\qquad \delta_{j,i}=\mathbb E|U|/(2m).
\]
Indeed the total number of exclusions of the chosen label is \(\min(N_0,N_1)=(N_0+N_1-|U|)/2\); the tie rule depends only on the counts. The comparator's selected labels at different levels depend on independent banks of outcomes. Thus at round \(t\), when its variable indices are \(i_j(t)\), its zero-loss probability is \(\prod_j(1-\alpha_j+\delta_{j,i_j(t)})\). As \(\sum_j\alpha_j\le1/4\), \(P_0\ge3/4\). Expanding the nonnegative product (or factoring out \(P_0\)) lower bounds its improvement at this round by \(P_0\sum_j\delta_{j,i_j(t)}\). Summing, expected regret against the best comparator is at least
\[
 (3/8)\sum_{j,i}\mathbb E|U_{j,i}|. \tag{2}
\]
No additivity assumption about the losses holds or is used: the independent product is essential.

For \(m\) independent increments \(+1,-1,0\) with probabilities \(\alpha,\alpha,1-2\alpha\), put \(\mu=m\alpha\). Direct expansion gives
\[
 \mathbb E U^2=2\mu,\qquad
 \mathbb E U^4=2\mu+12m(m-1)\alpha^2\le2\mu+12\mu^2.
\]
Hölder interpolation yields \(\mathbb E|U|\ge(\mathbb EU^2)^{3/2}/(\mathbb EU^4)^{1/2}\ge 2\mu/\sqrt{1+6\mu}\ge(2/\sqrt7)\min(\mu,\sqrt\mu)\). All \(m\)'s at a level are within a factor two of \(T/n_j\). Consequently (2) is
\[
 \Omega\left(\sum_j\min\{\alpha_jT,\sqrt{\alpha_j T n_j}\}\right). \tag{3}
\]
The adversary is oblivious, and averaging supplies a fixed input sequence against each learner.

For Theorem B choose \(n_j=C_j-C_{j-1}\), omit zero increments. Since the \(C_j\) are nondecreasing integers bounded by \(T\), only finitely many increments are nonzero. Equation (1) gives actual \(D_\gamma\le C_b\le D(\gamma)\) because \(2^{-b}\ge\gamma\). With \(\alpha_j=\gamma_j/8\), (3) is at least a constant times \(\sum_j a_j\), \(a_j=\min(T\gamma_j,\sqrt{T\gamma_j n_j})\). To compare to the unincremented profile, use
\[
 \min(T\gamma_j,\sqrt{T\gamma_j C_j})
 \le\sum_{i\le j}\min(T\gamma_j,\sqrt{T\gamma_j n_i})
 \le\sum_{i\le j}2^{-(j-i)/2}a_i.
\]
The first inequality uses \(\sqrt{\sum n_i}\le\sum\sqrt{n_i}\) and subadditivity of truncation by a positive constant. The second uses \(T\gamma_j\le2^{-(j-i)/2}T\gamma_i\) and the exact square-root scaling. Sum the geometric tail, proving Theorem B. In particular this lower is a sum of simultaneous scale costs, not the supremum over one plateau.

## 4. Fixed critical game: hard-budget lower

Use \(n_j=2^j\) from now on. First an oblivious realizable lower achieves \(\Omega(\sqrt T)\). Choose one level \(j\) with \(2^j\) of order \(\sqrt T\) (choose \(j=0\) for small \(T\)), and balanced visits to its variables. For each draw an independent uniform target distinguished label. Every visit excludes the other distinguished label with probability \(2/K_j\), and each of the \(K_j-2\) fillers with probability \(1/K_j\); the target is never excluded. Until the first distinguished exclusion, the target remains uniformly distributed conditional on the public past, so the next exclusion marginal is uniform and learner loss is at least \(\alpha_j\). Each variable gets \(m\) visits and expected loss at least \(\alpha_j\sum_{s=0}^{m-1}(1-2\alpha_j)^s=[1-(1-2\alpha_j)^m]/2\), bounded below by an absolute positive constant for \(m\alpha_j\) bounded below. The target hypothesis has zero loss on all paths. This proves the claimed all-\(r\) baseline.

For \(1\le r\le T\), set \(a=\lceil\log_2(T/r)\rceil\) and \(J=\lfloor\log_4(T/16)\rfloor\). If \(a>J\), the preceding baseline suffices whenever \(\log_+(r/\sqrt T)\) is bounded. Otherwise activate exactly levels \(a,\ldots,J\) in the preceding uniform-exclusion construction. Every \(m\alpha_j\ge1\), since \(m\ge T/(2\cdot 2^j)\) and \(4^j\le T/16\). Hence each level contributes \(\Omega(\sqrt T)\) to (3). There are \(J-a+1\ge\log_2(r/\sqrt T)-O(1)\) levels. Moreover \(\sum_{j\ge a}\alpha_j=2^{-a}/4\le r/(4T)\).

To enforce the budget pathwise, not just in expectation, fix the hypothesis with label 0 at all variables. Its actual loss on the random sequence is a sum of independent Bernoulli variables with mean at most \(r/4\). By the exponential Markov inequality with base 4, the probability of exceeding \(r\) is at most \(\exp(3r/4-r\log4)\). Generate the entire tape obliviously. If that fixed comparator's loss exceeds \(r\), replace the outcome sequence by empty outcomes at the same contexts; all hypotheses then have zero loss. Otherwise keep the actual tape. All resulting paths have best residual at most \(r\). For any learner, on unchanged paths its play and regret are exactly those of the original tape. Regret on replacement paths is nonnegative, whereas original regret is at most \(T\). The expected lower loses at most \(T\exp[-(\log4-3/4)r]\). When \(r\) exceeds a sufficiently large absolute multiple of \(\sqrt T\), this loss is negligible compared with the lower (3), which is at least a constant times \(\sqrt T\) per active level. Other cases follow from the realizable baseline. This proves the full lower of Theorem A, uniformly and obliviously. Nonintegral budgets are harmless since losses of hypotheses are integers.

## 5. Matching upper on this fixed game

For every level cutoff \(j\ge0\) use the finite expert family \(E_j\): for every distinguished assignment to all variables at levels \(0,\ldots,j\), predict those assigned labels at active coarse coordinates, take independent uniform fine bank labels at active \(i>j\), and predict the default inactive label. These are actual finite-support prediction distributions. There are \(N_j=2^{2^{j+1}-1}\) indexed experts. Given any comparator \(h\) and any path, its matching coarse assignment yields an expert with cumulative one-sided **residual loss** deficit
\[
 F_h(v)=\sum_t(f_{v,t}-g_{h,t})_+\le s_j=T\sum_{i>j}\alpha_i=T2^{-j}/8. \tag{4}
\]
Here \(g_h=\ell_h-m\), \(f_v=p_v\ell-m\), both in \([0,1]\). On an unavoidable-loss round (\(m=1\)), experts and all hypotheses predict that inactive default and have zero residual. On other rounds \(h\) has residual 0 or 1. If \(h\) is correct, no coarse match excludes it, the fine expert loss is at most the fine union bound; if \(h\) is wrong it has no positive deficit. In particular a good expert's cumulative residual loss \(L_v\le G_h+s_j\).

Let \(S=\max(r,\sqrt T)\), \(J_*= \lfloor(\log_2 T)/2\rfloor\), and \(a_*\) be the smallest \(j\ge0\) with \(s_j\le S\). Then \(a_*\le J_*\), \(s_{J_*}\le\sqrt T/4\), \(2^{a_*}\le O(T/S)\), \(2^{J_*}\le\sqrt T\), and
\[
 J_*-a_*+1=O(1+\log_+(r/\sqrt T)).
 \tag{5}
\]
These follow from the powers of two and \(r\le T\). Restrict the learner to mixtures over the union of the finite \(E_j\) for \(a_*\le j\le J_*\).

We provide the direct localized argument to justify the upper precisely. The finite-expert minimax reduction is the one-step compact simplex argument used in [2610.32339v1, §6] and the public [1156bc35, §3]. At a history, allow only outcomes preserving the best residual budget \(r\), and allow the adversary to stop. If no legal next outcome exists for an instance, it is not chosen. The terminal payoff is \(-G_*\); all minima are attained because only finitely many variables occur on a finite path. Backward induction for the at-most-\(T\)-round game exchanges the minimum over the finite expert simplex with supremum over finite-support legal outcome laws. For completeness, for each fixed history and instance, the affine payoff \(\sum_e w_e f_e(y)+U(y)\) is continuous on the compact simplex; if every mixture violates a candidate bound for some outcome, compactness gives finitely many violating halfspaces, and finite minimax exchanges them with a finite-support outcome law. Thus arbitrary outcome sets need no measurability assumptions and approximation of suprema suffices. Conditional on the public history and current instance, let \(b_t=\min_e\mathbb E_t f_{e,t}\), \(B=\sum b_t\). The restricted primal value is the supremum of dual expected \(B-G_*\) over finite-support stochastic outcome trees respecting the budget, with zero padding after a stop. The original learner can implement expert mixtures, so an upper for this restricted value suffices.

Fix such a dual tree. For each expert put \(Z_v=\sum_t(\mathbb E_t f_{v,t}-f_{v,t})\). Then \(B-L_v\le Z_v\) because \(b_t\le\mathbb E_t f_{v,t}\). We will need the one-step bound for any scalar random \(c\in[-1,1]\):
\[
 \mathbb E_t\exp[\rho(\mathbb E_t c-c)-2\rho^2|c|]\le1,\quad 0<\rho\le1/4. \tag{6}
\]
Indeed \(\log(1-\rho c)\ge-\rho c-(\rho c)^2\ge-\rho c-2\rho^2|c|\) for these arguments, and \(e^{\rho\mathbb E_t c}(1-\rho\mathbb E_t c)\le1\). Iteration gives the empirical one-sided martingale bound with exponent \(-u\) at threshold \(2\rho\sum|c|+u/\rho\) for the corresponding centered sum. This is the same empirical-variation concentration ingredient as public 1156bc35, not claimed new.

Use \(A_j=8\cdot 2^j+u+4(j-a_*+1)\) for \(u\ge0\). A union bound over the base experts and adjacent pairs at all analyzed scales yields, except with probability at most \(e^{-u}\), the following simultaneous estimates (the inverse failure masses \(\exp(A_j-u)\) dominate \(N_jN_{j-1}2^{j-a_*+2}\)). For base experts \(Z_v\le2\rho_0 L_v+A_{a_*}/\rho_0\), \(\rho_0=\min(1/4,\sqrt{A_{a_*}/(4S)})\). For adjacent \(v\in E_{j-1},w\in E_j\), putting \(D(v,w)=\sum|f_v-f_w|\) and \(\Delta Z=Z_w-Z_v\), both
\[
 \Delta Z\le2\rho_j D(v,w)+A_j/\rho_j,\qquad
 \Delta Z\le D(v,w)/2+4A_j \tag{7}
\]
hold, with \(\rho_j=\min(1/4,\sqrt{A_j/(12s_{j-1})})\). The two pair estimates together cost at most \(2N_jN_{j-1}e^{-A_j}\); all constants leave slack. Formula (6) applies to \(c=f_w-f_v\), and to \(c=f_v\) at the base. All experts are fixed causal rules, not chosen after seeing the path.

Now fix any best comparator on this path and use its matching-assignment good expert at each scale. At the base \(L_v\le r+s_{a_*}\le2S\), so \(Z_v\le C(\sqrt{SA_{a_*}}+A_{a_*})\). For two adjacent good experts the **pair-max stopping inequality** is
\[
 B-G_h\le \frac{Z_v+Z_w}{2}-\frac{D(v,w)}2+s_{j-1}+s_j. \tag{8}
\]
Pointwise, \(g_h\ge\max(f_v,f_w)-(f_v-g_h)_+-(f_w-g_h)_+\), and \(\max(f_v,f_w)=(f_v+f_w+|f_v-f_w|)/2\); then use (4) and \(B-L_e\le Z_e\). This directly pays for large disagreement rather than requiring symmetric closeness of one-sided approximations.

At scale \(j\), if \(A_j>s_{j-1}/16\), stop at \(v\) using \(B-G_h\le Z_v+s_{j-1}\le Z_v+4\sqrt{s_{j-1}A_j}\). Otherwise if \(D\ge4(s_{j-1}+s_j)\), (8) gives \(B-G_h\le Z_v+(\Delta Z-D/2)/2\le Z_v+2A_j\), by the second (7). This is at most \(Z_v+C\sqrt{s_{j-1}A_j}\). Stop in this case too. In the remaining case \(D<6s_{j-1}\); the first (7) with its uncapped optimizing choice yields \(\Delta Z\le C\sqrt{s_{j-1}A_j}\), so continue. If never stopped use \(B-G_h\le Z_{v_{J_*}}+s_{J_*}\). In every case,
\[
 B-G_*\le C\left[\sqrt{SA_{a_*}}+A_{a_*}+s_{J_*}
 +\sum_{j=a_*+1}^{J_*}\sqrt{s_{j-1}A_j}\right].
\]
Since \(j-a_*+1\le2^j\), \(A_j\le12\cdot2^j+u\). The base is \(O(\sqrt T+\sqrt{Tu}+u)\); \(s_{j-1}2^j=T/4\), so the dimension part of each increment is \(O(\sqrt T)\), and the \(u\)-parts sum geometrically to \(O(\sqrt{Tu})\). The terminal deficit is \(O(\sqrt T)\). Using (5) and integrating the failure tail \(e^{-u}\) proves the stated upper for every dual tree, hence for the primal. This upper needs only the explicitly small coarse-assignment covers; it does not imply the same bound for all games having the critical SM profile.

## Exact reproduction

The standard-library Python verifier independently checks finite product-fiber states and concrete witness predictions, exact exclusion count distribution and moments, actual OR-product improvements by exhaustive outcome tapes, dyadic profile/cover ledgers, and the pair-max stopping inequality on rational controls. These are finite reproducibility checks, not a substitute for the general proof. Run \`bash replay.sh\` (outputs must be byte-identical). No hardware benchmark is asserted.
