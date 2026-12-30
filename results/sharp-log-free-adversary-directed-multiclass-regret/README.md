# Sharp log-free adversary-directed multiclass online regret

**Theorem.** For every nonempty class `C` of total functions from an arbitrary instance space to an arbitrary label set, write `d = PLD(C)` for its perfect Littlestone dimension. In the full-information adversary-directed online prediction game, the universal minimax expected regret at horizon `T` is

\[
  \Theta\bigl(\sqrt{T\min(d,T)}\bigr).
\]

The implied positive constants are absolute. Dimension zero gives zero regret, and infinite dimension means linear regret. The lower bound even uses an oblivious distribution on legal labeled sequences. This closes the logarithmic gap in Hanneke and Shaeiri's new adversary-directed model. It is an information-theoretic result, not a computationally efficient prediction algorithm, hardware performance measurement, or an assertion about bandit feedback or proper learning.

## 1. Model and prior art

A learner is given a list of `T` unlabeled instances, with arbitrary multiplicities. At each round the adversary chooses an unused occurrence, the learner predicts a label, and the correct label is revealed. The adversary can adapt to past predictions and choose the current label with knowledge of the current prediction distribution, but not the learner's current private random draw. Regret is the number of incorrect predictions minus the minimum number of incorrect predictions in `C`, on the realized sequence. The minimax value is worst-case over announced lists. This is the model in [Hanneke--Shaeiri, A Theory of Adversary-Directed Online Learning, arXiv:2612.00319v1](https://arxiv.org/abs/2612.00319v1), §3.2 and Theorem 1.2; its Appendix B gives a logarithmically suboptimal upper bound (Lemma B.2) and the square-root lower (Lemma B.3). The proof below explicitly accounts for repeated instances. It does not conflate perfect Littlestone dimension with ordinary Littlestone dimension or the level-constrained version. Those can differ significantly.

[Ashkezari--Ben-David, Optimal Multiclass Online Regret with Arbitrary Label Spaces, arXiv:2610.32339v1](https://arxiv.org/abs/2610.32339v1), §§6--7, provides the finite-expert duality and fractional-cover chaining machinery used here; we include the relevant argument in §4 and explicitly adapt the game tree to legal remaining occurrences. Their conventional context-adversarial result parameterizes ordinary Littlestone dimension, not PLD. The new ingredient that makes the sharper PLD result possible is §§2--3: a multiplicity-weighted shatter potential simultaneously charges local ambiguity to deleting *every* encountered occurrence, even when the version space is not updated. This yields a scale-sensitive one-sided fractional cover rather than a single total-mistake expert net. The coarse-scale cover mass no longer includes a horizon logarithm. Direct checked primary versions as of 2026-12-30; searches for later adversary-directed log-free PLD results found no equal-scope improvement. The lower argument in §5 is credited to the preceding model paper (with horizon clipping explicit).

A finite set `A` is perfectly shattered by `V` if there is a shattered complete binary decision tree of depth `|A|` whose internal instance labels belong to `A`; the two outgoing labels at each node differ. No root-to-leaf path can query an instance twice: the earlier edge already fixes the answer, so the two later distinct edges cannot both be realized. Consequently every path uses all of `A` exactly once. The empty set is perfectly shattered exactly when `V` is nonempty. If `y != z` and `V_y={h in V:h(x)=y}`, `V_z={h in V:h(x)=z}` both perfectly shatter `A`, then `x` cannot lie in `A`, and `V` perfectly shatters `A union {x}` by attaching the two witness trees below a new root querying `x`.

## 2. A weighted shatter potential

Fix a positive real scale parameter `lambda <= 1/4`. Let `m_x` be the multiplicity of `x` in the remaining list immediately before the current occurrence is presented. Define

\[
 F(V,m) = \sum_{\substack{A\subseteq\operatorname{supp}(m)\\ A\;\mathrm{perfectly\ shattered\ by}\;V}}\lambda^{|A|}\prod_{a\in A}m_a.
\]

It is nondecreasing under coordinatewise multiplicity growth and enlargement of `V`, and at least one for nonempty `V`. At a round on `x`, predict a label maximizing `F(V_y,m)`. A maximum exists whenever `V` is nonempty: only finitely many distinct sums of the weights of subsets of the finite remaining support are possible. Ties may be broken by any fixed choices. Use a fixed default label when `V` is empty. After this prediction always decrement `m_x` by one; possibly also restrict `V` to the revealed label, as determined by an expert's prescribed update schedule.

Fix a comparator `h in C`, and consider any such path of version spaces whose updates occur only when `h` is correct. Thus `h` remains in `V` throughout. A **deficit** for this comparator is a round on which `h` is correct but the expert is not. For a deficit with revealed label `y`, call it good if `F(V_y,m) <= 3F(V,m)/4`, and bad otherwise.

A good deficit on which the version space is updated decreases the potential by a factor at most 3/4 (deleting the occurrence can only help). For a bad deficit, let `z` be the predicted label. The child families of perfectly shattered sets are both contained in the parent family; both have weight greater than `3F/4`, where `F=F(V,m)`, as `z` maximizes the child score. Their intersection therefore has weight greater than `F/2`. Every intersection set excludes `x` and lifts, injectively, to a parent perfectly shattered set containing `x`. Deleting one occurrence decreases the term of the lifted set by exactly `lambda` times the original intersection-set weight, because the multiplicity of `x` appears linearly. This remains true when the last occurrence is deleted. Thus the potential decreases by at least `lambda F/2`, **whether or not an update is scheduled**. Every round has nonincreasing potential, including rounds where the comparator is wrong.

Since along this path `F >= 1`, taking logarithms yields two global bounds, valid simultaneously for any comparator-preserving schedule:

\[
 \#\text{bad deficits}\le 2\log F_0/\lambda,\qquad
 \#\text{good scheduled deficits}\le \log F_0/\log(4/3),
 \tag{1}
\]

where `F_0` uses the full class and original multiplicities. Importantly the first bound does not restart after a scheduled update. With finite `d>=1` and `T lambda >= d`,

\[
 F_0\le \sum_{k=0}^d {T\choose k}\lambda^k \le (eT\lambda/d)^d.\tag{2}
\]

The first inequality counts index selections in the announced list, using only distinct-coordinate selections for each parent set. The second follows by multiplying each summand by `(d/(T lambda))^(k-d) >= 1` and including all binomial terms, then bounding `(1+d/T)^T <= e^d`.

## 3. Multiscale fractional deficit covers

Suppose `T >= 1024d`; smaller horizons need no sophisticated strategy since `T <= 32 sqrt(dT)`. For `j=0,...,J`, where `J` is the largest integer with `s_j = T/4^j >= 1024d(j+1)`, set

\[
 \lambda_j={256d(j+1)\over s_j},\quad L_j=32d(j+1),\quad
 m_j=\left\lfloor {s_j\over4(L_j+1)}\right\rfloor.
\]

Here `lambda_j<=1/4`, `s_j/[8(L_j+1)] <= m_j <= s_j/[4(L_j+1)]`, and `m_j>=1`. By (2), `log F_0 <= d(1+log 256+j log 4+log(j+1)) <= 7d(j+1)`. It follows from (1) that any schedule preserving `h` has at most `14s_j/256` bad deficits and strictly fewer than `L_j` updates at good deficits (`log(4/3)>1/4`).

For this scale define a finite family of deterministic experts, one per subset `U` of `[T]` of size at most `L=L_j`. Each runs the rule of §2 on the original list, restricts its version space to the observed label at exactly the scheduled times, and removes every encountered occurrence. An expert is defined for all histories, even if its version space empties. Put a fixed prior on the schedules with mass proportional to `m^(-|U|)`, where `m=m_j`.

On any realized legal labeled sequence and for any `h`, construct a finite tree of schedules starting with the empty schedule. At a node with partial schedule `U`, simulate future predictions with no more updates after its last scheduled time. If there are at least `m` good deficits after that time, give the node `m` children, appending respectively each of the first `m` such times. Otherwise it is a leaf. Extending an update schedule does not change any previous prediction, so all scheduled updates remain good deficits correct for `h`. Every branch therefore terminates before length `L` by (1). Each time interval through the next selected update contains at most `m` good deficits (including the selected one); the final interval contains fewer than `m`. Thus every leaf has at most `(L+1)m <= s_j/4` good deficits, and at most `14s_j/256` bad deficits. In particular its total deficit is at most `s_j`.

The node weight `m^(-|U|)` is exactly distributed among its children. The leaves are distinct increasing schedules, and their unnormalized weights sum to one. The prior mass of deficit-at-most-`s_j` experts is therefore at least `1/Z_j`, where

\[
 Z_j=\sum_{k=0}^{L}{T\choose k}m^{-k}\le(eT/(mL))^L.
\]

Here `m L<=T`, so the last bound is exactly the same scaled-binomial argument as (2). Also `m L >= s_j/16`. Hence

\[
 \log Z_j\le 32d(j+1)\log(16 e4^j)\le128d(j+1)^2.\tag{3}
\]

Take the common finite indexed expert family `E` as the disjoint union of these scale families, with priors `mu_j` supported on the scale-j bank. We proved that for every legal labeled sequence and comparator, good enough experts have prior mass at least `1/gamma_j`, where `gamma_j=exp(128d(j+1)^2)`. Crucially this is a uniform fractional *one-sided* cover at radius `s_j`: there is no guarantee on rounds when the comparator is wrong, and no horizon logarithm at coarse scales. The chaining below is designed for precisely this asymmetric guarantee.

## 4. Log-free chaining and legal adversary game

For completeness we give the required finite-bank chaining argument, adapting the generic mechanism of Ashkezari--Ben-David §§6--7 to legal histories of this game. At any history before a label is revealed, allow the adversary to pick an unused occurrence and then a finitely supported conditional distribution `q_t` on labels, with sampled label `Y_t`. For a fixed finite bank `E`, let `v_t` be expert `v`'s current prediction, and set

\[
 b_t=\max_{v\in E}q_t(v_t),\quad C_t(v)=1[v_t=Y_t],\quad
 M_v=\sum_t(C_t(v)-q_t(v_t)),\quad W_v=\sum_t(C_t(v)-b_t).
\]

For a comparator `h`, define `W_h` likewise using its actual predictions. A finite-bank minimax upper bound on expected regret is the supremum of `E max_h W_h` over these stochastic legal history trees. To see the duality, at a fixed state and fixed current occurrence, let `G(y)` be the bounded continuation value, with terminal value the comparator's maximum realized number of correct predictions. Choosing a distribution over the finite expert bank incurs current negative reward `-p(y)`, where `p(y)` is the total probability assigned to experts predicting `y`. The one-round minimax identity is

\[
 \min_p\sup_y[G(y)-p(y)] = \sup_{q\;\rm finitely\ supported}[E_qG(Y)-\max_{v\in E}q(v_t)].
\]

It is ordinary finite-dimensional linear minimax: the expert reward vector depends on `y` through the finitely many currently predicted labels, plus one other-label class; in that class use labels with `G(y)` approaching its supremum. The other-label class can be absent. Backward induction gives the identity, with `sup` over choices of remaining occurrence at each node. The same induction provides a deterministic probability-mixture strategy whose mixture regret is bounded on every legal labeled path. Its realized regret in expectation is the mixture regret in expectation even when the path depends on earlier private draws; the current draw is conditionally independent of the current label. An arbitrary label set causes no obstacle because the expert bank is finite at a fixed announced list and horizon. Comparator maximum is attained in its finite range of integer realized scores; no hypothesis-space compactness is needed.

Fix any such stochastic tree. Conditional Hoeffding gives for each fixed expert `P(M_v > sqrt(T a/2)) <= exp(-a)`. For ordered experts `v,u` set `D(v,u)=sum_t (C_t(v)-C_t(u))^2`, the realized number of correctness disagreements. For `0<theta<=1/2` and `a>0`,

\[
 P(M_v-M_u>\theta D(v,u)+a/\theta)\le e^{-a}.\tag{4}
\]

For the latter, write `X=C_t(v)-C_t(u) in {-1,0,1}` and its conditional mean `mu`. The elementary inequality `exp(theta X-theta^2 X^2)<=1+theta X` (equivalently `log(1+z)>=z-z^2` on `[-1/2,1/2]`) makes `exp(theta(X-mu)-theta^2 X^2)` have conditional mean at most one. Multiply these factors and use Markov. Predictability includes the adversary's current choice of occurrence, so no independence between rounds is used. Also `W_v<=M_v`.

Fix a tail parameter `tau>=0`, write `eta_j=2^(-j-4)`, and set

\[
 a_j=\tau+\log\gamma_j+2\log(1/\eta_j),\quad B_j=\sqrt{Ta_j/2},
\]
\[
 a'_j=\tau+\log\gamma_j+\log\gamma_{j-1}+2\log(1/\eta_j)\quad(j\ge1).
\]

For each scale, by the fixed-expert bound and Markov's inequality, the prior mass of experts with `M_v>B_j` is at most `eta_j/gamma_j` except with probability `eta_j exp(-tau)`. Likewise by (4) the product-prior mass of adjacent ordered pairs violating their (4) bound is at most `eta_j/(gamma_j gamma_{j-1})` except with that probability; the step parameters `theta_j` will be fixed deterministically below. A union bound gives all these mass statements simultaneously with probability at least `1-exp(-tau)/4`.

On this event, for **every** `h` there exists a chain `v_0,...,v_J` with each expert having deficit at most `s_j`, satisfying `M_{v_j}<=B_j`, and every pair satisfying its (4) upper bound. Indeed, independently draw each `v_j` from its respective prior conditioned on deficit at most `s_j`. By (3) the conditioning denominator is at least `1/gamma_j`, so each of the listed violations has conditional probability at most its `eta_j`. Their sum is less than one. This is a deterministic existence argument on the realized path, not a claim of independent stochastic expert losses or an impermissible union bound over the entire comparator class.

If `W_h>=0`, let `P_h(v)` count rounds on which `v` is correct and `h` is not, and `F_h(v)` the reverse count. Then `P_h(v)-F_h(v)=W_v-W_h<=M_v`. Hence `D(v_j,h)<=B_j+2s_j`. By the ordinary triangle inequality for Hamming distance on the binary correctness sequences,

\[
 D(v_j,v_{j-1})\le K_j:=B_j+B_{j-1}+2s_j+2s_{j-1}.
\]

Choose `theta_j=min(1/2,sqrt(a'_j/K_j))` (deterministic), with the evident `1/2` choice if `K_j=0`. On the chain, (4) gives an increment bound at most `2 sqrt(a'_j K_j)+4 a'_j`. Since `W_h<=W_{v_J}+s_J<=M_{v_J}+s_J`, telescoping gives

\[
 W_h\le B_0+s_J+\sum_{j=1}^J[2\sqrt{a'_j K_j}+4a'_j].\tag{5}
\]

For `W_h<0` the same bound is immediate. It holds simultaneously for all comparators without a union bound over `C`.

The right side is at most `C_0(1+tau)sqrt(dT)` for an absolute constant `C_0`. Here are explicit scale estimates. Write `A=1+tau` and `x=T/d`. Then `a_j,a'_j=O(A d(j+1)^2)`, `B_j=O(sqrt(A)(j+1)sqrt(dT))`, and the terms involving `s_{j-1}` under square roots sum to `O(sqrt(A dT))` using `sum_{j>=1}(j+1)2^(-j)<infinity`. The terms involving `B_j+B_{j-1}` sum to `O(A^(3/4) d^(3/4) T^(1/4)(J+1)^(5/2))`. The linear `a'_j` terms sum to `O(A d(J+1)^3)`. Since `J<=log_4 x`, both `x^(-1/4)(1+log x)^(5/2)` and `x^(-1/2)(1+log x)^3` are bounded for `x>=1`. Finally `s_J<4096d(J+2)` because the next scale fails its defining guard, again `O(sqrt(dT))`. These establish (5)'s asserted bound without a hidden horizon-dependent constant.

Consequently `P(max_h W_h>C_0(1+tau)sqrt(dT))<=exp(-tau)/4` for every `tau>=0`. Integration of this upper tail gives `E max_h W_h <= (5/4) C_0 sqrt(dT)`. Taking the supremum over legal stochastic trees and using the finite-expert duality proves the claimed upper bound. If `d=0` all hypotheses are the same function and matching it has zero regret; if `d>=T/1024` (including infinite dimension), the bound follows from the trivial upper `T` with an absolute constant as noted earlier.

## 5. Matching lower, credited to the model paper

For `q=min(d,T)>=1` (or `q=T` for infinite dimension), choose a perfectly shattered `q`-set and its witness tree. If starting with a larger tree, contract a query of each unwanted coordinate to one chosen child wherever it appears; every surviving root-to-leaf path retains exactly the desired distinct coordinates, so the pruned tree witnesses their perfect shattering. Announce `m=floor(T/q)` copies of each coordinate, with the remaining `T-mq` copies of any one of them.

At each tree level present the `m` copies of that node's coordinate, with independent fair labels from its two outgoing labels. Then take the majority edge (fixed tie rule) and move to the next level. Every complete path queries all `q` distinct coordinates, so this is a legal order of the preannounced copies. Along the resulting path there is a comparator agreeing with every majority. Give it all remaining copies with their comparator labels. The entire sequence law is fixed by the adversary's fair coins and is independent of the learner's actions; it can be sampled before play. The learner has expected at most `m/2` correct predictions in each fair block, whereas the path comparator gets `(m+|S_m|)/2`, with `S_m` the sum of `m` fair signs. The extras cannot cause a negative regret contribution relative to this comparator. The realized best comparator can only improve on it.

`E S_m^2=m` and `E S_m^4=3m^2-2m`; the second-moment inequality applied to `S_m^2` yields `P(|S_m|>=sqrt(m/2))>=1/12`, so `E|S_m|>=sqrt(m/2)/12`. Thus the minimax regret is at least `q sqrt(m)/(24 sqrt(2)) >= sqrt(q T)/48` since `qm>=T/2`. This is the lower-bound mechanism of Hanneke--Shaeiri Lemma B.3, written with explicit horizon clipping. Together with §4 this gives the full minimax rate for all horizons and classes.

## 6. Reproduction and limits

`verify.py` uses exact integer and rational arithmetic to exhaust finite binary/ternary hypothesis classes and check the actual weighted overlap-lift and single-occurrence decrement inequalities, and to traverse actual fractional-cover schedule trees at theorem-valid horizons/scales. It also checks the discrete scale ledger and fair-sign moments. The executable controls do not replace the proof for arbitrary label sets/horizons, nor do they estimate a production algorithm's runtime. Run `bash replay.sh`: the expected JSON is deterministic and committed to by `SHA256SUMS`.
