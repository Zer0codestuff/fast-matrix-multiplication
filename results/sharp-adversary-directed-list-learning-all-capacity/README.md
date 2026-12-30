# Adversary-directed list learning: sharp, capacity-independent minimax rates

This work resolves the theoretical full-information list extension of the
adversary-directed online learning problem, and the sharp agnostic fixed-order
frontier together with a deterministic lower obstruction to removing list-size
factors. It is an abstract prediction game,
not an actual model, text decoder, sampling implementation or hardware result.

## 1. Results, model, and prior art

Fix a positive integer k. A nonempty concept class H maps instances x to nonempty sets
h(x) of acceptable labels from an arbitrary alphabet Y. The usual single-valued
class is the important special case |h(x)|=1; the equal-capacity list
comparator case |h(x)|=k is also included. An announced multiset of T instances
is indexed by [T]. Each round an adversary selects an unused index, reveals
its instance, the learner chooses a distribution over lists of at most k
labels, and the adversary supplies a label without seeing the current sampled
list. Correctness is membership of the revealed label in the list. Every
label is revealed even upon a mistake. The benchmark is the best fixed h's
membership correctness on the actual sequence. In the realizable game it
suffices that a single h accepts every revealed label. No properness,
censored feedback, or fixed known order is assumed.

For a finite set A of distinct occurrence indices (which may represent repeated
instances), say that A is perfectly k-shattered by V if there is a complete
(k+1)-ary decision tree of depth |A|, with each root-to-leaf path querying
exactly those indices once, distinct outgoing labels at each node, and
each path accepted by one member of V. The empty set is perfectly shattered
iff V is nonempty. Let d be the supremum of possible |A| over all finite
multisets and their indexed perfect trees. This is the perfect list dimension.
Let L_k be the standard (k+1)-ary Littlestone dimension, with no announced
pool or requirement that all paths query the same occurrences.

Write D=min(d,T), treating infinite d as T. Over all classes of perfect
list dimension at most d and all announced T-pools, the following minimax
orders hold with **absolute constants independent of k,d,T and |Y|**,
where the supremum includes arbitrary alphabets (finite ones suffice for
the lower bounds):
* expected realizable mistakes: Theta(D log(eT/D));
* expected agnostic regret: Theta(sqrt(DT)).

Dimension zero gives zero. Both lower bounds can be witnessed by singleton
comparator classes, or by classes in which every comparator is an exact
k-list at every point. If an alphabet with at most k labels is fixed in
advance, always cover it, so no nonzero universal lower is asserted for
that degenerate restriction. We also obtain a deterministic realizable
upper bound O(kD log(1+T/(kD))); its sharp joint k-dependence is not claimed.

For every fixed k and every fixed class, deterministic and randomized
realizable learning have the same T-rate trichotomy:
* L_k=0: zero mistakes; 0<L_k<infinity: Theta(1);
* L_k=infinity and d finite: Theta(log(eT));
* d=infinity: Theta(T).
The implicit class-specific constants may depend on k and the class.

Agnostic learnability (o(T) expected regret) is equivalent to finite perfect
list dimension for any fixed k. If every comparator is an exact k-list at
every point, there is the class-specific regret trichotomy: d=0 gives zero,
0<d<infinity gives Theta_{H,k}(sqrt(T)), and d=infinity gives
Theta_k(T). For singleton comparators with k>1 an individual finite-dimensional
class can have smaller regret, so we do not claim that class-specific
square-root lower in the singleton case.

### Current exact comparator

Hanneke and Shaeiri, [A Theory of Adversary-Directed Online Learning,
arXiv:2612.00319v1](https://arxiv.org/html/2612.00319v1), §3.2 and
Theorems 1.1–1.2 introduce the known-multiset game for single-label
prediction; their §5 explicitly leaves list adversary-directed learning
open. Their Max-Shatter argument (Lemma 4.1) is credited here.
Moran, Sharon, Tsubari and Yosebashvili, [List Online Classification,
COLT 2023](https://proceedings.mlr.press/v195/moran23a/moran23a.pdf),
Theorems 4–6 define standard (unannounced-instance) list Littlestone
dimension, characterize standard list realizability/agnostic learnability,
and emphasize the difference between multi-list and singleton comparator
lower bounds. Hanneke–Shaeiri's known-order [A Trichotomy for List Transductive Online Learning, ICML 2025](https://proceedings.mlr.press/v267/hanneke25b.html) uses level-constrained tree dimensions, not a preannounced but adversarially ordered multiset. The primary indexed [Definition 2.14, p.6](https://openreview.net/pdf?id=4gUVnk2Hyo#page=6) requires the same instance at every node at a given level, and the [p.8 Directions](https://openreview.net/pdf?id=4gUVnk2Hyo#page=8) explicitly ask about removing the list-size factor in their deterministic realizable logarithmic upper bound. Section 7 below proves a counterexample to that removal even in dimension one, gives a positive removal for randomized realizable learning, and resolves log-free agnostic regret in their exact level-constrained dimension. Our perfect dimension
keeps occurrences and order choices literal.

We credit the public prior
[Sharp log-free adversary-directed multiclass online regret](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/main/results/sharp-log-free-adversary-directed-multiclass-regret)
(source 3b364f02) for weighted shatter counting and log-free one-sided covers
when k=1, and
Ashkezari–Ben-David [Optimal Multiclass Online Regret with Arbitrary Label
Spaces, arXiv:2610.32339v1, §§5–7](https://arxiv.org/html/2610.32339v1)
for the finite-bank correctness chaining. A literal top-k version of the
previous deterministic update-schedule proof gives a count proportional
to k and an agnostic O(sqrt(k d T)) bound. The genuinely new part here
is to avoid that factor entirely: allocate list marginals to the
nonextending shatter subsets; then use a **soft, comparator-conditional
update likelihood ratio**, controlling its entropy by potential drop
and the actual surplus correctness. An exponential tilted-mass bound
turns the latter into a fine-scale fractional cover adequate for chaining.
This proves the full all-k result without any alphabet, capacity, or
horizon logarithm. See Sections 2–5. We give all proof details, not merely
apply a prior theorem with a renamed dimension.

Primary arXiv, conference and GitHub searches through Dec 30 2026 for
adversary-directed k-list, perfect list dimension, and exact minimax
list regret did not identify an equal-scope result. The ordinary
unannounced-context all-k frontier and ordinary single-label exact
known-pool result are explicitly distinct prior results, not claimed here.

## 2. Indexed shatter potential and randomized list marginals

The indexed shatter property is hereditary under removal of indices: prune
a node querying an excluded index by retaining any one child everywhere
such a node occurs. Each surviving path uses all retained indices exactly
once and is accepted by an original comparator. Also if a set of indices A
not containing i is perfectly shattered in each of k+1 restricted spaces
V_y={h in V:y in h(x_i)} for distinct labels y, then A+i is perfectly
shattered in V by attaching these witness trees to the indicated root.
These statements permit multiplicities of instances and multi-valued
comparators without confusing them with distinct-coordinate trees.

For a positive weight w, a current nonempty version space V, and remaining
indices S, define
  F(V,S)=sum_{A subset S perfectly k-shattered in V} w^{|A|}.
At the current index i, put S'=S\{i}. Let U=F(V,S'), and let I be the
sum of weights w^{|A|} of sets A subset S' for which A+i is perfectly
shattered in V. Necessarily these A are perfectly shattered in V by
heredity. Thus 0<=I<=U and the parent potential is exactly U+w I.
For each y, define A_y=F(V_y,S'), with empty potential 0.
Let O_y be the mass of its perfectly shattered subsets *not* in the
extension family counted by I. Each subset outside that extension
family belongs to at most k different child families, since any
k+1 would permit the root extension. Hence
  sum_y O_y <= k(U-I),    0<=O_y<=U-I,    A_y<=I+O_y.        (1)
In particular only finitely many labels have O_y>0, even for an infinite
alphabet. If U>I define marginal inclusion p_y=O_y/(U-I).
If U=I set all p_y=0. Either way 0<=p_y<=1 and sum_y p_y<=k.
These are realizable as the inclusion probabilities of a random list
of at most k labels: the finite polytope [0,1]^m intersect sum p<=k has
only zero/one vertices (two fractional coordinates can be perturbed
oppositely; one fractional coordinate cannot lie on an integer-sum
tight face and can otherwise be perturbed). Empty lists can be padded
if exactly k output labels are required, without increasing losses.

Set u=I/U, r_y=A_y/U (U>=1). Equation (1) gives the crucial inequality
  r_y <= u+(1-u)p_y,              0<=u,r_y<=1.              (2)
A realized update restricting V to V_y yields potential U r_y;
skipping the update yields U. In either case discard current occurrence.
On every comparator-preserving trajectory the potential is nonincreasing
and at least one. With initial d and T,
  F0 <= sum_{j=0}^{min(d,T)} binom(T,j) w^j,
and if Tw>=d>=1 with d<=T,
  F0 <= (eTw/d)^d.                                         (3)
For the latter multiply each summand by (d/(Tw))^{j-d}>=1,
include the remaining nonnegative binomial terms, and use
(1+d/T)^T<=e^d.

### Realizable upper bounds

For randomized learnability use w=1, the marginal rule above, and update
on every revealed label, whether or not a sampled list erred. Equation (2)
implies
  A_y/F(V,S) <= [u+(1-u)p_y]/(1+u) <= (1+p_y)/2.
The second inequality follows by subtraction: (1+p_y)(1+u)-2[u+(1-u)p_y]=(1-u)(1-p_y)+2up_y>=0.
The conditional expected mistake 1-p_y is therefore at most
2 log(F(V,S)/A_y) by -log z>=1-z. These deterministic inequalities
telescope along every realizable path, giving at most 2 log F0
expected mistakes, hence O(D log(eT/D)) uniformly in k.

For a deterministic list, use w=1/k and predict k distinct labels having
largest A_y (or all positive-score labels if fewer exist). A maximum
exists since only finitely many score values over subsets of S' are
possible. If y is missed, k+1 chosen-or-actual labels all have score
at least A_y. Each set outside the extension family occurs in at
most k of these child families, each extending set at most k+1.
Consequently (k+1)A_y<=k(U-I)+(k+1)I=kU+I=kF.
Update on every label. On each mistake the potential drops by k/(k+1);
taking logs gives
  deterministic mistakes <= log F0/log(1+1/k).
If T>=kD, (3) and log(1+1/k)>=1/(k+1) give the asserted bound;
if T<kD use log F0<=T log(1+1/k). These together are
O(kD log(1+T/(kD))), with no assertion of sharp variable-k constants.

## 3. Soft update expert prior with a comparator-conditional change of law

This section is the new capacity-independent agnostic mechanism.
Assume 1<=d<=T. Fix a scale 0<epsilon<=1/4, use weight w=epsilon,
and at every history use the fractional list marginals from §2.
After seeing y, a random virtual expert restricts to V_y with probability
  alpha_y = epsilon r_y/(1-epsilon+epsilon r_y)             (4)
and otherwise retains V. It discards the used index irrespective of update.
Use some default list and empty-state convention on unsupported histories
(if r_y=0 the expert skips). This is a fixed prior P over deterministic
*fractional prediction* experts, whose outputs are feasible marginal
vectors rather than actual draws. There is a finite such prior: r_y is a
ratio of two sums of weights of subsets of the original finite index set,
and hence only finitely many threshold values (4) can occur. For each
time choose a random interval from the finite partition of [0,1] by all
these thresholds, weighted by interval length. The seed of T intervals
is a finite deterministic expert, deciding whether to update by the
chosen interval and current threshold. Zero-length or boundary intervals
can be omitted. This construction is purely theoretical; no efficient
enumeration in T is claimed.

Fix an actual full labeled path of the announced pool and a comparator h.
Define an auxiliary seed law Q on this path as follows. On a correct-for-h
round, choose an update with probability epsilon, otherwise skip.
On a wrong-for-h round, always skip. Within the chosen outcome draw
the seed interval according to its prior conditional distribution. These
choices can depend on previous seed choices and hence on the current V.
This law preserves h in V. If h accepts y then A_y>=1 so an update
has strictly positive prior probability. A skip always has positive
probability. Thus Q is absolutely continuous with respect to P.
Write L=log F0. At an update with h correct, the likelihood ratio
factor (Q/P) is
  (1-epsilon+epsilon r_y)/r_y <= 1/r_y.
At a skip on a correct-for-h round it is 1-epsilon+epsilon r_y<=1.
At a wrong-for-h round it is
  (1-epsilon+epsilon r_y)/(1-epsilon) <= exp(2 epsilon r_y).
On every Q-supported trajectory,
  sum_{updates} -log r_y <= L,
  sum_t u_t <= L/log(1+epsilon) <= 2L/epsilon
by the literal potential decrease from §2 and concavity
log(1+epsilon u)>=u log(1+epsilon). Define
  F_h(v)=sum_{t:h accepts y_t} (1-p_{v,t}(y_t)),
  P_h(v)=sum_{t:h rejects y_t} p_{v,t}(y_t).
These are the fractional correctness deficit and surplus. Since
r_y<=u+p_y, multiplying the likelihood factors gives the pathwise inequality
  log(Q(v)/P(v)) <= 5L+2 epsilon P_h(v).                   (5)
This holds for every seed in Q's support, not just in expectation.

Moreover 1-p_y<=(1-r_y)+u by (2). Under Q, each correct-for-h
round independently conditional on previous seed choices schedules an
update with probability epsilon, so its expected log-potential drop
charges epsilon(1-r_y). Formally, sum
  log(parent/child)=log(1+epsilon u)+1{update}(-log r_y)
and take Q expectations conditional on the fixed path and previous
seeds; update term is used only when r_y>0. Summing and using the
nonnegative terminal log potential gives
  E_Q F_h(v) <= 3L/epsilon.                                (6)
The key is that (5) measures the entropy penalty on wrong-comparator
rounds by **surplus expert correctness**, not by their number.
A hard update schedule targeting small marginal deficits would instead
pay a factor k. We now exploit this surplus in the agnostic dual game.

## 4. Fractional covers in the dual stochastic game

For a fixed announced pool and T, use the union E of the finite prior
banks described below. An expert chooses a feasible fractional list
vector p_{v,t}; their mixtures remain feasible. In the dual stochastic
game the adversary chooses an unused index from the announced pool,
then a finitely supported law q_t on labels, then draws Y_t from it.
At a history define
  b_t = max_{v in E} sum_y q_t(y) p_{v,t}(y),
  C_t(v)=p_{v,t}(Y_t),   C_t(h)=1{Y_t in h(x_t)},
  M_v=sum_t(C_t(v)-E[C_t(v)|past]),
  W_v=sum_t(C_t(v)-b_t), W_h=sum_t(C_t(h)-b_t).
Always W_v<=M_v, and
  P_h(v)-F_h(v)=W_v-W_h.
In particular for a comparator with W_h>=0,
  P_h(v)<=F_h(v)+M_v.                                     (7)

For completeness the finite-bank minimax upper bound on regret is
sup over these legal stochastic trees of E max_h W_h.
At each history and chosen next index, the learner takes a mixture over
finite E, and the continuation value is bounded. The one-round minimum
over its compact simplex of the maximum payoff over labels interchanges
with the maximum over finitely supported label laws by finite-dimensional
linear minimax (or Sion). One direct finite reduction is that every
current expert has finite prediction support; outside their finite union
all current rewards are zero, so a sequence of labels approaching the
supremum of the continuation there suffices. For fixed q_t its best
mixture reward is b_t. Backwards induction over legal unused indices
proves the dual statement and provides a deterministic probability
mixture strategy with the same bound on conditional-expected-loss
regret on every legal path. An epsilon approximation at finitely many
nodes handles any unattained adversary supremum. The expected sampled
regret equals expected mixture regret under any adversary not seeing the
current private draw. Comparator maximum is attained in its finite
integer range. No topological assumption on H is used.

For each fixed deterministic seed expert its martingale difference is
centered and has conditional range length one, since C_t(v) in [0,1].
Thus
  E exp(a M_v) <= exp(a^2 T/8).                             (8)

It suffices to handle T>=1024^2 d; smaller T is bounded by the trivial
T<=1024 sqrt(dT). For j=0,...,J let s_j=T/4^j with J the largest integer
satisfying s_j>=1024 sqrt(dT). Set
  epsilon_j=256d(j+1)/s_j, w_j=epsilon_j, L_j=log F_{0,j}.
These parameters are deterministic. Since J<= (log_4(T/d))/2,
(j+1)/sqrt(T/d)<=1; epsilon_j<=1/4. Equation (3) gives
  L_j<=d[1+log 256+j log4+log(j+1)]<=7d(j+1).
Thus 3L_j/epsilon_j<=21s_j/256<s_j/8, and (6) implies
Q(F_h>s_j)<1/8 for every h on every path.
Put
  K_j=5L_j+2epsilon_j s_j <= 547d(j+1),
  B_j=2epsilon_j T+sqrt(T[K_j+tau+(j+3)log2])
for a tail parameter tau>=0.

For each scale j define the path-dependent tilted bad mass
  Z_j = integral exp(2epsilon_j M_v) 1{M_v>B_j} dP_j(v).
By (8), using exponent 4B_j/T>=2epsilon_j and B_j>=2epsilon_j T,
  E[exp(2epsilon_j M_v)1{M_v>B_j}]
  <= exp(2epsilon_j B_j-2B_j^2/T)
  <= exp(-B_j^2/T).
Consequently E Z_j<=exp(-K_j-tau) 2^{-j-3}, and by Markov,
except on an event of probability at most exp(-tau)2^{-j-1},
Z_j<=exp(-K_j)/4. A union bound over j has failure <=exp(-tau).

On the simultaneous good event, for **every** hindsight comparator with
W_h>=0, let Q be its auxiliary path law at scale j. For F_h<=s_j,
(5) and (7) imply log(Q/P_j)<=K_j+2epsilon_j M_v.
Therefore
  Q(F_h<=s_j,M_v>B_j) <= exp(K_j) Z_j <=1/4.
Combining with the F_h tail, the set
  G_j(h)={v : F_h(v)<=s_j and M_v<=B_j}
has Q mass>=1/2. On this set the same likelihood bound is at most
K_j+2epsilon_j B_j. Hence
  P_j(G_j(h)) >= 1/gamma_j,
  gamma_j=2 exp(K_j+2epsilon_j B_j).                         (9)
The event and denominator are common to all such h. This is a
fractional one-sided deficit cover under the dual law with a controlled
martingale as well; no union bound over comparators has been used.
The entropy bound is capacity-independent because
  epsilon_j T <= (j+1)sqrt(dT)/4,
  B_j = O(sqrt(1+tau)(j+1)sqrt(dT)),
  log gamma_j = O((1+tau)d(j+1)^2).                         (10)
Indeed epsilon_j^2 T<=d(j+1)^2/16, epsilon_j sqrt(T)<=sqrt(d)(j+1)/4,
and K_j=O(d(j+1)). These estimates follow from the terminal scale
s_j>=1024 sqrt(dT); important fine scales are reached without any
factor k. Compare the deterministic Max-Shatter generalized rule,
which updates only after a k/(k+1) potential drop and would pay that
factor in its schedule count.

## 5. Chaining from the new tilted fractional cover

We supply the chaining argument in full to account for fractional
correctness and legal adaptive index choices. For fixed ordered
experts v,u define
  D(v,u)=sum_t (C_t(v)-C_t(u))^2.
For 0<theta<=1/2 the conditional exponential argument applied to
X_t=C_t(v)-C_t(u) in [-1,1] gives
  Pr(M_v-M_u>theta D(v,u)+a/theta)<=exp(-a).                 (11)
Indeed exp(theta X-theta^2 X^2)<=1+theta X follows from
log(1+z)>=z-z^2 for |z|<=1/2. Center using the conditional mean of X,
multiply the resulting supermartingale factors and use Markov.
It applies to real marginal correctness, not only binary indicators.

Choose eta_j=2^{-j-4} for j>=1 and
  a'_j=tau+log gamma_j+log gamma_{j-1}+2 log(1/eta_j).
For deterministic theta_j fixed below, the prior product mass of
adjacent pairs violating (11) has expectation <=exp(-a'_j).
Markov bounds the probability that it exceeds
eta_j/(gamma_j gamma_{j-1}) by exp(-tau)eta_j.
Take the common event of §4 and these pair bounds, of failure
probability <=2 exp(-tau).

On this path fix h with W_h>=0. Independently sample v_j from P_j
conditioned on its actual set G_j(h). These sets have conditional
denominator at least 1/gamma_j by (9). The auxiliary probability
of any adjacent violation is at most sum eta_j<1, so a chain exists
satisfying all pair bounds and all G_j conditions. The auxiliary
samples prove existence only; the true expert losses need not be
independent.

For every chosen v,
  D(v,h)<=sum_t |C_t(v)-C_t(h)|=F_h(v)+P_h(v)<=2F_h(v)+M_v
by (7). The squared Euclidean triangle bound gives
  D(v_j,v_{j-1})<=K'_j:=2(2s_j+2s_{j-1}+B_j+B_{j-1}).
With theta_j=min(1/2,sqrt(a'_j/K'_j)) the pair increment is at
most 2 sqrt(a'_j K'_j)+4a'_j (use theta=1/2 when K'=0).
Moreover W_h<=W_{v_J}+s_J<=M_{v_J}+s_J, so telescoping yields
  W_h <= B_0+s_J+sum_{j=1}^J [2 sqrt(a'_j K'_j)+4a'_j].   (12)
If W_h<0 the bound is immediate.

Write A=1+tau and x=T/d. By (10), a'_j=O(A d(j+1)^2),
B_j=O(sqrt(A)(j+1)sqrt(dT)). The parts of the sum involving the
s_j are O(sqrt(A dT)) because sum (j+1)2^{-j} converges.
Those involving B_j+B_{j-1} are
O(A^{3/4} d^{3/4} T^{1/4}(J+1)^{5/2}), and the linear terms
are O(A d(J+1)^3). Since J<=log_4 x, the ratios
x^{-1/4}(1+log x)^{5/2} and x^{-1/2}(1+log x)^3 are bounded
over x>=1. Finally s_J<4096 sqrt(dT) by maximality, and B0
obeys the same type of bound. Thus (12) is <=C(1+tau)sqrt(dT)
with an absolute constant, on the stated common event.
Tail integration now gives E max_h W_h=O(sqrt(dT)) uniformly over
legal stochastic trees. Minimax proves the full capacity-independent
agnostic upper bound. This proof includes the case k=1, but the
single-label theorem itself is a prior result; the new entropy
mechanism crucially removes the variable-k difficulty of hard updates.

## 6. Matching all-k lower bounds and class-specific regimes

### Worst-case realizable

Let D=min(d,T), m=floor(T/D). Use D independent groups of m ordered
distinct points. Two disjoint label pools A and B have k labels each.
Within a group a threshold chooses pool A on the points at or before
a cut in {0,...,m}, B after it. An exact k-list comparator outputs the
chosen pool; a singleton comparator freely chooses one label of the
chosen pool independently at every point. No other restrictions
are needed. Take the product across groups.

Each group's perfect dimension is exactly one even allowing repeated
occurrences. A repeated point cannot be used twice in a perfect tree:
after its first revealed label its pool is fixed, hence the later
node there has at most k possible labels. Any pair of distinct
points x<x' fails perfect shattering: with x as root one B label
fixes x' to B; with x' as root one A label fixes x to A. Every choice
of k+1 labels from the two pools contains labels from both, so the
respective bad child is unavoidable. By heredity no larger subset
is perfectly shattered. The product class has perfect dimension D:
one point from each group realizes every tree path using any k+1
labels, and a larger multiset would contain at least two occurrences
in some group, contrary to its hereditary perfect two-point obstruction.
Other groups cannot help witness constraints within that group.

Announce the Dm group points, padding with copies of one fixed point
if necessary. Within each group maintain feasible cut positions,
query a midpoint that splits them into two sets of sizes at least
the floor of half, and reveal a uniformly random label among all 2k.
The learner has correctness probability at most 1/2; the label
restricts the cut to the corresponding half. While there are at
least two feasible cuts, every midpoint used is a new point.
There are at least floor(log_2(m+1)) such rounds. Finally choose a
remaining feasible comparator, with earlier singleton labels fixed
as actually revealed, and fill the remaining announced points with
its accepted labels. Thus the whole sequence law can be sampled
independently of learner actions and is realizable. Expected mistakes
are at least (D/2) floor(log_2(m+1))=Omega(D log(eT/D)),
uniformly in k. Padding never subtracts mistakes.

### Worst-case agnostic

Use the same D independent groups, each now having m distinct points;
in each group a comparator chooses a single pool A or B for all its
points (singleton choices inside this pool are arbitrary per point,
or its exact k-list is the pool). Again perfect dimension D:
after a root label the pool for that group is fixed, so no second
perfect level in that group is possible even on repeated coordinates.
On each of the m points independently reveal a uniform label among
2k; learner correctness probability<=1/2. The group comparator
selects the majority pool; in the singleton version it matches the
actual label on every point belonging to that pool. Its expected
advantage is E|S_m|/2 for a fair unit-sign sum S_m.
E S_m^2=m, E S_m^4<=3m^2, so interpolation gives E|S_m|>=sqrt(m/3).
Fill any extra announced copies after the group rounds with labels
accepted by that comparator (consistent with its earlier choices).
This fixes a distribution on sequences independent of the learner.
The group advantages add, yielding Omega(sqrt(DT)) with an absolute
constant for every k, both comparator models. Combined with §5
this is the sharp universal all-parameter theorem.

### Trichotomies and exact qualitative characterization

The ordinary (unannounced) k-list SOA predicts k labels of maximal
child rank L_k, so every mistake lowers rank by at least one:
if k+1 children retained rank L_k, root concatenation would increase it.
Thus finite L_k gives bounded deterministic mistakes, and a nonzero
rank gives a one-round expected lower >=1/(k+1), also for longer
horizons by announcing copies of the point and filling consistently.

If ordinary L_k is infinite, take a complete (k+1)-ary shattered
tree of depth r=floor(log_{k+1} T) for large T. Its internal
nodes number <=T. Announce one indexed occurrence per node plus
padding, traverse a random uniform outgoing-label path, and fill
the remaining occurrences by a witnessing comparator. It is a legal
known-pool game regardless of repeated instances. Expected mistakes
>=r/(k+1). If d is finite the upper bounds of §2 match the log T
rate for fixed k and class. If d is infinite, choose a perfectly
shattered indexed T-pool (prune from a larger witness if necessary)
and traverse uniform labels from the k+1 outgoing edges at each node.
This gives T/(k+1) expected mistakes/regret on a realizable path, and
a deterministic adversary can force T mistakes against any fixed
deterministic learner by picking an omitted edge. The finite-d
agnostic upper then proves the stated iff characterization.

Finally assume all comparators have exactly k labels at every point.
If d=0 the union at each point is of size <=k, so covering it makes
no errors. Otherwise there is a point at which the union exceeds k
and two distinct comparator lists A',B' of size k. Announce T copies
of this point and draw all labels uniformly in A' union B'. Every
learner has mean correctness<=k/|A' union B'|. Each of these
comparators has that exact mean, and their correctness difference
per round is a symmetric variable in {-1,0,1} with positive variance
2|A'\B'|/|A' union B'|. The expected maximum of their two sums
is their common mean plus half expected absolute difference; the
same second/fourth moment interpolation (the fourth moment sum is
O_{H,k}(T^2)) gives Omega_{H,k}(sqrt(T)). For finite d>0, §5 supplies
the square-root upper. This does not claim square-root regret for
every singleton comparator class at extra list capacity.

## 7. Fixed-order transductive dimension: exact agnostic frontier and
the deterministic list-size obstruction

For a fixed-order announced tape, define a subset A of occurrence indices
to be shattered if the complete (k+1)-ary witness tree visits the indices
in their inherited fixed order on all paths. The supremum of possible
|A| over tapes is exactly the level-constrained (k+1)-Littlestone dimension
(Definition 2.14 of Hanneke–Shaeiri for single-valued comparators).
Repeated instances are allowed, as in the actual tape, with distinct
indices.

Every argument in §§2–5 applies with this smaller shatter family:
heredity holds by pruning excluded levels; overlap lift holds since
the current index is the first remaining index and all attached
witnesses follow the same inherited suffix order. The initial count (3)
uses the level-constrained dimension instead. The legal dual history
tree has no adversary choice of next index, so the same backwards
induction applies literally. The agnostic lower pool groups in §6
use a fixed sequence of group points; their ordinary perfect dimension
and level-constrained dimension both D (one group point per level is
a witness). Thus for the known-order game, the universal agnostic
regret is exactly Theta(sqrt(T min(D_level,T))) with absolute constants
independent of k and alphabet, improving the previous logarithmic and
list-size overhead in the precise level-constrained dimension. The
randomized realizable bound O(D_level log(eT/D_level)) also has no
capacity factor (no sharp fixed-order realizable lower in D_level
alone is asserted).

The ICML 2025 question about dropping list-size factors from the
*deterministic* realizable logarithmic upper cannot hold as a uniform
dimension-based bound. In fact for each fixed k>=2 there is a singleton
class H_k with perfect and level-constrained dimension one on which
the deterministic worst-case realizable mistakes are Omega(k log T)
for all sufficiently large T (threshold allowed to depend on k).
Here is a separate finite obstruction.

For n points with labels {1,...,k,*}, choose an independent uniform color
a_{ij} in [k] for each ordered pair of distinct points i,j.
The class consists of all assignments h avoiding the one forbidden
tuple (h(i),h(j))=(a_{ij},a_{ji}) on every unordered pair.
The safe label * never participates in any constraint. Each point
has all k+1 labels supported (put all other points safe). Any pair
has a missing tuple; since the entire alphabet has k+1 labels and
we have singleton comparators, a perfect two-point tree would have
to realize every tuple. A repeated point cannot be queried twice in
a perfect tree. Heredity thus gives both dimensions exactly one.

Announce the fixed tape of n points in increasing order. Against a
deterministic learner, call the current point j free if no previously
forced point i satisfies h(i)=a_{ij}. At each free point reveal
any omitted label in the learner's k-list, and call this point forced.
At every nonfree point reveal *. All these decisions are consistent
with an eventual total assignment in H: free choices violate no
earlier pair constraints, and safe choices violate none; every
partial assignment can in fact be extended by all-safe remaining
labels. Thus there is at least one error at every forced point.

If at most t points are forced, their outgoing color buckets cover
all other vertices: for each other j there is a forced i with
h(i)=a_{ij}. For fixed M of size s<=t and fixed labels h(i) on M,
the probability that every j outside M is so covered is at most
  [1-(1-1/k)^s]^{n-s}
  <= exp(-(n-t)(1-1/k)^t).
Each ordered color to an outside vertex is independent; allowing
the safe label for i can only decrease coverage probability. We
ignore the earlier-in-order constraint, which enlarges the event.
A union over subsets and labels bounds the probability that any such
cover exists by
  (t+1) [n(k+1)]^t exp(-(n-t)(1-1/k)^t).
Set t=floor(k log(n)/8). For k>=2, log(1-1/k)>=-2/k,
so the survival probability is >=n^{-1/4}. For each fixed k the
displayed union bound tends to zero as n tends to infinity:
its positive log terms are O(k(log n)^2), and its negative term
is at most -n^{3/4}/2 for large n. Thus for every such n there is
a literal color bank admitting no bucket cover of size <=t.
Against every deterministic learner the above realizable adversary
forces >t mistakes on the same announced ordered tape (its choice
of labels may depend on the deterministic learner).

To obtain one fixed infinite class H_k, take disjoint domains of
the hard finite examples for every sufficiently large n, put any
single forbidden non-safe tuple on pairs in different domains, and
allow all assignments satisfying the constraints. The safe label
elsewhere extends every original within-domain assignment. All
pair obstructions survive, dimension stays one, and every large n
has its original fixed tape. This proves an asymptotically unavoidable
coefficient proportional to k, not just a small-horizon counterexample.
For k=1 ordinary thresholds supply the familiar logarithmic example.
Thus a capacity-free deterministic O(D_level log T) bound with
absolute constants is false, whereas the randomized capacity-free
bound and sharp agnostic order hold by the above proof.

## 8. Exact reproduction and limits

The analytical proof is above. The standard-library-only verifier checks
actual finite indexed shattering trees (including repeated instances),
the weighted overlap and child marginals with exact rational arithmetic,
complete small path laws P and comparator-conditioned Q, literal
potential ratios and deficit/surplus/likelihood bounds, exact elementary
one-round game/cover scale and lower-bank moment controls. No simulation
is substituted for any asymptotic assertion. Run ./replay.sh to reproduce
evidence.json exactly. No measured training or GPU claim is made.
