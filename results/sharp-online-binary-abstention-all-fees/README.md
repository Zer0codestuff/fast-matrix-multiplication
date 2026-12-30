# The sharp minimax frontier for binary online prediction with abstention

This is a full-information mathematical learning theorem. No data, training, model
access, censored label oracle, or implementation benchmark is involved.

## 1. Statement

A nonempty class H consists of binary functions on an arbitrary instance domain.
At each of T rounds an instance is supplied, the learner chooses a distribution
over actions 0, 1, abstain, and then a binary label is supplied without observing
the current sampled action. The expected loss of abstention is c, that of an
incorrect binary prediction is 1, and that of a correct prediction is 0.
The regret benchmark is the best fixed h in H on the actual sequence, with
ordinary binary loss (the benchmark does not abstain). The learner sees every
label. We bound the worst-case sum of conditional expected losses minus the
benchmark, and hence expected sampled regret even under nonanticipating
adaptive adversaries. This is the ordinary full-information model, not an
abstaining comparator or a label acquisition problem.

Let R(d,T,c) be the supremum of the minimax regret over all such classes of
Littlestone dimension at most d, where T>=1, d>=1 are integers.
Put D=min(d,T), x=T/D. There are absolute positive upper and lower constants,
independent of d,T,c, for the following entire frontier (all logs natural).

* c=0: zero regret.
* 0<c<1/4: R(d,T,c) = Theta(D min{c x, log(e x)/log((1-c)/c)}).
* 1/4<=c<=1/2: writing gamma=1/2-c,
  R(d,T,c)=Theta(D log(1+gamma sqrt(x))/gamma).
  At gamma=0 the quotient means sqrt(x).

Dimension zero has zero regret; infinite dimension permits worst-case regret
exactly cT for 0<=c<=1/2. For the lower bound in the finite-dimensional result
the dimension-minimized examples are finite classes, consisting of independent
groups of point functions plus zero. In particular for c close to 1/2 the exact
transition scale is T gamma^2/D rather than T/D: in the regime T gamma^2<=D
the rate is sqrt(DT); above it the rate is (D/gamma) log(1+gamma sqrt(T/D)).
The result gives the sharp small-fee dependence down to c decreasing arbitrarily
with T.

There is also a class-specific qualitative classification for every fixed
0<c<1/2:

* finite H: bounded regret (zero for a singleton, positive bounded order for
  every nonsingleton);
* infinite H with finite Littlestone dimension d: Theta_{c,d}(log(eT))
  regret, for **every** such H, not just for a worst-case class;
* infinite Littlestone dimension: regret exactly cT.

Thus allowing an arbitrarily small fixed abstention fee does not make an
infinite binary class learnable with bounded agnostic regret.

### Primary comparison and scope

Neu and Zhivotovskiy, *Fast Rates for Online Prediction with Abstention*,
COLT 2020, [§5.2 Corollary 13](https://proceedings.mlr.press/v125/neu20a/neu20a.pdf),
give the finite-Littlestone upper bound
d log(eT/d)/(2(1-2c)) intersect sqrt(dT log(eT/d)/2) for T>=d,
and their Theorem 9 lower bound is for finite N experts, with
c>=1/4. It does not characterize the class-specific infinite-class
case or the joint horizon/fee transition. The fixed positive fee finite-expert
constant-regret phenomenon is credited to that work; we do not claim it as new.
The finite-expert high-probability result of van der Hoeven et al.,
[A Regret-Variance Trade-Off in Online Learning, arXiv:2206.02656, §F](https://arxiv.org/abs/2206.02656),
is a different guarantee; the present theorem is for expected regret.
For c=1/2 the endpoint is the known optimal agnostic binary regret theorem,
Alon, Ben-Eliezer, Dagan, Moran, Naor and Yogev,
*Adversarial Laws of Large Numbers and Optimal Regret in Online Classification*,
[arXiv:2101.09054](https://arxiv.org/abs/2101.09054).
We explicitly credit the established fractional-cover and chaining machinery:
Block, Dagan, Rakhlin [arXiv:2102.01729, Definitions 6 and Theorem 13](https://arxiv.org/html/2102.01729)
and the recent arbitrary-label *without abstention* theorem Ashkezari and
Ben-David [arXiv:2610.32339v1, Sections 3, 5–7](https://arxiv.org/html/2610.32339v1).
The latter uses one-sided deficits for arbitrary labels, not the binary
symmetric balls here. We make no arbitrary-label transition claim. The
new ingredients in this theorem are the Bayes-dual disagreement drift,
localized chaining and peeling at its self-consistent scale, and independent
stopped random-walk lower constructions at the matching parameter scales,
together with the necessary infinite-class star restrictions and exact
small-fee mixability calculation. All necessary binary estimates are proved
below; no existing fast-rate conclusion is assumed. Searches of primary
arXiv, proceedings and public GitHub through Dec 30 2026 for matching
Littlestone/abstention, all-fee, lower-bound and fractional-cover terms
identified no equal statement. This is a conservative mathematical novelty
claim, not a practical efficiency claim or proof of absence of all earlier work.

## 2. Small fees: an exact one-round mixability calculation

Let q be the mixture weight predicting 1, and eta>0. The proposed mix losses
are
  M0(q)=-log(1-q+q exp(-eta))/eta,
  M1(q)=-log(q+(1-q) exp(-eta))/eta.
The achievable expected loss vectors, up to coordinatewise increase, are the
convex hull of (0,1),(1,0),(c,c) plus the nonnegative quadrant.
For 0<c<1/2 this upper-closed region is exactly the set of nonnegative
(m0,m1) satisfying
  (1-c)m0+c m1>=c,   c m0+(1-c)m1>=c.
Indeed these are the two supporting lower edges, and their intersections
with the axes and each other are the three specified vertices. Thus domination
by a randomized prediction is equivalent to those two inequalities.

Both M0 and M1 are convex. For the first supporting inequality the left side
has value c at q=0 and derivative at zero
  (1-exp(-eta)) [(1-c)-c exp(eta)] / eta.
Consequently if eta<=eta_c=log((1-c)/c), it never decreases below c.
The other follows by symmetry. If eta>eta_c this derivative is negative,
so domination fails for sufficiently small q>0. This is the exact maximal
mixability parameter for mixtures of ordinary binary experts with this
abstaining learner.

Aggregating a finite bank of N such deterministic prediction rules with
weights proportional to exp(-eta_c times past loss), and choosing any feasible
dominating action distribution each round, telescopes the mix losses to
regret at most log(N)/eta_c. This works also for adaptive experts whose
predictions depend on previous instances and labels, because the multiplicative
weight identity is literal along every sequence.

We recall the exact finite schedule cover and simultaneously establish a
stronger fractional version for later use. For a version space V, SOA picks
a bit whose restricted version space has largest Littlestone dimension
(ties fixed). Empty dimension is -1. If h lies in V and SOA disagrees
with h at x, the restriction V to h(x) is nonempty and has dimension at least
one lower than V: equal retention of both children would shatter one level
more. For each subset I of at most d times, define a lazy rule predicting SOA
at unmarked rounds and the opposite of SOA at a marked round, restricting
V to this opposite bit. If that bit is unsupported, use SOA with no update.
It ignores supplied labels for the version-space evolution. For every path
of instances and each h, taking I precisely at successive disagreements
of the current SOA with h gives exact predictions; at most d updates
suffice. This is a finite adaptive bank of sum_{j=0}^d binom(T,j) rules,
at most (eT/d)^d when 1<=d<=T. The latter follows from
(1+d/T)^T >= (d/T)^d sum_{j<=d} binom(T,j).
Hence we obtain upper bound d log(eT/d)/eta_c; always abstaining gives cT.
For d>=T use the latter alone, which is within the claimed constants (and
indeed is sharp). For a finite H regardless of d we can directly use H as
the expert bank.

### Fractional path balls, without a cardinality factor

Assume 1<=d<=T. Let mu be the distribution of a uniformly random j in
{0,...,d}, then a uniformly random subset I of size j. It is the same prior
on this finite bank at every scale. For every actual length T path of
instances, every h, and every integer 0<=k<=T, its mass of rules making
at most k prediction disagreements with h along the path is at least
  m(k) = ((k+d)/(16T))^d.                                    (1)

Proof: put b=floor(k/d)+1. Maintain a version space containing h and process
the future instance path with its current SOA; if it has fewer than b
remaining disagreements, stop. Otherwise branch on any of the first b
disagreement times as the next marked time, restricting to h there.
A branch with j<d marked times and then a stop misses at most
(j+1)(b-1)<=d(b-1)<=k disagreements; if it has d marks its version space
has dimension zero, so it misses at most d(b-1) as well. A dimension-zero
terminal space contains a single distinct binary function and predicts it.
The leaves are distinct subsets, and their weights b^{-j} sum to one
(the full b-ary branching tree has depth <=d). Their total prior mass is
at least
  min_{0<=j<=d} b^j / ((d+1) binom(T,j)).
For j>0, using binom(T,j)<=(eT/j)^j and b>=(k+d)/(2d), this ratio
before the factor 1/(d+1) is at least
  ((k+d)/(2eT))^j (j/d)^j
  >= ((k+d)/(2eT))^d exp(-d/e).
The j=0 ratio is 1, which also satisfies the bound.
Since d+1<=2^d and 4 exp(1+1/e)<16, (1) follows.
This is a direct finite schedule proof of the fractional covering bound,
in the tradition of the cited binary fractional-cover results.

## 3. Bayes-dual offset process

Use the usual finite-horizon backwards minimax recursion. At a fixed
history and supplied instance the learner's three-action simplex is
compact and the outcome space has two elements, so one-round minimax
interchanges its minimum and the maximum over binary label distributions.
Its expected immediate optimal loss against label law p is
min(p,1-p,c). The terminal continuation is minus the minimum cumulative
binary loss over H. Thus the minimax expected regret equals the supremum
over stochastic binary trees of instances and conditional label probabilities
of the expected sum of these Bayes losses minus the hindsight benchmark.
For possibly infinite instance or hypothesis spaces this recursion still
works: losses and continuation values are bounded, each label distribution
has finite support, and at each tree node an instance within epsilon/T
of the defining supremum suffices. Selection of a minimizing distribution
at every supplied history is a theoretical strategy; no computational or
measurability claim on arbitrary unrepresented X is needed. The strategy
bounds the deterministic cumulative conditional-expected-loss regret on
every sequence. If actual actions are sampled, fresh randomness unseen
before each current label yields the equality of expected regrets.

Fix any such tree. Before label Y_t, let b_t be a more likely label and
p_t=Pr(Y_t!=b_t | past) <=1/2. Put s_t=(p_t-c)_+, gamma=1/2-c and
  xi_t=2(1{Y_t!=b_t}-p_t).
This is a martingale difference of conditional range length 2.
For h write a_t(h)=1{h(x_t)!=b_t}, D_h=sum a_t(h).
The expected difference between the Bayes cumulative loss and hindsight
benchmark is exactly
  E sup_h [sum a_t(h)(2 1{Y_t!=b_t}-1) - sum s_t].
Indeed actual majority-label mistakes have mean sum p_t, and replacing
the majority label by the other bit changes its correctness by
2 1{Y_t!=b_t}-1. For a in {0,1},
  (1-2p_t)a+s_t >= gamma a.                                  (2)
If p_t<=c this holds since 1-2p_t>=2gamma; otherwise for a=1
the left side equals 1-p_t-c>=gamma. Therefore the dual value is bounded by
  E sup_h [M_h - gamma D_h], M_h=sum a_t(h) xi_t.              (3)

## 4. Localized fractional-cover chaining

We prove the following pathwise localized tail, uniformly for the fixed
stochastic tree. For every real 1<=r<=T and z>=0, with probability at least
1-exp(-z) (or a better trivial bound if z=0), every h with D_h<=r satisfies
  M_h <= C sqrt(r [d log(eT/r)+z]).                           (4)
Here and below C denotes absolute constants; all scales and parameters
are deterministic given the tree parameters, not selected after observing
the path. If d>=T an O(T) bound is already trivial and suffices.

Apply XOR with the predictable b_t to the binary schedule-rule predictions.
This gives a finite family of predictable bit processes v, with exactly
the same Hamming distances on every path as before. Let D(v,w) be their
realized Hamming distance, M(v)=sum v_t xi_t, and include the identically
zero reference process. For fixed v,w, conditional Hoeffding yields
  E exp(lambda(M(v)-M(w))-lambda^2 D(v,w)/2)<=1.
In particular for R>0, A>=0,
  Pr(M(v)-M(w)>sqrt(2 R A), D(v,w)<=R)<=exp(-A).              (5)
This uses lambda=sqrt(2 A/R), or the trivial bound for A=0.
For D=0 the difference is identically zero on that path.

Set k_j=floor(r 4^{-j}) for j=0,...,J, stopping at the first zero.
All balls around a(h) of Hamming radius k_j have mass >=m_j where we may
use m_j=(r 4^{-j}/(16T))^d by (1), since k_j+d>=r4^{-j}.
Let m_{-1}=1 and v_{-1}=0, with point prior. For a target h satisfying
D_h<=r, any choices v_j in the indicated balls have
  D(v_j,v_{j-1})<=R_j=2r 4^{-max(j-1,0)}.
For j=0 use distance to the zero reference; subsequent distances
are bounded by the sum of two ball radii. For each adjacent pair define
it to be bad on a path if D<=R_j and
M(v_j)-M(v_{j-1})>sqrt(2 R_j A_j), with
  A_j=log(1/(m_j m_{j-1}))+(2j+3)log 2+z.
By (5) its expected bad-pair prior mass is <=exp(-A_j).
Markov and a union bound show, with probability >=1-exp(-z), simultaneously
for every j the bad mass is at most m_j m_{j-1} 2^{-j-2}:
the failure probabilities are at most exp(-z) 2^{-j-1}.

On this single good event fix any h with D_h<=r. Independently sample
each v_j from its prior conditioned on that h's actual ball. Under these
auxiliary samples the probability of a bad pair is at most 2^{-j-2}
for each j, so some tuple has none. All distances then satisfy the
specified R_j bounds and v_J equals a(h) on the actual path. Telescoping
gives
  M_h <= sum_{j=0}^J sqrt(2 R_j A_j)
      <= C sqrt(r[d log(eT/r)+z]),
using d>=1 and convergence of sum 2^{-j} sqrt(j+1).
This proves (4) simultaneously for every h, including a hindsight choice,
despite the path-dependent conditional balls. No union over the possibly
infinite H was taken.

We now peel at the correct localized offset scale. With r=T, (4) and
tail integration give E sup_h M_h<=C sqrt(dT), which already proves
the gamma=0 and gamma sqrt(T/d)<=1 regimes. For gamma>0 and
u=gamma sqrt(T/d)>=1 put
  S = d log(e+u^2)+z,
  r0=S/gamma^2 .
If r0>=T, (4) at T gives M_h<=C sqrt(T(d+z))<=C S/gamma
with failure probability <=exp(-z). Otherwise use radii
r_j=min(2^j r0,T) up to the first T, and for (4) allocate
failure exp(-z) 2^{-j-1}; the tail parameter of (4) is
z+(j+1)log2. Since log(eT/r_j)<=log(e u^2) and S>=d>=1,
the resulting bound on M_h at radius r_j is
  C sqrt(r_j (S+j+1)).
For D_h<=r0 this is at most C S/gamma. When
r_{j-1}<D_h<=r_j (j>=1),
  gamma D_h >= gamma r_j/2 >= 2^{j-2} S/gamma.
The martingale bound is at most
  C(S/gamma) sqrt(2^j (j+2)),
so after subtracting the offset the value is bounded by C' S/gamma,
uniformly in j because the negative term grows geometrically faster.
The same reasoning applies to the capped last radius. Thus
  Pr(sup_h (M_h-gamma D_h)>C'[d log(e+u^2)+z]/gamma)
       <= exp(-z).
Integrate z to get O((d/gamma) log(1+u)) since u>=1 and d>=1.
For u<=1, log(1+u)/gamma is comparable to sqrt(T/d),
including its continuous value at zero. Equations (3) and (4) therefore
establish the entire large-fee upper bound without a hidden log(T/d).
For d>T the trivial cT is within the claimed constants, and dimension
zero predicts its sole function exactly.

## 5. Matching lower bounds by independent stopped slots

Let D=min(d,T), m=floor(T/D)>=1, which is within a factor two of T/D.
Take D independent disjoint groups of instances, with comparator choosing
one point function or all-zero within each group. Include a dummy instance
where all functions are zero. The Littlestone dimension is exactly D:
one independent binary choice in each group shatters D levels, and a
realizable learner predicts zero in each group until the first positive,
memorizes that point and thereafter is correct, for at most D mistakes.
The standard SOA mistake/dimension characterization, or the direct
shattered-tree forced mistake argument, gives the upper D.

Give each group m rounds; any leftovers are deterministic dummy rounds,
which cannot improve the learner relative to the zero-loss benchmark
on them. Within a group different block slots use distinct instances.
At an active round let Y be independent Bernoulli(c), otherwise use the
common dummy with Y=0. All predictable stopping decisions reveal a new
active label with the same Bernoulli(c) law. Every action has conditional
expected loss at least c on an active round, so expected learner loss
is at least expected baseline zero-predictor loss. A point function
gains over the zero predictor exactly the signed walk
S=sum(2Y-1) on its own slot. Consequently expected regret is at least
the expected maximum of 0 and the slot gains, additively over D groups.
All our lower adversaries can ignore the actual learner action, so this
argument applies even to the strongest allowed adaptive learner.

### A stopped slot with exact probability

For 0<c<1/2 let eta=log((1-c)/c), mu=1-2c>0. Choose integer level L>=1
and cap B=ceil(2 L/mu). A slot runs until the walk first hits L or B
steps have occurred; after hitting early, remaining steps are common
dummy rounds. Compare with independent Bernoulli(1-c) labels on its
active rounds. For every finite path first hitting L at time t<=B,
the likelihood ratio original/tilted is (c/(1-c))^L=exp(-eta L),
because there are L more positive than negative steps. Under the tilted
law, for the hitting time tau and deterministic cap B,
  mu E(min(tau,B))=E S_{min(tau,B)}<=L
by conditional expectation and the fact the step-one walk cannot
overshoot L. Hence Pr_tilt(tau>B)<=E(min(tau,B))/B<=1/2.
The actual hit probability is therefore at least
  (1/2) exp(-eta L).                                        (6)
Every hit gives a comparator gain exactly L, not a transient score
subsequently lost. Disjoint slots use independent labels, and all
filled-to-cap slots occupy the same number of rounds.

### Small fees

Suppose 0<c<1/4, so eta>=log 3 and mu>1/2.
Using m singleton slots gives a gain of at least one with probability
1-(1-c)^m >= 1-exp(-cm), hence expected gain >=constant min(cm,1).
If log(em)<=C0 eta, for an absolute large C0, this is already
Omega(min(cm,log(em)/eta)).
Otherwise take L=floor(log m/(4 eta)). For C0 sufficiently large this
is at least log m/(8 eta)>=1. The cap B<=4L+1, the number of slots
floor(m/B) is at least a constant m/(L+1), and (6) gives each
hit probability at least (1/2)m^{-1/4}. Their product is
Omega(m^{3/4}/(L+1)), above an absolute constant for all sufficiently
large m; decreasing the universal constant also covers the bounded
cases (or enlarge C0). Thus with an absolute constant probability some
slot hits, giving expected gain Omega(log(em)/eta). This is at least the
claimed minimum, completes the small-fee lower bound, and uses no
nonuniform limiting assumptions.

### Fees near one half

Let 1/4<=c<=1/2, gamma=1/2-c. For the lower bound in the regime
m gamma^2 bounded by an absolute large constant X0, use just a single
instance with fair coin labels for
  ell=min(m,max(1,floor(1/(64 gamma^2))))
rounds (ell=m when gamma=0); fill unused rounds with dummy.
The comparator picks the better constant label on this instance,
and expected regret is at least E|S_ell|/2 - gamma ell.
For ell>=2, the fair walk satisfies E|S_ell|>=sqrt(ell/3):
E S^2=ell, E S^4<=3ell^2 and the interpolation
||S||_2<=||S||_1^{1/3}||S||_4^{2/3} proves it.
Then gamma sqrt(ell)<=1/8, so gain >=constant sqrt(ell).
For ell=1 gain is exactly 1/2-gamma=c>=1/4. By the definition
of ell this lower bound is Omega(min(sqrt(m),1/gamma)) and hence
Omega(log(1+gamma sqrt(m))/gamma) uniformly when m gamma^2<=X0.
The implicit constant can depend on the fixed numerical choice X0,
so it is still absolute.

For X=m gamma^2>X0, gamma>0. Here eta is comparable to gamma with
absolute constants (e.g. integrate 1/(1/2+t) and 1/(1/2-t) over
0<=t<=gamma<=1/4), and mu=2gamma. Choose L=floor(log X/(4 eta)),
which is >=log X/(8 eta) for a sufficiently large absolute X0.
The cap B=ceil(L/gamma) is O(log X/gamma^2), and the number of
slots floor(m/B) is Omega(X/log X). Each hits with probability at
least (1/2) X^{-1/4} by (6). Hence with an absolute constant
probability a slot hits; the expected gain is Omega(log X/gamma).
This is the desired log(1+gamma sqrt(m))/gamma bound for X>X0.
Replacing m=floor(T/D) by x=T/D only changes any stated rate by
absolute factors (monotonicity and comparison at x/2). The group
construction gives all joint finite-dimensional lower bounds.

## 6. Every infinite finite-dimensional binary class contains stars

We prove the structural statement needed to turn the worst-case
frontier into a class-specific trichotomy. From infinitely many
distinct functions H, repeatedly choose a point x_i which splits the
current infinite surviving class into two nonempty parts, with at
least one infinite part. Pick a bit a_i such that the a_i part is infinite,
choose h_i from the opposite part, and retain the infinite part for
the next step. Such a point exists because the surviving functions
are distinct. Points are distinct (earlier points have constant surviving
labels), and the h_i are distinct. Thus h_i(x_i)=1-a_i and for j>i
h_j(x_i)=a_i. Keep an infinite subsequence with a_i=a constant.

Color the unordered pairs i<j of this subsequence by h_i(x_j) in {a,1-a}.
Infinite Ramsey gives an infinite homogeneous subsequence. For
completeness its elementary proof for pairs is to pick successive initial
indices while thinning the infinite remainder to a constant outgoing
color, and finally choose infinitely many initial indices of the same
outgoing color. If the homogeneous color is 1-a, for every m our
matrix h_i(x_j) on its first m rows and columns is a threshold ladder,
equal to a below the diagonal and 1-a on and above it. Together with
a later h for all-a it represents all m+1 cut positions on these m
ordered points; adaptive binary search shatters floor(log_2(m+1)) levels.
This contradicts a finite Littlestone dimension.

The homogeneous color is therefore a. Its diagonal is 1-a and every
off-diagonal entry is a. For any finite number of selected points
we can take their corresponding h_i plus a later h_0, which is
a on all those points. Add a further unused point from the same
subsequence, which has value a for all selected functions and serves
as common dummy. Thus the signed star of any finite size from §5
is an actual restriction of the given infinite class, possibly after
flipping both labels. The comparator can only improve with extra
hypotheses. The one-group lower bound gives Omega_c(log(eT)) for every
fixed 0<c<1/2 in all infinite finite-d classes; the upper bounds give
O_{c,d}(log(eT)). A nontrivial finite H has regret >=c at every
horizon: pick a disagreement and a fair first label, then repeat
that instance with the same label, so a comparator is perfect.
Its upper bound is log|H|/eta_c for fixed c. Infinite Littlestone
dimension provides a shattered binary tree of depth T; fair labels
on that tree have best loss zero and any learner has expected
loss at least cT, matching always abstaining. This completes the
class-specific classification.

## 7. Exact finite controls

Proof is analytical above. The standard-library-only verifier checks
finite components with exact rational arithmetic: actual schedule-rule
predictions, literal version spaces and dimension recursion, fractional
mass, one-round minimax and offset inequalities, mix loss supporting
inequalities with rational powers, exact stopped-walk likelihoods and
success probabilities, fair walk interpolation, actual point-product
dimension and payoff, and homogeneous star/ladder restrictions.
It does not infer asymptotic statements from samples or claim runtime
for general unrepresented hypothesis classes. Run ./replay.sh in this
directory to reproduce evidence.json exactly.
