# Exact dyadic policy and the third-width crossover

The preceding asymptotic laws have a simple exact finite optimizer.
At any dyadic shape let x>=y be the two selectable log widths
in descending order and write d=x-3y. The following policy is
optimal for every integer x,y,z>=0, not just asymptotically:

    If A is feasible and d<=-4, continue A.
    Otherwise finish with the better B solver (or classical if no B step fits).

A is feasible when y>=3 and z>=1. This closes the optimizer without
computing a Bellman table or any logarithms; only integer comparisons
and the already verified template maps are needed at each call.

## Exact stop test

The best B duration is u=min(x//3,y,z). Its cost is parent
classical volume times (7/8)^u. Under one A action each of its
two child families has 28 children and each child classical
volume is 1/64 of the parent's. If a family has best B duration
u_i, its cost relative to the parent B cost is exactly

    (7/16) (7/8)^(u_i-u).

If d<=-4, then x//3<=y-2. In either A child the larger
selectable log is at least x-3 and the smaller is at least
y-3. Thus its unlimited-third B duration is at least u-1.
The actual z decrements by one, so clipping also leaves at
least u-1. Summing the two family ratios gives at most one.
Immediate best B is therefore no cheaper than doing A and
then best B; optimal continuation can only improve on this.

If d>=-3 and A is feasible, the two ordered children keep the
same larger axis, and their d values increase by 3 or 7.
They are already nonnegative. At any shape with d>=0, that
property persists on all A paths. If u=z, each child has B
duration at most u-1 because z decreases by one; its relative
B cost is therefore at least 1/2. If u=y, each child has
duration at most u-2 or u-3, since that is how y decreases.
Again the sum is at least one. Finite induction proves B is
optimal throughout d>=0. For d=-3,-2,-1 the same argument
applies because u=min(y-1,z), and each child duration is still
at most u-1, with nonnegative d. B is optimal there too. This
proves the exact rule, including ties and the thin dimensions.

In the algebraic one-dimensional recurrence of the critical
window, the exact rule simply says J(d)=Z(d) for d>=-3 and
J(d)=P3 J(d+3)+P7 J(d+7) for d<-3. Thus the same renewal
constant is given by the seven terminal values with indices
d=-3,...,3: evaluate the conserved weighted sum at n=3
instead of n=64. The exact replay compares the two constants.

## Finite equality with a clipped stopping payoff

Under the A harmonic normalization, let Y be the normalized
terminal payoff of the unlimited-third optimal threshold
policy on a fair A path. This is a finite random variable.
In the notation of `FULL-ORTHANT.md`, the exact equality is

    W(S,Delta,z) = E max(Y,K),       W_inf(S,Delta)=E Y.

Indeed the threshold does not depend on z except that the
actual recursion cuts when z reaches zero. If the unlimited
policy stops first, the actual stopped payoff is exactly
max(Y,K), by the clipped B formula. If the actual z reaches
zero first, pay K. For every virtual continuation of that
path the subsequent selectable sum only decreases, so its
normalized classical volume is at most K and Y cannot
exceed it. This proves equality for both cases and shows why
the simpler max/sum bounds are valid at every finite scale.

## Additive crossover on the entropy side

Take a fixed selectable aspect ratio r<r_* in the entropy
region, with O(1) rounding in the two selectable logs. Let
the actual third width vary with S so that K/W_inf -> k in
(0,infinity). Then the exact crossover is additive:

    W / W_inf -> 1+k.

It suffices by the expectation formula to show Y/K -> 0
in probability, since (1-Y/K)_+ is uniformly bounded.
At the exact unlimited threshold, the signed distance from
the line abs(Delta)=S/2 is O(1); at a forced thin exit
before reaching it the remaining S is O(1). Thus on all
paths `Y = 2^(-D S_tau/20+O(1))`, with S_tau the selectable
sum upon finishing.

If fixed r>0, the fair walk max deviation through O(S) moves
is o(S) in probability, for example by the variance maximal
inequality for bounded independent steps. Consequently
`S_tau=2 r S+o(S)` in probability. Its typical payoff has
log rate `-Dr/10). By contrast, `log2 K=S psi(r)+o(S)`.
On the entropy piece, `-psi'(s)=atanh(5s)/ln 2` is convex
on s>=0 and `-p_*<=D/6), so integrating its secant bound
gives `-psi(r)<=D r/12<D r/10`. Hence the typical payoff is
exponentially smaller than K.

If r=0, K is of order S^(-1/2) by the balanced prefactor.
For Y to exceed any fixed positive multiple of K, the
remaining S_tau must be O(log S). The pregenerated fair
endpoint Delta_T at T=floor(S/5) then has magnitude
O(log S) too, since every subsequent move changes Delta by at
most one. This event has probability O(log S/sqrt(S)) by
the uniform binomial atom bound. Thus Y/K tends to zero
also at the square-selectable aspect. The result applies
along subsequences of integer third widths for which the
assumed finite positive ratio converges; it does not assume
that arbitrary ratios can be enforced without lattice effects.
