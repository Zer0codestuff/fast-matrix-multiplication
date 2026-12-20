# Exact logarithmic prefactor transition in the two-exit recursion

For the fixed three-template integer library in this packet, the
two-exit optimum has a sharp logarithmic correction, not just a
leading exponent. Use dyadic side lengths `2^k_i` with integer
`k_i=L x_i+O(1)`, where the fixed growth vector has
`x_2>=max(x_0,x_1)` and both selectable coordinates are positive.
Let `U` and `r_*` be the entropy shape law in
`ENTROPY-SHAPE-LAW.md`, and put
`r=abs(x_0-x_1)/(x_0+x_1)`. The optimal cost within the model,
even counting linear arithmetic, is

    Theta(2^(L U(x)) / sqrt(L))       if 0 <= r < r_*,
    Theta(2^(L U(x)))                 if r_* <= r < 1.

The constants may depend on the fixed growth shape. This includes
the precise critical ray `r=r_*`, on the constant-prefactor side.
The dyadic version uses the literal template dimensions whenever
possible and allows classical work at any step. It does not claim a
prefactor theorem for general mixed DAGs, or for unrestricted FMM.

## Exact stopped walk representation

Write `S=k_0+k_1`, `Delta=k_0-k_1`, after swapping the selectable
axes to make initial `Delta>=0`. The unselected coordinate remains
largest under A once any initial O(1) rounding discrepancy is removed;
alternatively a fixed O(1) discrepancy affects all prices only by
constant factors. The exact factors of two give the following:

- The best B finish uses the larger selectable width as its long
  shrink axis. The number of full B steps is the largest integer
  allowed by the three widths. Each step multiplies paid classical
  volume by 7/8, so no earlier classical stop helps. After dividing
  by the A harmonic factor, the B finish at time t costs within
  constant factors of `2^(S_t G(abs(Delta_t)/S_t))`, with G as in
  the entropy law. At S=0 use continuous extension. In particular
  the finish price is comparable to this lower bound for either
  chosen B solver or for classical termination.
- Divide the A recurrence by `2^(alpha*S+k_2)`. Its two child types
  then each have probability one half. Repeated children of the
  same type cost the same. Even if a rule uses individual labels
  to randomize its decisions, the normalized cost is its expected
  terminal charge on a path of independent fair increments, with
  `S_t=S_0-5t` and `Delta_t=Delta_0+xi_1+...+xi_t`,
  `xi_j=+1 or -1`. Every legal path has stopped by
  `T=floor(S_0/5)`, since its selectable sum is at most four then.
  Pregenerate increments up to T, even after the policy stops.
- A may be used whenever both selectable logs are at least three
  and the third log at least one. At any first forced termination
  with `abs(Delta_t)<S_t/2`, the sum S_t is bounded: the smaller
  selectable log is then greater than S_t/4. The thin classical
  price there is at most a constant times 1 in normalized units.

For arithmetic accounting, for each of the three faces the sum of
child faces is at least 7/4 times the parent face in both templates.
For A the least sum is the selectable pair, `56/2^5=7/4`; for B
the least involves the long axis, `28/2^4=7/4`. Therefore the sum
of interior-node faces in any pruned tree is at most 4/3 times the
sum of leaf faces: sum the one-level inequality over all interior
nodes and cancel each nonroot interior face once. Classical leaf
volumes dominate those faces. All linear work is consequently bounded
by a constant times the multiplication count.

## Entropy region: the exact inverse-square-root loss

Consider fixed `r<r_*` and take `p=-atanh(5r)/ln 2`,
`q=f(p)` as in the entropy law. A log-side rounding of O(1)
floats the starting active ratio by O(1/S_0), so using the exact
initial `Delta_0/S_0` for these formulae changes exponentiated
prices by at most fixed constants. The following change of measure
is valid at any stopping time t of the finite pregenerated walk:

    P_p(xi=epsilon) = 2^(p*epsilon-5q)/2,
    dP/dP_p = 2^(q*S_0+p*Delta_0) 2^(-q*S_t-p*Delta_t).

Its first factor is exactly the entropy exponent relative to the A
harmonic normalization. The stopped identity follows simply by
multiplying the independent step ratios at each leaf of the finite
tree. Multiple labels within a child type can be left uniformly
distributed under both measures.

For a lower bound that applies to any policy, take the fair-walk
event `abs(Delta_T)<=1`, choosing an admissible parity. On that
event, for **every** earlier time t,

    abs(Delta_t) <= 1+T-t <= S_t/5+1.

Consequently `S_t G(abs(Delta_t)/S_t)` is bounded below by
a constant, since `G(1/5)=0` and G is Lipschitz. This applies
simultaneously to all possible stopping rules. The event's fair
probability is `Theta(2^(q*S_0+p*Delta_0)/sqrt(S_0))` by the
binomial probability formula and Stirling's bounds. Specifically
the T-step frequency differs by O(1/T) from `(1-5r)/2);
the exponential factor is
`2^[S_0 (H_2((1+5r)/2)-1)/5+O(1)]`. This yields the lower
prefactor together with the original harmonic normalization.

For the upper bound, take A until the first time
`abs(Delta_t)>=S_t/2` and then use the appropriate B, or stop
classically if no A action remains. First crossing overshoots by
only a bounded constant. At a positive crossing the tilted
terminal price relative to the factored initial exponent has
exponent `S_t (-D/20-q-p/2)+O(1)`; a negative crossing is
no worse. This common coefficient is strictly negative for
`p>p_*`: the function `p+2f(p)` is strictly increasing, and
its value at `p_*` is `-D/10`. Thus the tilted payoff at time
t is at most `C 2^(-c S_t)` for constants c,C>0, including
the forced thin case with bounded S_t. A stop at time t restricts
Delta_t to a union of bounded-width intervals around ±S_t/2
(or to bounded Delta_t in the forced thin case). Under the
nondegenerate fixed tilt, the largest atom of Delta_t is
`O((t+1)^(-1/2))` by the binomial mass formula. Summing
`C (t+1)^(-1/2) 2^(-c S_t)` over all t≤T is
`O(S_0^(-1/2))`: use geometric summation for the late half
and exponential smallness for the early half. This proves the
matching upper prefactor.

## Affine continuation: no logarithmic loss, including the critical ray

For `r_*<=r<1/2), tilt with the fixed `p_*` and `q=f(p_*)`.
The crossing policy now has bounded tilted payoff at every stop
since the positive-crossing exponent coefficient is exactly zero.
The negative crossing is no larger. This immediately gives the
constant upper prefactor after factoring `2^(q*S_0+p_*Delta_0)`.

For the lower bound, use the same path change of measure for any
policy. The tilted increments have fixed negative mean
`-5r_*`. Under this measure
`E_p Delta_T = Delta_0-5r_* T >= -O(1)`, so
`P_p(Delta_T>=0)` is bounded away from zero, including exact
critical starting ratios within O(1/S_0). At criticality this is
the ordinary binomial central limit estimate; above it the
probability tends to one. The maximum reversed suffix sum
`max_(t<=T) (xi_(t+1)+...+xi_T)` exceeds C with probability
at most `exp(-c C)` uniformly in T. To see it, choose h>0
with `E_p exp(h xi)<1` (negative mean), and either sum the
exponential Markov bounds over suffix lengths or use the
positive exponential supermartingale stopping bound. Choose
a fixed C so this exceptional probability is less than half the
uniform lower bound for `Delta_T>=0`. On the intersection event,
simultaneously for all t, `Delta_t>=-C).

For every nonnegative difference, the affine support
`q S+p_* Delta` lies below the B obstacle, with contact at
`Delta=S/2). For `Delta>=-C` it remains below the actual
terminal charge in log scale up to a fixed error, by Lipschitz
continuity in the signed difference. Hence every stopping
policy has tilted terminal charge at least a constant on this
common event, uniformly in L. The necessary lower prefactor
is therefore constant, even exactly at `r_*).

At `r>=1/2`, immediate B gives the asserted upper.
The linear function `-3D S/10+D Delta/2` is below the terminal
obstacle for either sign of Delta, and its exponential is
subharmonic for one fair A step, since its S coefficient is
negative and the increment's exponential average is ≥1. At
the starting shape this function equals the obstacle. The
finite stopped-tree expectation therefore gives the matching
constant lower bound. If a rounded start at exactly 1/2 lands
O(1/S_0) on either side, all three cited log prices differ by at
most O(1), so the conclusion is unchanged.
