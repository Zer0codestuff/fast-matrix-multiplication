# Mixed-leg pairing with an exact three-state bounded-aspect recursion

A square explicit rank-R seed at base `N` has a menu of projectively shared pairs of rank-one terms, labeled by the axis that can be doubled. For a selected *disjoint* pair menu, a parent of dimensions `n_i` uses `R−2m` singleton children with sides `ceil(n_i/N)` and m paired children with those sides but one axis doubled. All algebra is exact over the seed field. This is the known structured restriction mechanism of Kauers–Moosbauer–Wood and Perminov; the next part chooses different valid menus as the recursion develops.

Maintain latent powers `z_i`, initially zero, that count the doublings along each physical dimension. Normalize and sort their triple after each step. We permit states `0:(0,0,0)`, `1:(0,0,1)`, `2:(0,1,1)` only. At state0 select any disjoint menu, denoted m0. All paired children go to state1. At state1 permit pairs expanding only either of the two shorter latent directions, with count m1; every paired child goes to state2. At state2 permit pairs expanding only the shortest direction, with count m2; every paired child returns to state0. In each state singleton children stay in that state. Joint tensor-axis permutation chooses the matching's appropriate legs on each actual ordered triple. Each chart uses exactly the verified rank-R terms and each eligible pair at most once.

Along any path, the ideal local sizes are `n·2^{z_i}/N^level`. The ceil-rounded actual sizes differ nonnegatively from the ideal by at most `2/(1−2/N)` for `N>2` (because each update multiplies existing error by at most 2/N and adds at most 2). The ideal aspect is at most 2 by the finite state graph. With a fixed sufficiently large minimum-dimension threshold, exact actual aspect stays bounded including the terminal children. Hence the local routing/extraction costs `O(V^(2/3))` with volume V and integer rounding gives `Vchild/(V v_g)=1+O(V^(−1/3))`.

Let `t=ω/3`, `x=2^t`, and divide the following positive irreducible transition matrix by `N^(3t)`:

```
 R−2m0     m0 x      0
 0         R−2m1    m1 x
 m2 x      0         R−2m2
```

Its Perron root strictly decreases in t. At its root 1, use a positive Perron vector `u`. For a lower exponent `s∈(2/3,t)`, using the **same** u gives strict weighted row excess because each relative child volume is <1. Consequently `F(state,V)=u_state (V^t−V^s)` pays for the exact rounding and quadratic extractions by the same subtraction argument as F83, giving `O(n^(3t))` without tensor powers, log/subpolynomial factors or dropping rare branches. This says only that this explicit policy achieves that exponent; no claim about better unbounded policies.

If `N=2^ell`, the exact equation simplifies to `Π_i(x^(3ell)−(R−2m_i)) = (Π_i m_i) x³`, with the root chosen above all diagonal thresholds. A rational bracket for x uses only integer powers and polynomial signs. If m0≥m1>m2>0 (or m0>m2=m1), this root is strictly better than single-mode m2: at the single-mode pressure root all normalized rows have sums ≤1, with at least one strict; irreducibility implies Perron radius <1. Credit the already established generalized pressure exponent to KMW arXiv:2602.11041v2; the restricted finite-state balancing policy is a direct constructive refinement, not a purported improvement on the unrestricted pressure exponent of the same selected groups.
