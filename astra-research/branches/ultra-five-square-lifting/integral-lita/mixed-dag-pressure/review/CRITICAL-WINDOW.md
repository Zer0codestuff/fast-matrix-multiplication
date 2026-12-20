# Gaussian critical window and an algebraic renewal constant

In the two-exit fixture, the prefactor jumps from an inverse square
root of the log scale to a constant at r_*. The exact crossover is
Gaussian after using the affine continuation normalization. This
result concerns the dyadic paid count, with an initially unlimited
third log width (or a third-width floor negligible at this scale).

Write S=k_0+k_1, Delta=k_0-k_1>=0 and suppose

    (Delta-r_* S)/sqrt(S) -> a,             -infinity < a < infinity.

Put p=p_*, q=f(p), and let M be the optimal paid scalar
multiplication count. Then

    M / 2^(alpha S+z+qS+pDelta)
       -> J_- Phi(a sqrt(5)/sqrt(1-25r_*^2)),

where Phi is the standard normal distribution function, and J_- is a
positive algebraic constant given below by a finite recurrence. In
particular at a=0 this normalized constant is exactly J_-/2. All
quantities concern the same exact template library; the Gaussian
profile is not a general unrestricted multiplication claim.

## The positive boundary reduces to monotone renewal

Under the p_* tilt from the prefactor theorem, after factoring the
initial `2^(qS+pDelta)`, the normalized stopping charge at a
state is its former normalized charge times `2^(-qS-pDelta)`.
When Delta is positive, write

    d = 2 Delta-S = k_0-3 k_1,   lambda = 3D/10+q.

The unlimited-third best B charge in these tilted units is exactly

    Z(d) = 2^[lambda*d - D min(floor(d/3),0)].

Indeed its depth is `k_1+min(floor(d/3),0)` and the coefficient
of k_1 in the normalized exponent vanishes by
`p+2q=-D/10`. Classical stopping is never cheaper. The A walk
adds 3 or 7 to d, each with fixed positive probability in the
p_* measure. Denote those probabilities by P3,P7. In particular
the positive boundary can never be recrossed. Since Z(d) is
strictly increasing for d>=0, finishing with B as soon as one
reaches this half-line is optimal, rather than continuing A
from it. All admissible descendants there still have positive
Delta and d is increasing, so every continuation is more expensive.

Define the one-dimensional Bellman values by

    J(d)=Z(d),                                            d>=0,
    J(d)=min(Z(d), P3 J(d+3)+P7 J(d+7)),                   d<0.

This is exact at any fixed d near the positive boundary with S
sufficiently large: d will reach nonnegative values in bounded
time, every intermediate Delta is positive, and both selectable
axes and the third have enough room. A policy which instead
continues from nonnegative d cannot improve on its B stop, even
if it later reaches a thin dimension. This gives equality with
the original optimal Bellman values in this fixed d window.

For negative d, stopping upon first nonnegative d costs at
most `2^(6 lambda)`, while `Z(d) >= 2^[(q-D/30)d]`.
For d<-64 that lower bound exceeds `2^(6 lambda)`;
the strict comparison is interval-certified. Hence all such
rows obey the linear renewal equation. For x_n=J(-n),
`x_n=P3 x_(n-3)+P7 x_(n-7)` beyond this fixed point.
It has an exponentially convergent constant solution tail.
For completeness, its characteristic roots have magnitude ≤1;
equality in the triangle inequality forces both the third
and seventh powers of any unit root to equal 1, so only 1
can occur, and that root is simple (mean step positive).
The constant can be calculated from the invariant weighted
sum at n=64:

    J_- = [P3 sum_(j=0)^2 x_(64-j) +
            P7 sum_(j=0)^6 x_(64-j)] / (3 P3 + 7 P7).

Here all x at the finite boundary are at least 1, since both
halves of Z are at least 1, so J_->0. For algebraicity, put
`u=2^p`. The defining pressure equation is precisely
`u^6(u^2+1)^4=14`, with unique u in (0,1).
`P7=u^2/(u^2+1)`, `P3=1/(u^2+1)`, and
`2^lambda=(8/7)^(3/10)((u+u^(-1))/2)^(1/5)`.
Minima of finitely many ordered real algebraic numbers remain
algebraic. Thus the fixed constant is not fitted to finite data.

## Which boundary is reached in the critical window

Pregenerate both increments up to `T=floor(S/5)` even if an
optimal policy stops sooner. Under the p_* tilt, their mean is
`-5r_*` and variance `sigma^2=1-25r_*^2>0`. The binomial
central limit theorem gives

    Delta_T/sqrt(S) => Normal(a, sigma^2/5).

Both d_t=2 Delta_t-S_t and e_t=-2 Delta_t-S_t increase by
either 3 or 7 per step. Fix a large integer H and observe
the first passage of `d_t>=-H) or `e_t>=0`.

* On `Delta_T>=epsilon sqrt(S)`, d reaches -H with
  `S_t>=c epsilon sqrt(S)-O(H+1)` since its remaining
  increases are at most seven per step. The negative threshold
  is never reached because e_T<0. With probability tending to
  one on these paths, every pre-gate Delta_t is positive: the
  maximum reversed suffix sum is less than
  `epsilon sqrt(S)/2) except for exponentially small
  probability by the negative-mean exponential bound.
  On this event the optimum cannot stop before the gate if H
  is large enough. Its immediate tilted stopping payoff Z(d)
  exceeds the uniform cost bound of the previously proved
  A-to-half-difference threshold policy. A is legal until the
  gate: before d>=-H and e>=0 both selectable axes are a
  fixed fraction of S_t, which is still large. So the optimal
  process contributes the exact local value J(d_gate);
  `-H<=d_gate<=-H+6`.
* On `Delta_T<=-epsilon sqrt(S)`, the positive gate is never
  reached for large S since d_T<-H. The negative threshold
  is hit with `S_t>=c epsilon sqrt(S)-O(1)`. At that
  threshold the tilted B charge is exponentially small in S_t
  (the two crossing exponents differ by p<0 per unit S_t).
  No earlier forced thin step can interrupt this threshold
  policy, because inside the gates both selectable widths are
  a fixed fraction of S_t.

For a lower bound, discard all other paths and use mandatory
continuation before the positive gate on the first event.
For an upper bound, follow precisely the stated two-gate
policy, applying the exact finite J rule at the positive gate
when feasible, and B at the negative gate. In the remaining
window `abs(Delta_T)<epsilon sqrt(S)`, a uniformly bounded
payoff suffices: after a positive gate one may use the
canonical half-difference threshold policy if the exact J
rule would run out of width; before either gate, a forced
thin stop has bounded S_t. The fixed H local charge is also
uniformly bounded. Thus first let S tend to infinity at
fixed H and epsilon. Let epsilon decrease to zero; the
Gaussian has no atom at zero. Finally let H increase, so all
seven possible positive gate values converge uniformly to
J_-. The upper and lower bounds then give the claimed limit.
All changes of measure were made on finite stopped trees.
