# Effectively computable leading constants in the entropy region

The inverse-square-root prefactor can be sharpened to a true limit
for the exact paid scalar multiplication count. In the fixed dyadic
two-exit model above, assume a fixed `r<r_*` and an integer sequence
with selectable log sum `S->infinity`, signed difference
`Delta>=0`, `Delta/S->r`, and `S mod 5=nu`. The unselected
log is denoted by z and is at least the maximum selectable log.
Use the exact instantaneous `p_S=-atanh(5 Delta/S)/ln2` and
`q_S=f(p_S)`, eventually in the entropy piece. If M is the
optimal paid scalar multiplication count, then

    sqrt(S) M / 2^(alpha*S+z+q_S*S+p_S*Delta) -> K_nu(r)>0.

The constants are effectively computable by finite binomial walk
sums and exact finite integer budgets. The residue is retained in
the statement; neither equality nor inequality between different
residue constants is assumed. The claim is for paid scalar
multiplications; the linear arithmetic still satisfies the
constant-factor theorem in `SHARP-PREFACTOR.md`.

## Isolating a finite terminal cross section

Fix beta=1/10, strictly between r_* and 1/5. Permit A while
`abs(Delta_t)<=beta*S_t` and stop this observation at a cross
section `S_t=R`, with R sufficiently large and `R=nu mod 5`.
This is an observation of the true optimal policy, not a
restriction imposed on it: inside this strip at sufficiently large
S the optimum necessarily continues A. Indeed the B obstacle
normalized log-price is at least `D S/60` in the strip, up to a
constant. The threshold policy of the prefactor proof, using
the p_* tilt from any point of the strip, has normalized charge
at most `C 2^(q_* S+p_* abs(Delta))<=C 2^(q_* S)`, with
`q_*<D/60` by `ln cosh y<=y^2/2` and `-p_*<=D/6`.
Classical cannot be cheaper than B; an A action remains legal
at these sizes. This proves mandatory continuation inside.

For an early crossing of the strip, `abs(Delta_t)=beta*S_t+O(1)`.
As above the true normalized remaining cost is at most
`C 2^(q_* S_t+p_* abs(Delta_t))`; these crossings are within
the half-difference threshold when R is large. After changing
path measure with p_S, and factoring out the initial
`2^(q_S S+p_S Delta)`, the residual payoff at the crossing
is at most `C 2^(-c S_t)`. In fact on the positive side
the exponent per S_t is

    q_* - q_S + (p_* - p_S) beta
       <= (p_S - p_*)(r_* - beta) < 0,

because `-f'(p)<=r_*` for `p in [p_*,p_S]). The negative
side can only make it smaller. Since fixed r<r_* the margin
is uniform for all sufficiently large S. Crossing at a specified
time constrains Delta_t to a bounded number of lattice points.
Under the tilted binomial law their total probability is at most
`C/sqrt(t+1)` uniformly in the sequence. Sum over the at most
one time for each remaining S_t. The early-crossing contribution
to the *scaled* count in the limit superior is at most
`C' 2^(-c R)`: for t≥T/2 use the last bound, and for
t<T/2 use exponential smallness in the initial S. All costs
here are nonnegative, so discarding those crossings has an error
of known sign. Both C' and c can be bounded explicitly using
the strict margin and elementary binomial and geometric bounds.

## The killed binomial kernel and its limit

Write `C(a,b)` for the exact optimal paid count divided by
the unselected dyadic size when the selectable logs are a,b.
It is an integer and satisfies

    C(a,b) = min(7^u 2^(a+b-3u),
                 14[C(a-3,b-2)+C(a-2,b-3)]),

where the second alternative is eligible only when both a,b≥3,
and `u=min(max(a,b)//3,min(a,b))`. The formula follows by
factoring the unselected size from both A child families and
the deepest eligible B cost. Define the finite normalized
payoff at the cross section, with the *limiting* p,q, by

    J_R(d)=C((R+d)/2,(R-d)/2) 2^(-alpha R-qR-pd).

Let h_(r,R)(d) be the probability that a reversed walk starting
at d remains within every expanded strip,

    abs(d - eta_1-...-eta_j) <= beta*(R+5j),    j>=0,

where the increments eta_j are independent with
`P(eta_j=+1)=(1-5r)/2`. Finite j restrictions have an
exponentially small tail error: the drift of the subtracted
walk is 5r, strictly below 5beta; a Chernoff bound applied to
each sign and then summed over j gives the result. Constants
are effective also for intervals of r bounded away from beta.

Under the actual p_S tilt, let `T_R=(S-R)/5`. For each fixed
lattice point d with `|d|<=beta R` and `d=R mod 2`,
the binomial local limit is

    sqrt(S) P_(p_S)(Delta_(T_R)=d)
          -> 2 sqrt(5) / sqrt(2 pi (1-25r^2)).

This follows from Stirling's bounds: the endpoint differs from
the tilted mean `(Delta/S)R` by O(1), the variance per step is
`1-25r^2+o(1)`, and the lattice span is two. Conditional on the
endpoint d, the last j increments have the distribution of j
steps sampled without replacement from the fixed final counts.
For each fixed j this converges to the iid tilted law above.
To extend convergence to the whole strip event, use a tail
bound uniform in S: the population fraction of plus steps
tends to `(1-5r)/2`, so for both signs its mean drift is
bounded strictly inside ±5beta. For a sample plus count X,
`E binom(X,k) <= binom(j,k) P_plus^k`, from the factorial
moment formula for sampling without replacement. Expanding
`E exp(h X)` via binomial coefficients gives the same
Chernoff upper bound as with replacement. Apply it also to the
minus count and sum the two exponential tails over j. This
justifies the uniform truncation and the limiting survival
probability h_(r,R)(d).

Thus the cross-section contribution to the scaled count tends
exactly to

    K_(nu,R)(r) = [2 sqrt(5) / sqrt(2 pi (1-25r^2))]
                 * sum_(|d|<=beta R, d=R mod 2) h_(r,R)(d) J_R(d).

The previous section bounds the omitted early contributions
uniformly by `C' 2^(-c R)`. It follows that `K_(nu,R)(r)`
has a limit as R advances by five, and the scaled count
converges to that same limit. The strict positive lower bound
is the fair-bridge bound from the prefactor theorem. For any
desired accuracy first increase R using the exponential error,
then approximate the finitely many h by finite killed-walk
counting. For exact rational r, all transition probabilities in
this inner counting are rational. No assumptions about
unproved optimal-path convergence or exchange of an infinite
sum with a conditioning limit are needed.
