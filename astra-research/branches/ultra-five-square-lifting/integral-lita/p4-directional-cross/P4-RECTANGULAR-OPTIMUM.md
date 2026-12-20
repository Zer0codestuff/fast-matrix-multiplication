# Sharp rectangular exponents for the adaptive uniform P4 menu

This extends the already verified critical square theorem to every
fixed rectangular growth ray. It applies to disjoint P4 groups, with
c paths per middle color, b independent binary pairs per color, and
an r-slot s-square source. At a node only those matching choices may
be used. The lower bound charges separately executed terminal
rectangular multiplications by their formal bilinear rank, or works
over a field, rather than charging an unrestricted arithmetic circuit.
No fixed aspect bound is needed for the upper policy.

Let alpha be determined by the previous square threshold:

    s^(1+2 alpha) = r - 2 (2c+b) (2-2^alpha).

Let beta be determined by

    s^(2+beta) = r - (3c+b) (2-2^beta).

Suppose 1/2<alpha<1, 0<beta<=2alpha-1, and roots are taken in these
intervals. For fixed growth exponents x<=y<=z for the three physical
dimensions, the optimal exponent as an infimum in this menu is

    max( beta*x + y + z, alpha*(x+y) + z ).

The upper holds to an explicit cubic polylog factor; the same power is
a lower bound on separate terminal scalar counts. For x=y=z=1 this
agrees with the earlier square exponent, whose dedicated critical
algorithm needs only a quadratic logarithmic factor.

## Two simultaneously valid lower potentials

For a fixed physical axis i write

    phi_i = d_i^beta d_j d_k,
    lambda_i = d_i d_j^alpha d_k^alpha

on ideal side lengths. For phi_i, pairing on i saves 2-2^beta and pairing
on the other axes saves zero, relative to two singleton packets before
division by s^(2+beta). Matchings maximize the saving by taking that
color in each P4; this takes 3c+b pairs. Thus phi_i is subharmonic under
every adaptive matching at the stated beta. For lambda_i the gains
are zero on i and 2-2^alpha on the two other axes; the two endpoints
weakly dominate the center of every P4. Hence lambda_i is subharmonic
under every adaptive matching at its root. Color permutations do not
alter either bound under the uniform palette.

At a terminal all ideal lengths are at least 1, so both monomials
are at most the ideal volume. Since the minimum terminal ideal side is
below s, that volume is at most s times the largest face, which is in
turn bounded by the terminal formal matrix rank. Summing over the
finite recursion tree proves both lower bounds. Choose the root's
shortest i for phi and largest i for lambda.

## An upper policy sharp at both roots

At each node sort actual desired ideal lengths d0<=d1<=d2. Write
Phi=sum_i phi_i and Lambda=sum_i lambda_i. Action A takes all path ends
and all independent pairs. Its lambda family is exactly harmonic.
Action B takes the center in every path centered on the current
shortest axis (instead of its two ends) and changes nothing else.
In this action phi_short is exactly harmonic, and lambda_mid and
lambda_long retain their harmonic costs. Only lambda_short worsens
by a fixed relative increment G>=0. These statements follow directly
from the per-color gains above; sorting afterwards does not change
the sums.

Let S=d2/d0 and L=L0+ln(V), V the ideal volume, with L0 chosen so
all child log-volume drops h are at most L0. There is a fixed positive
lower drop h0, since every child volume ratio is either 1/s^3 or
2/s^3. Use potential

    F = L Phi + C L^3 Lambda.

Take action A when S^(1-alpha)<=D L and B otherwise, for a fixed
D>2G/h0. Observe

    phi_mid <= lambda_long, phi_long <= phi_mid,
    phi_short/lambda_long <= S^(1-alpha),
    lambda_short/lambda_long = S^(-(1-alpha)).

For example, phi_mid/lambda_long=d0^(1-alpha)d1^(beta-alpha)
<=d1^(1+beta-2alpha)<=1, because d0<=d1, d1>=1, and
beta<=2alpha-1. The analogous ratio for phi_short is
(d1/d0)^(1-alpha) times d0^(1+beta-2alpha).

Every child has L'<=L-h0 and L'^3<=L^3-h0 L^2. In A the decrement
of the lambda term is at least C h0 L² Lambda. On the A region any
increase of L Phi is at most a fixed constant times
L(D L+2)Lambda. In B, the extra lambda_short contribution is at most
C G L³ lambda_short <= C (G/D) L² Lambda. The lambda decrement still
has half its slack. Simultaneously, phi_short's harmonic row and the
linear L weight give a direct decrement of at least h0 phi_short.
The remaining two phi increases cost at most a constant times
L Lambda. So one sufficiently large fixed C makes the potential pay
a fixed positive multiple of phi_short at every node.

Since phi_short is d0^beta times the largest face, the potential pays
all fixed-chart encoding and decoding overhead, as well as a terminal
classical solve. Actual upward-rounded dimensions remain within a
bounded additive error of the ideal lengths, because the worst
ratio applied to previous errors is 2/s<1. Thus this overhead
comparison also holds for actual matrices. At the root, the potential
is at most a fixed log-cubed factor times the larger of the two claimed
powers. The finite shape policy can be rounded to use an overlap of
decision thresholds, or precomputed on integer counters for the
common subdivision and doubling steps, so no exact-real oracle is
required.

## Checks and boundaries

The active branch transitions at y/x=(alpha-beta)/(1-alpha) for x>0.
For the pinned rational 30-square F91 palette (r,c,b)=(11874,209,0),
beta is in (0.75355489733,0.75355489736) and alpha=(e_*-1)/2.
For example dimensions N by N² by N² optimally take exponent about
4.75355489734 in this palette rather than the square-potential
continuation 4.75508300706. The short-face gain is larger over broad
aspect growth, but this is not an unrestricted rectangular lower
bound. A new correlated macro packet is outside this palette and
can evade the square or rectangular matching lower bounds.

Replay:

    python3 -B p4-directional-cross/certify_rectangular.py

The basic grouping is prior work; see the revised
[Kauers, Moosbauer and Wood paper](https://arxiv.org/html/2602.11041v3).
The new scoped result is the simultaneous exact two-root optimization
of this state-adaptive matching palette, including the strongly skewed
rectangular cases.
