# Exact square-root-width multiplication by localized two-block packing

For X of shape N by N and Y of shape N by floor(sqrt N), there is
an exact native integer split formula of rank and a division-free
arithmetic circuit of total work

    N² exp(O((log N)^(5/9) (log log(3N))^(14/9))).

The same integer circuit works over every associative ring and for
arbitrary biadditive entry operations. All coefficient scalings can
be expanded into additions, so the work bound is not just a count of
nonscalar multiplications or a scaled-coefficient arithmetic model.
This is not a constant-prefactor endpoint result, a claim about the
unrestricted square exponent, or a measured runtime result.
See §5 for the work bound and VERIFY.md for the scope of the local checks.
The comparison is to the exact endpoint upper bound
N² exp(O((log N)^(3/5)(log log N)^(2/5))) implied by [Uznański,
Dec. 16, Cor. 1.2, integer appendix](https://github.com/izulin/thinmatmul).
We build on that paper's two-block lemma, narrow native panel seed,
interval bundle accounting and exact strip tiling. Source equations and
the only new packing changes are specified below.

## 1. Localized, guarded interval-selector lemma

Use the symbols of the [primary source, Appendix E,
Lemma “Subdividing the copies”](https://raw.githubusercontent.com/izulin/thinmatmul/main/main.tex).
A group has s elementary moves. It can use a deterministic binary
decision tree instead of one fixed list of target legs: all reports
sharing a history prefix take the same next move. It must be a valid
sequence of two-block splits on each branch, with matched polynomial
lengths at the root. We allow the moves of different branches to differ
after divergence. Later maps inside separately selected row or column
blocks preserve the exact zero of the first illegal reader pair;
therefore the usual first-disagreement argument applies to this tree.

For each held-axis i, the book of copy labels is [0,H_i). A report has
a history h and three guesses u_i, one from the history's final
interval for each held-axis i. At each relevant split cut the parent
interval at integer b in the specified proportions. Remove a short
guard on both sides: remove floor(delta times the smaller rounded
child length) from *each* child at the cut. The retained child
intervals are still nested. On histories whose ideal cumulative
interval probabilities are at least H_i^(-1/4), these guards leave
H_i mu_i(h)(1-O(s delta)+O(s/H_i^(3/4))) actual tags. In the intended
application all active side probabilities are at least 1/poly(x);
H_i is superpolynomial in x. Hence rounding never erases the guard,
and the distance from any retained x_i to a crossed cut, divided by
the parent's length, is at least delta/poly(x). This follows by
multiplying the survival factors (at least 1-delta) along the path
and charging at most a constant rounding error at each cut. At an
inactive stage the interval is unchanged.

In each separate source convolution x_i+y_i=z_i of lengths H_i,L_i,
the leg indexed by i uses x_i=u_i. Its fixed y-reader uses y_i.
Its fixed z-reader uses y'_i=z_i-u_i. When reports agree these give
the usual reconstruction. For each visited prefix interval of
length l, with origin a, put D=2^floor(log2 l). Take centered
integer blocks of period B=F D (F a large even power of two), with
boundaries B(j+1/2). Both readers use only dot coordinates
y (respectively z-u) in [0,L_i) whose distance from those boundaries
is >=l, for every visited prefix on their path and at the end.

This removes O(s/F) of the y coordinates per history, uniformly
even when L_i is much smaller than H_i. If L_i<=B/4 then [0,L_i)
is at distance at least B/4 from the nearest boundary, so no
removal for that prefix. Otherwise there are at most L_i/B+2
nearby boundaries and total removal O((L_i/B+2)(l+1))=O(L_i/F).
Take exactly L'_i=floor((1-C s/F)L_i) common-length eligible
coordinates on each history, allowing C to cover the final test.
Use these in place of the original full y-dot factor of size L_i.
This is a dot relabeling and truncation, not an evaluation.

### Test at one agreed prefix

Consider a nonzero source-coefficient triple from three reports.
At their first disagreement all earlier reports have the same
prefix and all three interval conventions coincide. For any one
held-axis convolution there, the actual x and the z-reader's
guess u both belong to its common prefix interval. Thus

    (z-u)-y = x-u,          |x-u| < l.

The two buffered coordinates y and z-u must be in the same
centered block (the buffer leaves at least l to each boundary).
Write w(y) for the block's left endpoint and use normalized local
coordinates, computed separately by their own legs:

    X=(x-a)/D,
    Y=(y-w(y))/D,
    Z=((z-u)-w(z-u)+u-a)/D.
 
At this prefix X+Y=Z. Individually, even at unrelated later
prefix reports, each local coordinate has magnitude at most F+2:
every report uses its own tag within its own prefix interval and
the residue within its own centered block. The checks below never
inspect the coefficients of the polynomial root or its shared
base dots, only report and independent convolution coordinates.
They therefore preserve the exact mixed-block zero statements
of the root split, for each fixed independent convolution triple.

At every active move use two successive tests. First use the
ordinary two-block reader-order test, the input reader's branch
label minus the output reader's. At a first reader disagreement
this is positive or the root block is zero, by the same triangular
identity as in the primary paper. When the readers agree on
branch bit j and the held bit v differs, use the following sum of
three *individual* contributions, with beta=(2(b-a)-1)/D:

    held: v(2X-beta)
    y-reader: 2 j Y
    z-reader: j(beta-2Z).

Here each reader uses its own requested branch bit if its report
does not agree with the other's. At an agreed reader bit and shared
prefix, the sum is (j-v)(2b-1-2x)/D, strictly positive at a
disagreeing held bit with lower bound delta/poly(x) by the guard.
It is zero on agreement. Each contribution is O(F) at any later
prefix even when reports or physical coordinates are unrelated.

After all histories agree, two readers must agree on their u_i
for each i or their chosen, disjoint pieces of the shared dot
W_i(h) multiply to zero. This is the same dot-piece check as
Appendix E. Given agreement on u_i, use the final prefix's block
normalization as above and write U=(u_i-a)/D. The individual
contributions X², U²+2 UY, -2 UZ sum to (X-U)², nonnegative,
with equality iff the held x_i=u_i. Sum this final test over i.
All its individual contributions are O(F) even at unshared
prefixes. No positive lower bound on a nonzero final test is
needed, because there is no following test.

This proves an ordinary first-nonzero lexicographic certificate.
Explicitly combine tests with place values a fixed base polynomial
in x, larger than twice the worst O(F) total magnitude divided by
the least positive first disagreement (delta/poly(x)). Later
bad local terms cannot erase that first positive value. For
skipped moves use zero contributions. The final test is one
place, so no distinction between final-axis orders is needed.
All rational denominators are powers of two dividing 2^(2 max_i
ceil(log2 H_i)); clear them *once for the entire group*. Each
leg's final exponent is an integer. Add the same per-leg
baseline at all entries to make the exponents nonnegative.
The resulting matrix maps in a single formal parameter have
maximum degree D_group with

    log2(D_group+2) = O(s log x + max_i log H_i),              (L)

for inverse polynomial delta,F^-1 as specified below. The target
has the same root and reader dot sizes as in the primary interval
lemma, except for the (1-small) x-interval and y-dot trims.
The original coefficient correctness follows: surviving terms
at the common baseline are exactly the consistent histories
with the matched dot coordinates, once each; all nonzero other
terms have strictly higher total degree. The maps use only
integer constants and formal monomials. Large original root
linear transforms are not assigned any variable-specific weights.

## 2. A second-order paired quota schedule

Run the primary Appendix D paired decreases, D_root=2L and a_X=L
at pair boundaries. The first move decreases X by h; the next
decreases a target I in {Y,Z} by h. Put t=h/L and S(t)=-log2(1-t).
The area-preserving probability coins are A=t/(2-t) on the first
reset to X and B=t/2 on the second reset to I. A coin for a move
already at its output label is a dummy coin. Always use these
probabilities in the actual packer.

Inside a dyadic interval use r equal decreases per pair (r a
power of two, at least 4). Group *two adjacent pairs*, with
unchanged h, into macroblocks. In the first pair of each
macroblock choose I *after* the first X-reset: choose the
opposite of the current off-X state if off-X, and an independent
fair Y/Z choice if still X. In the second pair choose the other
target, regardless of state. Thus every macroblock spends one
decrease on Y and one on Z, precisely. On final dyadic intervals
with fewer than r unit steps, pair them whenever possible,
and use fixed moves at the last singleton. Their total
duration is O(log r). The only unmatched last pair, at L=2, is given a fixed second
target in advance. Set each initial nominal length to one plus the
sum of its required future decrements. These initial lengths are the
same on each path by the quotas, and no intermediate length can
drop below the final length one. In every pair both split parameters
(2L/h−1 and 2L/h−2) are positive integers because h divides L.
Thus the chosen branchwise sizes always define valid two-block maps. In particular this is a legal deterministic
decision-tree schedule once the tie choices are fixed. It can
be nested in the group lemma in §1, with group boundaries at
dyadic-interval boundaries.

The primary gain table still applies on each path and each
pair. Exactly S(t) is earned between the two row/contraction
sides, irrespective of I and branch. Width gain, on the pair,
is S(t) iff the state after the first reset is off X and
different from I. There is no width contribution otherwise.
This follows either from Appendix D or directly by comparing
the X dimension before and after a split when X is a reader,
and the ratios (p+1)/(p(1-B))=1/(pB)=L/(L-h) when X is held
and the second move is not skipped.

A change of measure is convenient. It is *only for analysis*,
not a changed copy allocation. For a parameter eps in [0,1/10],
keep the probability of a cut t, but tilt the conditional last
reset after a cut to be off-X with probability 1/2+eps.
Equivalently simulate independent first and second coins of
probabilities A'=(1-2eps)t/(2(1-B')), B'=(1+2eps)t/2.
No cut still has probability 1-t. For the comparison to the
original law, on the outcome “both reset” one can also condition
on which first coin occurred when the last reset was second.
The full tilted law of independent (A',B') has per-pair
chi-square factor at most 1+O(eps² t): each Bernoulli changes
its small probability by O(eps t), and has complement bounded
below. Thus over all pairs the second moment of the likelihood
ratio is at most exp(O(eps² n)). This argument uses the full
two-coin law, which matters for the intermediate state read
by the controller. All fixed-parameter probabilities are rational
if desired. By Cauchy–Schwarz any event with tilted probability
at least 1/2 has original probability at least exp(-O(eps² n)).

The tilted off-X marginal has stationary value p0=1/2+eps;
its deviation when starting at X contracts by each no-cut
probability 1-t. This gives only O(1) aggregate expected
gain correction compared to starting in that off-X marginal:
the telescoping product decays exponentially in elapsed
log-time. For one macroblock, t'=t/(1-t) on its second pair.
The first width reward in stationarity is
p0 (1-A'_t) S(t). After its choice of I, the intermediate state
cannot equal I before the second reset; it equals I with
probability exactly B'_t at the end of the first pair. The
second pair therefore earns width with probability
B'_t(1-A'_(t')). In stationarity the two-pair mean is

    p0(1-A'_t)S(t) + B'_t(1-A'_(t'))S(t')
      = (S(t)+S(t'))/4 + eps S(t) + O(t³+eps t²).

The remainder is uniform for eps<=1/10 and t<=1/4. Expand
A'= (1/2-eps)t+O(t²), B'=(1/2+eps)t,
S(t)=(t+t²/2+O(t³))/ln2 and
S(t')=(t+3t²/2+O(t³))/ln2. In particular the order-t²
terms at eps=0 cancel. Across n dyadic intervals this yields

    E'[G_X] = n/4 + eps n/2
                   + O(n/r² + eps n/r + log r + 1).          (W)

We omit the last O(log r) duration from this calculation.
No asymptotic rigor depends on floating-point computation.

The two other gains have means n/2+O(log r) by Y/Z symmetry
up to the short unit-step tail: the root starts at X and the fair
tie choices preserve symmetry through the balanced macroblocks. All three gains have variance O(n), uniformly in
the relevant eps and r. Indeed a reward in a unit dyadic
interval is bounded by a constant. Couple two trajectories
by their shared tilt/test coins and the same fair tie choice
at each macroblock. The first X-reset at the first pair of any
macroblock makes them identical from that point on. Its
probability in each intervening *full mesh* dyadic interval is
bounded below by a fixed constant (sum of the appropriate A'
at least a positive constant). Thus covariances decay
geometrically with interval separation and sum to O(n).
The small tail contributes a bounded O(log r) random quantity
and may instead be discarded for concentration. The area
identity G_Y+G_Z=n remains true on the tail. By Chebyshev, the
three gains differ from their stated means by o(d) with
probability 1-o(1) whenever d/sqrt(n) tends to infinity.

## 3. An explicit seed budget and bilinear rank

Let b=2^x for an even sufficiently large integer x, ell=ceil
log2(x+2), J=ceil(sqrt(x)), d=ceil(K sqrt(x) ell) for a sufficiently
large fixed K specified below, n=2x-6d, and r the smallest power
of two at least x^(1/4). Use one root of n dyadic intervals split
into groups of J consecutive intervals, shortening the last. Take eps=4d/x (it tends to
zero). The published narrow panel lemma supplies independent
native signed integer (2^d,2^d,2^(theta d)) panels at cost
2^(2d)(1+o(1)) per panel, for fixed theta>0. Floors in
dimensions cost at most O(1) log bits. Interpolate a root
of length exactly 2^n using 2^n copies, as in Appendix E:
its initial output is X with nominal a_X=2^n and consequently
its actual output length is also 2^n.

Use H_i=H=2^ceil(C1 ell(J+ell)), rounded farther if necessary,
and L_X=H/F0, L_Y=L_Z=H F0 for a power of two F0 between
x^20 and 2x^20. For §1 independently take F between x^50
and 2x^50 and delta=x^(-50). All groups have s<=2rJ<=x²
for large x. Put q=#groups and Delta=q log2 F0; then
Delta=O(sqrt(x)ell), and log H=O(sqrt(x)ell). Choose K after
the absolute constants in these two estimates and the fixed panel
exponent theta, so that Delta+2 log H≤min(theta,1)d/10. This
choice does not change the estimates for reset counts or H.

Under the tilted law every group has O(J+ell) resets except
with probability o(1): the full independent two-coin law gives
a Chernoff tail exp(-Omega(J+ell)), or increase the implicit
cutoff constant. Tests are applied to the actual history, which
has no more exchanges than resets. Costs of exchanges to -log
mu_i and -log c_i are O(ell), and ordinary steps cost a total
O(J) in -log mu_i and do not decrease c_i. Thus mu_i,c_i>=H^-1/4
on all relevant prefixes of these histories if C1 is large.
The incoming dots are larger than H², since all gains are
nonnegative, initial log width at least theta d-O(1), and total
possibly negative width shifts only Delta+o(1). This checks the
published floor and bundle size hypotheses. Guard/deletion
changes all relative terms by O(s/F+s delta+s/H^(3/4)) and so
can be absorbed in the published 1-O(1/F0) per-group errors.
It follows from the same formulas (area-increment) and
(border-return), with L'_i and guarded N_i(h) in place of their
old lengths, that the new log shifts are
(+,+,-)log F0+O(1/F0) and the copy factor
(1-O(1/F0))F0^-2. In particular area of eligible histories is
still their probability share of initial panel area, up to
relative 1+o(1) and the floor deficit below. The end of the
root has polynomial lengths one. This step is bookkeeping;
the two genuinely different ingredients are (L) and (W).

With tilted probability 1-o(1), the terminal sides fit, with
log2 U,log2 V at most x-d. Indeed the two mean gains are n/2+O(log r),
and log side is d+n/2+Delta+o(d)≤x-1.9d+o(d).
The terminal log width exceeds x/2+Omega(d), since
theta d+n/4+eps n/2-Delta-o(d)>x/2+d for sufficiently large x.
This uses n/r²=O(sqrt x) and the other errors in (W) negligible
against d. Keep the histories passing the group tests, with both
log2 U,log2 V≤x-d and log2 K_width≥x/2. Their original probability
share alpha is at least exp(-O(ell²)). Fix the tie choice schedule by averaging
before materializing the deterministic tree; the original law
still has at least this success probability. Round near
dimensions to the primary grid with F0 as the grid parameter;
there are x^O(1) states and the total log loss q/F0 is negligible.

Select I_0=ceil(2 b² 2^(-2d)/alpha) initial panels. After
interpolation and all bundle expenditures there are normalized
copies of order 2^(4d-2Delta)/alpha; any single bundle P_t has
log P_t=O(sqrt x ell), at most d/5 by the choice of K. The entire floor deficit in
(border-return), x^O(1) sum_t P_t/I_{t-1}, is therefore
o(alpha), even if alpha is the above small positive value.
The published strip tiling needs only sides bounded by b/2^(ell²)
and obtained area above b² with a vanishing margin. We have
both the side bound and a fixed margin from the factor 2 in
I_0. Crop the widths to sqrt b and tile exactly. The supplier
is a diagonal budget of

    R_b <= b² exp(O(ell²))

products, whose degeneration yields the ordinary (b,b,sqrt b).
All group transformations, including parallel equalization of
orders of different states, use polynomials of maximal log degree
O(s log x+log H) by (L). Composing groups by the usual scale
shift t -> t^(1+h_next) uses log degree bounded by the sum of
the group log degree bounds, plus O(q) for constant shifts.
Initial root and bundle interpolation use constant transforms
in the degeneration parameter. Thus the final seed has order
and degree with log bounded by

    Dlog = O(r x log x + q log H) = O(x^(5/4) ell).

The argument applies also to Laurent orders by shifting per-leg
baselines first. Ring-native extraction is supplied in §4.

## 4. Native extraction once, then optimize the seed scale

Take m tensor powers of the seed of side b. Degree grows by
at most m, not exponentially. Use a single final coefficient
interpolation. Over an infinite field, mD+1 distinct evaluations
suffice. Over a finite field one may choose an extension of
degree polynomial in log(mD+2) accommodating all seed
interpolation and final evaluation lengths, then descend by a
linear functional and schoolbook extension multiplication.

For a single integer tape valid over all rings at once, do the
following separately for primes 2 and 3. Work in the free
central coefficient order Z[zeta_L] with L a prime power of
that prime, larger than all seed convolution interpolation
lengths and the final degree mD. Choose the smallest matching
power; L is at most a constant times the maximum needed
length (or any explicit upper bound of that order). Discrete
Fourier multiplication gives each exact convolution of length
<=L from precisely its required coefficient length many
products if using ordinary interpolation at a subset of roots:
all subset Vandermonde differences are units after inverting
the underlying prime, since 1-zeta_L^a has norm a power of that
prime for a nonzero difference mod L. Equivalently clear the
integer denominators of that Vandermonde inverse with one
power of the prime. Do NOT pad every root/bundle source to L
products; that would destroy the seed count. The constant
interpolation maps are over Z[zeta_L,1/p] and have no formal
parameter degree in the group degeneration.

For the one final extraction, use all L evaluations and the
linear Fourier selector (the orthogonality factor is L).
This produces a split identity over Z[zeta_L,1/p] with no more
than L R_b^m products of extension scalars. There is a fixed
finite recipe: clear denominators using one prime power,
flatten extension multiplication by its integral structure
constants using O(L²) ordered base products per slot, and take
the Z-linear coefficient-of-1 functional in the cyclotomic
basis (it fixes ordinary scalars). These operations give
p^k times the desired identity over Z, for some integer k
possibly different at each prime. Combine the two results
by Bezout to obtain the identity itself. This is a statement
about scalar product count; using very large integer
coefficients can burden bit complexity and additions.
Ordering of left-input then right-input terms is unchanged. A
presentation with the thin dimension in the middle follows by
permuting the three leg labels in the integer coefficient identity,
then evaluating its two input linear forms in the required order.

Let X=log2 N and choose the even integer x near
X^(4/9) (log2(X+2))^(4/9), with m=ceil(X/x). The padded side b^m
is at most bN and its width is (b^m)^1/2, adequate for the crop.
The log contributions are O(x) for padding, O(m ell²) for the seed
rank ratio, and O(x^(5/4) ell+log m) for extraction and extension.
Each is bounded by O(X^(5/9)(log(X+2))^(14/9)). Small N uses
direct multiplication.

## 5. Total arithmetic work, with integer scalings expanded

At any final Fourier value, give the evaluated seed three matrices
A, B and C: two input encoders and one output decoder. Pad their
source and destination coordinates with zeros to common length
Q=max(R_b,b²). Their tensor powers are implemented by applying one
factor matrix on one axis at a time. There are Q^(m−1) fibers per
axis and a dense Q-by-Q application costs O(Q²) scalar operations,
so three transfers cost O(m Q^(m+1)) extension additions/scalings.
There are R_b^m ordered products and O(Q^m) output sums per Fourier
value, and L values. Thus even the dense one-factor transfers add
only one factor Q and m on top of the large Q^m, which costs
O(x+log m) additional log work. This is not dense application of
the full Kronecker matrices.

Make this literal over the integers. For each prime chart clear
all evaluated seed map denominators by suitable common powers
p^a,p^b,p^c for the three legs, simultaneously across the L
values. One can take the product of the individual denominators
or the obvious common denominator obtained during composition.
The powered transformed expression now has the common factor
p^(m(a+b+c)); the final root-weighted sum clears the additional
Fourier denominator L. Evaluate those integral maps in the
cyclotomic basis using fixed integer structure constants. A scalar
scaling has at most O(L²) coordinate operations, a mixed product
has O(L²) calls to the original advertised multiplication or
biadditive operation and O(L³) coordinate scalings and additions.
Project the coefficient of 1 and combine the two prime powers
by an integer Bezout relation. Neither division nor an extension
operation is required of the input ring; the extension basis is
just a finite integer encoding of work.

Here are explicit bounds if an integer scaling must be replaced
with additions. Introduce K_* = exp(O(x^(5/4) ell+log(m+2))),
large enough to bound L, all source and target seed coordinate
dimensions, all local degrees and the number of histories/tie
lists. Seed shapes at intermediate points have logs O(x+ell²):
initial panels, the nominal root and bundle dimensions, and all
three dots have such bounds by construction. Each split changes
a dot by at most 1+1/p apart from allocation, whose allowed
logarithmic increments are bounded by the gain table and tested
bundle probabilities. Independently, the entire source and each
leg's raw group label book are bounded by the product of a
constant number of quantities of log O(x) and exp(O(rx)) possible
choices, which suffices for K_*.

In the Lagrange interpolation inverse at a subset of the roots,
each denominator factor can be cleared by p using the identity
obtained from the value p of the relative cyclotomic polynomial
at 1. Explicitly, for a nontrivial root eta of order p^h,
p/(1-eta) is the evaluation at eta of the integer polynomial
(Φ_(p^h)(1)−Φ_(p^h)(z))/(1−z). Thus a subset of q interpolation
points clears all inverses with p^(q−1). Each such product, its
numerator, and ordinary cyclotomic reduction have coefficient
bit lengths polynomial in L; for example, multiplying two
vectors and reducing modulo the prime-power cyclotomic
polynomial has polynomial size and polynomial coefficient growth
in L and the input bit lengths. Compose the O(x) seed stages:
at each stage additions and products of the represented matrices
increase log coefficient height by the sum of the two input log
heights and polynomially bounded logarithms of matrix dimensions,
degrees and finite support counts. One way to see the required
bound is first to work in Z[z]/(z^L−1), using cyclic convolution
with coefficient l1-norm submultiplicative, then project down to
the cyclotomic basis. Reduction in this representation copies
or subtracts coefficients from at most p positions. Common
denominator exponents add under composition. Consequently every
compiled seed map coefficient (after clearing) has bit length
K_*^O(1), uniformly in the evaluation value, as do the powers
for the final integer scaling and the Bezout coefficients (the
latter may be bounded by the other prime power). Doubling and
adding implements each integer scaling with only K_*^O(1)
additions. Each such factor, and the L and L^O(1) extension
overhead, costs O(x^(5/4) ell+log m) bits in the work estimate.
Hence total arithmetic work has the same final bound as rank.

For completeness the seed choices can be found by bounded
integer enumeration, not by advice about an infinite random
process. Enumerate 2^O(rx) tie lists, the same list across all
histories, and at most 4^O(rx) two-coin histories for a list.
Probabilities have common rational denominator with
O(rx log(r+2)) bits, independent of the controller: the reset
probabilities depend only on the scheduled mesh. Exact guarded
intervals and floor/size tests use rational comparisons (test
the fourth powers against H^-1); the integer grid points
floor(2^(k/F0)) are integer F0-th roots of 2^k for the nonnegative
k used here. One can compute the accepted probability and
choose the best tie list by this enumeration; a fixed success
definition with the rounded terminal widths/sides is used.
With the same finite bounds, dense enumeration/composition of
the evaluated seed matrices is polynomial in K_*: one may
enumerate each report and its integer coordinate maps, with
its one formal weight, and accumulate all entries. Root and
bundle transforms are ordinary Lagrange matrices; dyadic
decoding, truncation, crop and strip wiring are integer maps.
This preprocessing bound is subpolynomial in N for our x.
It is separate from the cost of listing a full circuit gate by
gate and is not a claim about bit complexity for arbitrary
non-fixed input coefficient representations.

## Prior art and distinction

Primary December 2026 endpoint theorem and source are cited
above. Its interval test uses raw coordinates, and its one-root
proportional interval analysis has an O(sum t²) drift estimate.
Its separate many-root harmonic analysis already uses a cubic
error term; the new point here is that a pathwise fixed-quota
adaptive controller obtains it while allowing the same native
low-degree single-root interval tape. [Lee v2](https://arxiv.org/html/2612.07975v2) does not reach
this endpoint. [Staggered extraction](https://github.com/openai/math/tree/main/preprints/Staggered-extraction-for-exact-matrix-multiplication-over-every-field-September-24-2026)
and [Pass](https://arxiv.org/abs/2610.28627) address different
approaches to quantitative exactness. [Aug. 2026 polynomial bounds on
degeneration order](https://arxiv.org/abs/2608.10179) concern other
matrix-slice classes, not this coefficient tree. Ordinary Laurent
composition, one extraction after powering, CRT and transition
concentration are not novelty claims.
