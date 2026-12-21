# Mixing exact thin-multiplication shapes across the square-root threshold

For $N\times N$ by $N\times\lfloor\sqrt N\rfloor$
ordinary multiplication, an exact integer split circuit has total
division-free work, and hence at most this many ordered products,

```text
N² exp(O((log N)^(15/31) log log(3N))).
```

The same circuit works for every biadditive entry operation on abelian
groups; no scalar division or multiplication by an uncounted integer is
needed. Equivalently, the thin dimension may be the contracted one by
cyclic relabeling of the three coefficient legs.

This is an asymptotic total arithmetic work bound at the full threshold,
not a timing estimate, constant-prefactor bound, new exponent, border-rank
gain or small-size record. The principal comparison is our audited
`5/9` exact bound; Uznański's Dec. 16 exact comparator has log-overhead
power `3/5`. The ingredient new here is mixing layers with opposite
width deviations, and a uniform supercritical use of the previously
released localized selector. No new selector is asserted.

## 1. An exact mixed-shape rule

Use a split circuit for shape (A,A,k_A) and one for (B,B,k_B); the
ordered shape notation here is (rows, contracted, columns). Each has
two linear encoder networks, ordered scalar products, and one linear
decoder network. Let W_A,W_B count their complete arithmetic costs,
including every addition, subtraction and ordered product. We may also
include all leg dimensions and the product count, at a constant factor
on the bounded aspect ratios used here.

Their three tensor-product maps give the exact shape
(AB,AB,k_A k_B). Indeed, the integer coefficient of any physical pair
of input coordinates at an output is a product of the two corresponding
Brent coefficients. The three compatibility tests on physical indices
are then exactly the componentwise tests on their factored labels.
This proves the identity for arbitrary ordered biadditive products.

The circuit size is O(W_A W_B), not the cost of applying dense
Kronecker matrices. On each leg apply factor A's linear network along
the first coordinate and B's along the other. If the source lengths
are d_A,d_B and destinations e_A,e_B, the cost is at most
d_B times A's linear cost plus e_A times B's, or the reverse order.
This applies to the decoder as well. Every length is O(W_A) or
O(W_B); the middle product bank uses r_A r_B slots. Integer doubling
and additions in the constituent networks are counted unchanged.

## 2. A uniform supercritical neighborhood

The [localized two-block endpoint proof, pinned private release
1d28fe548524aa7b4901da30080415234e665fb3](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/1d28fe548524aa7b4901da30080415234e665fb3/results/square-root-width-exact)
also yields the following extension. For an absolute gamma_0>0,
uniformly for 0<=gamma<=gamma_0 and X=log_2 N, it gives
(N,N,floor(N^(1/2+gamma))) with total exact native work

```text
N² exp(O(gamma² X + X^(5/9) (log(X+2))^(14/9))).
```

Here is what changes in the released proof. Let x be the even binary
seed-side log, ell=ceil(log_2(x+2)), d=ceil(K sqrt(x) ell),
n=2x−6d, and r a dyadic mesh in [x^(1/4),2x^(1/4)]. Keep the same
guarded interval test, probability law for physical packing, target
quotas, groups of ceil(sqrt x) intervals, dot starts, and copy sizes.
Change the analysis-only two-coin tilt to

```text
eps = 2 gamma + 4d/x .
```

For sufficiently large x this lies in [0,1/10] on a suitable fixed
gamma_0 range. The original physical transition law is unchanged.
The stationary tilted width mean, plus the O(1) startup and
O(log r) tail losses, is

```text
n/4 + eps n/2 + O(n/r² + eps n/r + log r + 1).
```

The signed O-term is o(d+gamma x) uniformly: the first and tail terms
are o(d), and eps n/r = O((gamma x+d)/r). Adding the initial width
and the stated copy shifts gives width log at least
x/2+gamma x+d for large x, with tilted probability 1-o(1).
In detail, the width margin above x/2+gamma x before the errors is
gamma x+ (5/2+theta−6 gamma)d−12d²/x−Delta, with Delta the
sum of the log dot shifts; Delta is at most a small constant
multiple of d. A floor or the desired integer width
2^ceil((1/2+gamma)x) consumes at most one bit.
The sides still have mean gains n/2+O(log r) by Y/Z symmetry,
and variance O(n) by the same reset coupling. Hence they fit
by a margin of order d. All retained histories obey both side
cutoffs, the width cutoff and the sparse exchange tests.
The latter use a Chernoff bound uniform in eps<=1/10.

Cauchy–Schwarz on the full tilted two-coin law gives physical accepted
probability alpha >= exp(-O(eps² n)), so

```text
log(1/alpha) = O(gamma² x+ell²).
```

It is important not to require the old inverse-quasipolynomial lower
bound on alpha. Use I_0=ceil(2 b² 2^(-2d)/alpha), b=2^x, just
as before. At every bundle stage the normalized remaining copy
count is at least a constant times 2^(4d−2Delta)/alpha. Because
log P_t=O(sqrt(x) ell) is a sufficiently small fixed fraction of
d, the total shape-pooling floor error is
alpha*exp(−Omega(d)) even when alpha is exponentially small.
This follows by dividing the error sum
x^O(1) sum_t P_t/I_(t−1) by alpha before bounding it.
All log dimensions remain O(x) on the fixed gamma_0 range,
and the local degree estimates are unchanged: log D=O(x^(5/4) ell).
The seed cost is therefore b² exp(O(gamma² x+ell²)).

Take tensor powers and perform one exact native coefficient extraction,
including linear maps, coefficient scalings and addition-only expansion
as in §§4–5 of the released proof. Choose x of order
(X log(X+2))^(4/9) and power ceil((X+2)/x) times. Use the seed
width 2^ceil((1/2+gamma)x), so there is no multiplicative floor
loss in the powered width. The seed's gamma² x penalty becomes
O(gamma² X); the other overheads retain the stated 5/9 and 14/9
powers. A bounded range of small sizes is covered by direct multiplication.
This proof uses a uniform tilted analysis, not the claim that the
released result itself already stated an above-threshold formula.

## 3. Split the width deviation, and balance the costs

Uznański's [Dec. 16 manuscript](https://github.com/izulin/thinmatmul)
(Theorem “Work below the threshold” and the “Universal circuit”
extension, with proofs in the [primary TeX
source](https://raw.githubusercontent.com/izulin/thinmatmul/main/main.tex))
gives the log-work overhead O(delta^(-3/2) log(1/delta)) for
width exponent 1/2−delta uniformly in the gap. This is a result
about total arithmetic work, not just the fixed-gap product count.

Set X=ceil(log_2 N), L=ceil(log_2(X+2)), and choose entirely
integer-constructible rational parameters

```text
delta = 1/ceil(X^(10/31)),
gamma = L/ceil(X^(6/31)),
Y = ceil((delta X+4)/(delta+gamma)).
```

For sufficiently large X, gamma<=gamma_0 and 0<Y<X. Use the
supercritical circuit at side $A=2^Y$ with width
$k_A=2^{\lfloor(1/2+\gamma)Y\rfloor}$ and the subcritical
circuit at side $B=2^{X-Y}$ with width
$k_B=2^{\lfloor(1/2-\delta)(X-Y)\rfloor}$. The thin width of
the combined circuit is at least $2^{X/2}$:
the unrounded width sum is at least X/2+4 by the definition
of Y, and the two floors lose less than two bits. Zero pad and
crop to the desired ordinary shape. The baseline A² B² is at most
4N².

Moreover Y=Theta(X^(27/31)/L). The three log-overheads are

```text
delta^(-3/2) log(1/delta)           = O(X^(15/31) L)
gamma² Y                           = O(X^(15/31) L)
Y^(5/9) (log(Y+2))^(14/9)          = O(X^(15/31) L).
```

The last identity uses (27/31)(5/9)=15/31 and
14/9−5/9=1. Section 1 adds these log overheads, so the claimed
bound follows. Finitely many exceptional sizes can again be covered by
ordinary multiplication while keeping a single asymptotic constant.
No complexity claim is made for the practical crossover.

A weaker, independent sanity check uses only the primary paper's
two sides, not our localized selector. Set delta of order
(X/log X)^(-1/3), gamma of order (X/log X)^(-1/6) and let
the supercritical layer have the length fraction delta/(delta+gamma).
Its primary (3/5) overhead, its quadratic deviation cost, and the
subcritical penalty are then all O(sqrt(X log X)). The
(15/31) argument uses the genuinely stronger localized
supercritical extension, not just that black-box corollary.

## Reproduce

See [VERIFY.md](VERIFY.md) for the exact fixture and audit scope.
