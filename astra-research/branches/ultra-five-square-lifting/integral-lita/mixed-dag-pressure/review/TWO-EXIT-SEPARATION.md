# Two irreversible solvers outperform either one alone

This exact integer example compares three paid-child recursion
models on the same templates. In the first two, the algorithm
must commit to one permissible downstream method before starting
(it may choose any switch time separately per branch). In the
third it can also choose which downstream method to use separately
per branch. The third model has a strictly lower, exactly determined
exponent. No unrestricted square rank record is implied.

## Exact templates

Use the integer Strassen formula on rectangular blocks. Arrange
physical axes 0 and 1 in a `4 by 4` tile grid and leave axis 2
whole. In the first two grid columns, take four tiles of shape
`1 by 2` (one for each row); in the last two columns, take four
tiles of shape `2 by 1`. Each tile covers its full third axis.
Partitioning the contraction triples this way and summing their
outputs is exact, regardless of which physical index is the
contracted one. Within each tile use Strassen. The resulting
mixed template A has 28 ordinary children with log2 side shrinks
`(3,2,1)`, and 28 with `(2,3,1)`. It has coarse shape `(8,8,2)`;
when its small rectangular children are solved classically at that
coarse shape, it has 112 scalar products.

Downstream template B_i, for `i=0,1`, partitions axis i into four
equal bands and uses Strassen in each. It has 28 ordinary equal
children with log2 shrinks 3 on axis i and 1 on each other axis.
The literal split formulas are integral; the verifier checks all
16,384 ordered Brent coefficients of A and all 1,024 coefficients
for each B template. It also checks the physical tile partition.

Use base-two logs throughout this example. Put `w=log2(7)` and
`D=3-w>0`. For actual log dimensions `x`, the sharp B_i shape cost
has exponent (in units of actual base-two logs)

    h_i(x) = sum x - D * min(x_i/3, x_j, x_k).

Indeed every recursive level adds `log2(28)=w+2` in log
multiplicity and removes five from log volume, saving `D`.
The maximum length before one dimension is thin is the minimum
in that formula up to a constant. This gives both the upper
schedule and the lower by charging each separately solved leaf's
volume (or thin face) times its inverse uniform branch probability.
Ignoring additive padding changes the relevant logs by `O(1)`.
The computed upper is `O(polylog(n) * 2^h_i(x))`: each weighted
intermediate face is bounded by the terminal face or volume.

## Exact lower for committing to one exit

The A pressure is

    M(gamma)=28[2^(-3 gamma0-2 gamma1-gamma2)
                 +2^(-2 gamma0-3 gamma1-gamma2)].

Let `e_A` be the unique root `28[2^(3-3e)+2^(-2e)]=1` in `(2,3)`.
The vector with sum `e_A`, weak coordinate `e_A-2` in axis i and
unit coordinates elsewhere is harmonic for A if `i=0,1`.
It is subharmonic for B_i because

    e_A + 2(e_A-2) <= w+2.

The verifier certifies this strict inequality. Thus if only B_i
is available, this exponential carrier lower-bounds the work even
when the irreversible exit time is chosen independently per
branch. At a square its exponent is `e_A`.

This lower is sharp: ignore B_i. For any proposed `e>e_A` less
than 3, use the three exponential weights with slope permutations
of `(e-2,1,1)`. A contracts each strictly: the two weak-selectable
ones by the root calculation, and the weak-third one since its
moment is `7*2^(-e)<1`. Their sum pays the classical thin leaves
and dominates all face overhead. Induction gives `O(n^e)` at a
square. This also shows that at every growth shape `(x,x,z)` with
`z>=x`, the exact one-exit exponent is `(e_A-1)x+z`; the largest
of those three weights has its weak coordinate on a smaller axis.
The lower likewise comes from its weak selectable coordinate.

## Matching upper and lower with two selectable exits

Put `alpha=(w+2)/5=1-D/5`. The ideal weight

    V(x)=2^(alpha(x0+x1)+x2)

is harmonic for A, since every child loses `5 alpha+1=log2(56)`
in its exponent. Start with equal axes 0 and 1, and axis 2 at
least as large. Axis 2 always stays at least as large in ideal
logs because its shrink is smaller.

For the upper, continue A while the ratio of the two selectable
**log lengths** (larger `L0` divided by smaller `S0`) is below
`8/5` and their minimum is above a fixed large cutoff. When that
ratio first reaches `8/5` at a thick node, it is at most 2: one
step changes each log by at most 3 units. Choose B_i to shorten
the axis with the larger log. The B discount is then

    D min(L0/3,S0,x2) = D L0/3 >= D(L0+S0)/5.

It pays B at cost at most a polylog factor times `V`. If a
selectable log instead becomes small, both are bounded (use the
previous ratio and one-step bound), so the classical volume is
within a constant of `V`. Padding can be handled by tracking
ideal logs on each branch: actual dimensions differ by bounded
additive amounts because all ratios contract, and above or close
to the mandatory thin cutoff their log difference is bounded.
Use a sufficiently large fixed cutoff and all inequalities with
the displayed slack between `3/2` and `8/5`.

Face overhead is also paid in this policy. At a continuation node
its largest face is at most a constant times `2^(x2+L0)` and
its ratio to `V` is at most `O(2^(-c S0))` for a fixed positive
`c`, since `L0<=8 S0/5` and `alpha` is close to one. Each
selectable ideal log falls by at least 2 per continuation level;
reverse geometric summation under the harmonic path weights pays
these costs. This gives upper exponent `2 alpha*x+z` on every
shape `(x,x,z)` with `z>=x`.

For the lower, sample an A path using its harmonic transition
weights. Every one of its 56 children has probability `1/56`,
and each continued level adds an independent fair `+1` or `-1`
to the difference of the two selectable ideal logs. Pre-generate
choices up to a fixed multiple of `log n` even past an actual
exit. With probability tending to one the difference is
`O((log n)^(2/3))` at every possible exit time, by the elementary
maximal inequality or a union bound on binomial tails. The depth
is `O(log n)` because all child ratios are fixed contractions.
The inverse harmonic path probability at a terminal is exactly
`V(root)/V(terminal)` before the uniformly bounded padding effect.

At any such typical terminal of downstream type B_i, let
`s0=x0+x1`. Its discount is at most

    D x_i/3 <= D s0/6 + O((log n)^(2/3)).

The discount defining `V` is `D s0/5`, so the B lower cost is
at least `V * 2^(-O((log n)^(2/3)))`. Classical or fixed-thin
stops already pay `V` up to a constant, since its slope belongs
to the unit cube. Taking the harmonic expectation of cost times
inverse path probability proves a matching exponent lower.
This covers any shape- and child-label-dependent choice of when
and where to leave. Hence the sharp two-exit exponent is

    2 alpha*x + z  on every (x,x,z), z>=x.

At a square the values are about `2.9231466461` with either
fixed downstream solver and `2.9229419688` with adaptive choice.
The gap is strictly positive by the exact certificate. It can
also be seen by strict convexity of A's pressure along the two
weak-selectable vertices about their mean `(alpha,alpha,1)`.
In particular the gain is not due to nominal root counts, input
projection, a more favorable comparison library, or padding.
It is entirely the availability of both irreversible downstream
solvers at each branch.
