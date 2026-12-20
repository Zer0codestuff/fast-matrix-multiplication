# Sharp exponents for mixed-child recursion with several exits

Fix a finite library of exact ordinary matrix multiplication
templates over a ring. For a prescribed action, each child solves
one full ordinary rectangular product independently. The dimensions
of child `e` are the parent dimensions times fixed positive ratios,
up to bounded upward padding. Write the vector of their negative
natural logarithms as `d_e`; require `sum_i d_e[i]>0`. A single
axis may grow. Linear encoding and decoding in a fixed action
cost at most a constant times the sum of input and output faces.
These are the same paid-child conventions as the phase law.

Each state is a phase. A child may stay in its parent's phase
or go to a **strictly later** phase in a finite directed acyclic
phase graph. Different children of the same action may have
different shapes and different destinations. At any shape one
may stop classically, and optionally choose from a list of free
irreversible exits to later exact solvers. Constant-cost ratio
transfers can instead be included as ordinary actions. Stopping
thin may use any full-shape exact paid solve. No sharing of work
between declared independent children is included.

This extends the convex-support phase law to nonconvex choices
of downstream solver. It also covers mixed actions that have
some children continuing recursively and others already paid
by *different* downstream modes. It does not assert unrestricted
matrix multiplication rank lower bounds or solve a general
phase graph with cycles between distinct states.

## Exact shape equation

For dimensions of growth `ceil(N^x_i)`, `x_i>=0`, write `U_s(x)`
for the exponent at phase `s`. Determine it in reverse topological
order. Write `S=x0+x1+x2`, `f(x)=max_i(S-x_i)`. The terminal
obstacle `g_s(x)` is the minimum of `S` and the exponents of all
optional downstream exits. For a prescribed recursive action `a`,
let

    H_a(p) = log sum over its staying children e exp(-p.d_e),
    b_a(x) = max over its downstream children e U_dest(e)(x).

An empty staying sum means `H_a=-infinity`; an empty downstream
list means `b_a=-infinity`. Multiplicity of staying children is
counted exactly in `H_a`. In `b_a` the constant scale differences
and multiplicities do not affect a growth exponent.

The exponent is the unique continuous function on the closed
positive orthant with `f<=U_s<=g_s` and boundary `U_s=f` when any
axis is zero, satisfying the following two test-function conditions
at interior points:

* A smooth function touching from above at `x` with slope `p`
  satisfies `H_a(p)>=0` for **each** action with `b_a(x)<U_s(x)`.
* A smooth function touching from below at `x` with slope `p`
  and `U_s(x)<g_s(x)` has **some** action with `b_a(x)<=U_s(x)`
  and `H_a(p)<=0`.

The distinction between the strict and nonstrict floor tests is
part of the statement. In particular a purely downstream action
is allowed and need not be represented by an artificial staying
child. At a tie, no undocumented smoothness is required. With
no downstream children these are the usual viscosity tests for
`max(U_s-g_s, -min_a H_a(grad U_s))=0`. With several exits the
function need not be convex; a single support function generally
loses information.

The optimal exact arithmetic cost in the stated template model
is `N^(U_s(x)+o(1))`, uniformly on compact growth-shape ranges in
the exponent sense. The nonuniform proof below can also be
compiled with a grid-size polynomial in `log N`.

## Why the scaled exact recursion satisfies the tests

Choose a sufficiently large fixed thin threshold. If all axes
exceed it, bounded upward padding cannot prevent a uniform
strict log-volume shrink. Every branch therefore has
`O(log N)` levels. Raising the thin threshold changes optimal
cost only up to a constant: cut at the first new thin level and
replace by classical work, at most a constant times the largest
face there. The replaced independent full-shape solve already
costs at least that face, up to a constant in formal split rank
or arithmetic circuit cost. The cuts are disjoint.

At phase `s` form a leaf-charge recursion on the actual padded
integer shape. A voluntary stop has charge `exp(g_s(log n))`;
a fixed-thin stop can be charged classical volume. For action `a`,
add the charges of its staying children recursively and use
`exp(U_t(log n_e))` for a child entering later phase `t`.
Minimize between stopping and the action sums. These are positive
real surrogate prices, not additional multiplications of entries.
Inductively downstream shape exponents give actual rates between
these charges times `exp(±epsilon sum log n_e)`, with uniform
constant factors. Leaves enter a downstream solver only once,
and log volume is at most the initial one. Thus those factors
cost at most arbitrary exponent slack at the root. Overhead
from in-phase encoding and decoding costs only a polynomial
log factor: each exact template's child face sizes sum to at
least the same parent face, by flattening that full ordinary
identity. For each of the three faces, the sum at any level is
no greater than the sum of that face over terminal charges.
Use all three to bound the maximum face, and sum over levels.

Take natural logs of the optimized surrogate charge and divide
by `L=log N`, at log coordinate `log n/L`. These scaled values
are between `f` and `S` (a bounded fixed-factor discrepancy at
terminal costs would vanish), and are at most `g_s` in the
interior. This follows by the same face lower on every exact
action and by the classical stop. Any limiting boundary value
is necessarily `f`, as the two bounds coincide there.

Consider upper and lower relaxed limits as `L` grows: the
limsup or liminf of values over lattice log coordinates tending
to a specified `x`. For a test touching the upper limit from
above, take a nearby discrete local maximizer of value minus
the test (add a vanishing strict perturbation if needed). The
log displacement of each continuing child is
`-d_e/L+o(1/L)` at an interior point. Its scaled value increment
is at most the test increment. Divide an action sum by the
parent charge, which is at most that action sum. If
`b_a(x)<U_s(x)` along the convergent upper-limit sequence, all
its downstream terms in the ratio tend to zero exponentially.
The remaining terms are bounded above by
`sum_stay exp(-p.d_e)+o(1)`. It must be at least one, proving
the subsolution test. A purely downstream action with too
cheap a floor gives an immediate contradiction by this same test.

For a lower-limit test from below with strict value below `g_s`,
the minimizing discrete action is not the optional stop. Pass
to a subsequence where a single action minimizes. Its child
sum equals the parent charge. No downstream child can have
limiting exponent strictly larger than the parent's, which
proves `b_a(x)<=U_s(x)`. Each continuing child's increment is
now bounded below by the test increment. Those terms alone sum
to at most the parent charge, giving `H_a(p)<=0`. This is the
supersolution test. Local maximizers/minimizers exist on the
finite lattice points of compact neighborhoods; every child is
in the required neighborhood for sufficiently large `L`.

## Comparison, including ties and the nonconvex obstacle

Here are details of uniqueness; they are also what give the
full limit rather than just a subsequence. Let `u` be a bounded
on compact sets upper semicontinuous subsolution and `v` a
lower semicontinuous supersolution, with the displayed boundary
ordering. Suppose `u>v` somewhere. Work below a larger finite
total log coordinate `R`. Replace `u` by

    u_eps(x) = u(x) - eps * [S + 1/(R-S)]

for sufficiently small positive `eps`. A positive difference
survives somewhere, but it cannot attain a maximum at the top
`S=R` or at a zero axis. At any above-test slope `p` for
`u_eps`, if `b_a(x)<u_eps(x)` then the above-test slope for `u`
is `p+q*(1,1,1)`, with `q>=eps`. Every staying child has
strictly positive total shrink. Therefore for a nonempty
staying sum the subsolution test implies `H_a(p)>=eps*d_min>0`,
where `d_min` is the minimum total shrink of any child. An empty
staying sum cannot pass the original subsolution test at all.

Use the standard doubling of variables: maximize
`u_eps(x)-v(y)-|x-y|^2/(2 eta)` and let `eta` decrease. The
positive difference keeps maximizing pairs away from the zero
axes and the top, and `x-y` tends to zero by compact bounds and
the penalty. The smooth tests for both functions have common
slope `(x-y)/eta`. Since `u_eps<=g_s` and the gap is positive,
continuity gives `v(y)<g_s(y)` at such maxima. The super test
chooses an action satisfying `b_a(y)<=v(y)` and `H_a(p)<=0`.
For small `eta`, continuity of that floor (or its identically
infinite-negative value) gives `b_a(x)<u_eps(x)`. This contradicts
strict positivity of the same `H_a(p)` from the above-test,
or its impossibility when the stay sum is empty. The proof
uses a fixed positive gap, not equality or a claimed derivative
of a nonsmooth maximum. Thus `u<=v`.

Apply comparison to the two relaxed limits. They agree, are
continuous, and give local uniform convergence (otherwise take
a violating sequence on a compact set and a convergent shape
subsequence). The usual dilation `U_s(c x)/c` obeys the same
tests because the earlier phase values and the boundary are
homogeneous. Uniqueness gives positive homogeneity, starting
with classical and proceeding in reverse phase order. Uniform
comparison on normalized aspect ratios supplies the actual
cost estimates used at downstream children in the induction.

## A finite-scale compiler with only a polylogarithmic table

When the library itself is explicit, including the classical
last phase, the proof has an executable shape planner. At
`L` comparable to initial log volume, use mesh of order `1/L`
in the three **unscaled** log sizes and stop classically when
the smallest mesh log is at most `sqrt(L)`. The latter cutoff
vanishes after dividing by `L`. For each thick child, round
`x-d_e+1/L` upward to the mesh (coordinatewise, with a slightly
larger fixed numerator if needed for computing `d_e`). This
dominates the ordinary upward padding for large `L`, since
`exp(-sqrt(L))` is smaller than the mesh. Use the mesh coordinates
as **upper-bound labels** of the actual shapes, not as compulsory
extra padding. Perform the chosen exact action at the actual shape
with its original bounded padding; the next geometric label covers
the actual child sizes. A cutoff in the mesh can be performed
classically at the actual sizes. The log difference between each
mesh label and its actual shape is `O(1)` along any thick path:
mesh errors add `O(1/L)` per step, whereas actual rounding is
upward relative to the same ideal shifts. Therefore an actual
fixed-thin cutoff cannot precede a still-thick `sqrt(L)` mesh
label at large `L`. This avoids charging any physically rounded
subproduct outside the prescribed bounded-padding model.

The sum of mesh coordinates strictly decreases at every thick
action. There are `O(L^6)` mesh triples of log volume bounded by
a fixed multiple of `L`, since each coordinate uses `O(L^2)`
values. Finite phases multiply this count only by a constant.
Fill the log-sum-exp Bellman table by increasing volume; optional
zero-work exits can be filled in reverse phase order at equal
volume. Store the minimizing action or exit. For logarithmic
prices, approximating each row to `O(1/L)` causes `O(1)` error
along `O(L)` levels: log-sum-exp and minimum are 1-Lipschitz in
the sup norm. Approximate minimizers have the same property
up to a fixed factor of that per-row allowance. All constants
of a rational fixed template and ordinary exp/log evaluations
need only polynomial bit work in `L` at this precision.

The rounded padded scheme has the same test-function limits:
its thick displacement error tends to zero before scaling, and
at its growing thin cutoff the normalized boundary is still
squeezed between face and volume. The above comparison applies.
Thus this explicit reproduction of the optimal exponent does
not require an exponential geometry planner or a supplied exact
viscosity function. The claim is about the leading arithmetic
exponent; no universal quantitative rate of PDE convergence or
bounded constant-factor overhead is asserted.

## Checked prior-art boundary

The half-relaxed-limits method is classical; compare [Barles and
Souganidis, Convergence of approximation schemes for fully
nonlinear second order equations](https://doi.org/10.3233/ASY-1991-4305).
There is a related logarithmic Bellman structure in [Jelito,
Pitera, and Stettner, Risk-sensitive optimal stopping](https://arxiv.org/abs/1912.02486).
For the exact multiplication setting see [Kauers, Moosbauer,
and Wood, Exploiting the Structure in Tensor Decompositions](https://arxiv.org/abs/2602.11041),
and [Demmel et al., Fast matrix multiplication is stable](https://arxiv.org/abs/math/0603207)
for nonstationary recursive schedules. The claim here is the
specific nonconvex mixed-destination DAG exponent law and its
separately paid exact ordinary compiler. It does not claim that
viscosity comparison or log-transformed stopping is new.
