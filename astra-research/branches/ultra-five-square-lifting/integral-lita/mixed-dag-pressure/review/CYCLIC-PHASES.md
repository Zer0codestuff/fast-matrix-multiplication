# Mixed-destination cycles under unavoidable stay connectivity

The fixed-start mixed-DAG theorem also permits a phase to contain
several internal states with cycles. All optional exits have the
same obstacle `g` at every internal state. Recursive actions may
also send prescribed children downstream and keep different
children in different internal states. Assume each recursive
action has at least one staying child, and the staying graph has
no nonempty proper subset `C` such that every state in `C` has
some action with all its staying children in `C`.

This is a qualitative, adversarial connectivity hypothesis, not a
positive-entry or aperiodicity assumption. It says that, if we
follow suitable **one** of the staying children at each step,
every internal target state can be forced within bounded depth
against any sequence of selected actions. The proof is the
backward attractor: starting from a singleton target, add states
where every action has a staying child already in the attractor.
A proper fixed complement would be a forbidden invariant set.
Deleting some actions while leaving each row nonempty retains
the hypothesis.

Under these assumptions there is one sharp exponent for **all**
initial internal states, still determined by a scalar nonconvex
obstacle, but with a price-dependent Perron pressure. This extends
the fixed-start conclusion, not just a uniform worst-start bound.
The hypothesis does not cover arbitrary reversible state graphs
or state-specific optional obstacles.

## Restricted pressures

For individual action `a` in state `s`, write `b_(s,a)(x)` for
the maximum exponent of its downstream children, `-infinity`
if there are none. Staying children with next state `t` have
weighted sum `A_(s,a,t)(p)=sum exp(-p.d_e)`. For any restriction
to nonempty subsets of actions in every row, set

    lambda(p)=min over deterministic row policies pi rho(A_pi(p)).

Its rowwise minimum map has a positive eigenvector `v` at that
same eigenvalue. To see this, temporarily add positive entries
in every action row and apply the positive row-minimum
normalization on a simplex. Choose row minimizers at a positive
eigenvector; their matrix has that Perron root, and all other
policy matrices dominate its action on that vector. Pass to a
limit of normalized vectors as the perturbation tends to zero;
there are finitely many policies and their radii are continuous.
The limiting nonnegative eigenvector is nonzero. Its zero states
would form an invariant set: at each zero state a minimizing
row sends every staying child to another zero state. Thus it is
positive. The eigenvalue is positive since every row has a
staying child, and every policy matrix has a positive cycle.
For fixed restrictions, adding a positive common amount `q`
to the slope coordinates decreases `lambda` by a factor at
most `exp(-q d_min)`, from positive total child shrink and
entrywise Perron monotonicity.

For a proposed height `u` at shape `x`, let `lambda_<` use only
rows with `b_(s,a)(x)<u`, and `lambda_<=` use `b_(s,a)(x)<=u`.
If a strict row is empty, the upper-test pressure is interpreted
as `+infinity` (no condition). An empty weak row cannot pass
the below-test continuation rule. The exact tests are now:

* Above-test at `u`: `u<=g`, and `lambda_<(p)>=1`.
* Below-test at `u<g`: all weak rows are nonempty and
  `lambda_<=(p)<=1`.

The face boundary and classical bound are unchanged. This
includes the one-state test with every action having a staying
child. The more general singleton theorem additionally permits
pure downstream actions.

## Derivation from the scaled arithmetic recursion

Use the same leaf-charge recursions as in the main theorem,
with state as an additional label. Take the upper relaxed limit
maximized over initial states and the lower relaxed limit
minimized over them. For the upper test restrict to all strictly
affordable rows at the limiting shape and height. If every row
is nonempty, use its positive pressure eigenvector at the test
slope `p`. Perturb the smooth test by `log v_s/L` at state `s`
before maximizing value minus test across all shapes and states.
This tends uniformly to the original test. Along a continuing
edge from `s` to `t`, the test ratio is now
`exp(-p.d_e) v_t/v_s+o(1)`. Terms from strictly cheaper downstream
children vanish relative to the parent charge. The parent
charge is no greater than every allowed action sum. Taking its
minimum over the strictly affordable actions in the selected
state therefore gives `lambda_<(p)>=1`. Empty strict rows
require no proof.

For a lower test at height strictly below `g`, first show that
**every** weak row is nonempty. Follow an optimal surrogate-cost
tree along a staying attractor path of bounded length to any
specified state `t`. At all nodes along this path the charge is
at most that at the root, since the optimizing action charge is
a sum of positive child charges. A common voluntary exit would
have exponent above the root at these nearby scaled shapes, so
it cannot interrupt the bounded prefix. Nor is the prefix thin
at an interior test shape. If the weak row at `t` were empty,
every action there would include a downstream child of strictly
larger exponent than the root, also impossible. This proves
affordable actions in all rows. Use the positive eigenvector of
those weak restrictions and minimize the similarly perturbed
test difference over all states. A minimizing actual action
at the selected state has `b<=u` by its exact sum equality.
Its continuing children alone give a ratio at least their
pressure row evaluated at the corrector. Every such row is at
least its row minimum `lambda_<=(p)`, so that root is at most
one. This completes the lower test.

## Scalar comparison still suffices

At a positive gap in doubled variables, subtract the same
strict diagonal barrier from the upper-test function as in the
main theorem. The below-test's weak affordable actions are
strictly affordable at the above-test point, in every row,
because the downstream floors are continuous and the height
gap is fixed positive. Thus the subsolution restriction has
at least all the supersolution's actions and its minimum
Perron root is no larger. At the common slope, however, the
strict diagonal barrier forces that root strictly above one,
whereas the below-test gives at most one. This contradiction
proves comparison. The max-upper and min-lower limits agree,
which gives the sharp exponent simultaneously in each initial
state. Homogeneity and local uniform convergence follow as
before. The explicit rounded shape planner applies unchanged:
within-state and between-state staying edges both strictly
shrink total log volume.
