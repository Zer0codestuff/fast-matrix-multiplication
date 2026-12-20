# F144 — the sharp 16/28 fractionality gap is uniform along all four DPS201 rational axes

F143 classified 13 exact rational rank48 witnesses at fixed points. Along **all four exact rational curves** of F37, for every parameter in P¹(Q₂) at which the individual simple tensors admit finite values (including removable coordinate poles), the same sharp dichotomy holds: a homothetic/unimodular physical gauge in every leg leaves exactly 16 nonintegral terms; any nonhomothetic leg forces **at least 28**, and 28 is attained. This is a class/curve-specific arithmetic obstruction and does not treat arbitrary mixed parameters or a genuinely different CP factorization.

The 32 frozen products are literally identical along the axes, so the 65 invariant-subspace tables and the 20-surviving-anchor bound from F143 apply uniformly. Evaluate the 320 scalar-cycle edges and 128 open middle-leg matrix-edge witnesses as rational functions over Q(t), with exact common-denominator polynomial products and cancellation of numerator/denominator gcd. The values at t=0 are independently compared to their exact F143 witnesses, checking both tensor indexing and the order of every open cycle. For the one-leg case also enumerate **every nonzero entry** of each open one-leg contraction `(previous·current)⊗remaining`, not just the first entry detecting a pole at t=0. This permits alternate matrix entries to certify nonintegrality at the exceptional residues where a single chosen entry would fail.

For each polynomial on a 2-adic ball, translate by its center, use the exact coefficient valuations to get a uniform lower valuation bound, and take a finite uniform upper bound only when the constant valuation is strictly smaller than every higher term after the radius rescaling. A rational witness is uniformly nonintegral when the upper numerator valuation minus the lower denominator valuation is negative. Use the integral chart t∈Z₂ and reciprocal chart 1/t∈2Z₂, which cover the whole projective line. In this conservative interval computation each axis is already covered by its **two entire charts**, with no residue subdivision or unresolved cells:

| Axis direction | Scalar graph edges (both charts) | Open matrix edges in the two charts | Single-leg witnesses in the two charts |
|---|---:|---|---|
| `(0, −1, −1/2, 1)` | 320 | 104 / 112 | 48 / 48 |
| `(−1, 0, −1/2, 1)` | 320 | 73 / 104 | 47 / 48 |
| `(1, 0, 0, 0)` | 320 | 72 / 104 | 46 / 48 |
| `(0, 0, 0, 1)` | 320 | 104 / 112 | 48 / 48 |

When a one-leg witness is not certified, its formerly nonintegral term is conservatively allowed as an additional independent-set vertex; the exact subspace-restricted graph optimization still gives at most 20 integral terms. Independently the same upper bound 20 holds in each of the three two-leg scenarios with the appropriate scalar or open-matrix graph. The original 32 frozen terms always remain integral in the original chart, and F37's uniform 16-edge matching forces exactly 16 residual terms nonintegral. Finally the fixed `P=diag(2,1,1,1), Q=S=I` retains 20 of the frozen terms for every parameter, so the lower bound 28 is sharp **everywhere** on these domains, not only at selected points.

Replay in `class-seeds/arbitrary-single/strassen_nested_rational_axes_absolute_gap_all.py` and its `_m0.json`/log. The earlier `...absolute_gap.py` attempted a single chosen witness per one-leg obstruction and left some residue cells unresolved; the `..._all.py` certificate is the final one. No rank48 integral scheme is produced.
