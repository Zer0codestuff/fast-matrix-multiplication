# Exact shape exponents for mixed, phased rectangular multiplication

Independent square and rectangular multiplication calls form a natural,
restricted recursion model. With several irreversible downstream exits,
the optimal shape exponent need not be convex. This packet gives a sharp
backward exponent law, an executable polylog-sized shape planner, a cyclic
extension under a controlled connectivity condition, and one integral
ordinary-MM example whose nonconvex shape law is explicit.

- `MIXED-DAG-PRESSURE.md`: model, exact limiting exponent law, uniqueness
  and implementable finite grid planner.
- `CYCLIC-PHASES.md`: a common-obstacle irreducible recurrent extension.
- `TWO-EXIT-SEPARATION.md`: literal integer templates, arbitrary exit
  timing with one versus two available downstream solvers, and the exact
  balanced square exponent for each.
- `ENTROPY-SHAPE-LAW.md`: complete entropy/affine/exit formula on a cone;
  a strict Jensen gap greater than 0.038 on the displayed test shapes.

The two-exit square exponent is about 2.92294196882304, versus
2.92314664616585 even with arbitrarily chosen exit time into any one fixed
downstream solver. The example is selected to prove a recurrence-model
separation. It is not a new unconditional ordinary matrix multiplication
exponent, and the proof does not cover combining separately paid leaves.

## Replay

From this directory, with standard Python 3 and a shell supporting
`pipefail`:

```sh
set -o pipefail
shasum -a 256 -c SHA256SUMS
python3 -B verify_two_exit.py | cmp - two-exit-verified-v2.json
python3 -B verify_shape_law.py | cmp - shape-law-verified.json
```

The first script verifies all 18,432 literal ordered-coefficient Brent
equations of the three integer templates, computes four exact finite
dyadic budgets, and encloses both limiting square rates by rational
intervals. The second script gives outward rational bounds for the
entropy-piece breakpoint and the strict Jensen gap. No external
dependencies or downloaded formula files are used. The theorem proofs
explain why the finite tests certify the template and displayed
arithmetic, not the general limiting convergence by themselves.
