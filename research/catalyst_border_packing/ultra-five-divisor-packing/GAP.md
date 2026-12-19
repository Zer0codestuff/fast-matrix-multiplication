# Two calls per job, exactly k+1 for k jobs: an unbounded strict additivity gap

Take any even primitive size `b≥4`, and define one job to consist of two independent products:

    J_b = MM(b,b−1,b−1) ⊕ MM(b/2,2,2).

Let `cost_b` count independent ordinary `MM(b,b,b)` multiplication calls with linear preprocessing and postprocessing. Even if border restrictions are permitted, the **exact** costs are

    cost_b(J_b) = 2,
    cost_b(k independent copies of J_b) = k+1,  for 1 ≤ k ≤ b/2.

Thus for any `k≥2`, choosing `b=2k` gives a completely explicit job where separate optimal execution costs `2k` calls and optimal batched execution costs `k+1`. The saving is `k−1`, unbounded as the primitive width grows, and the ratio approaches two. There is no auxiliary catalyst, limit in the positive construction, or assumption about the linear maps in the lower bound. This is a fixed-block resource result: it is **not** strict subadditivity of scalar tensor rank, a runtime comparison, or a new matrix-multiplication exponent. In particular `b` varies in the unbounded-gap claim; the exact equality is not asserted for `k>b/2` at fixed `b`.

## Lower bound

Each job saturates the two outside variable-space dimensions:

    b(b−1) + (b/2)·2 = b².

Fewer than `k` calls cannot hold their outside variables. With exactly `k` calls these modes are saturated, and the [border transport criterion](TRANSPORT.md) applies. In each source row of width `b`, let `g` be the total number of width-`b−1` target slots across all jobs and `h` the width-2 slots. Then

    (b−1)g + 2h = b.

For even `b≥4`, `g` can only be zero or one, and `g=1` would leave a remainder of one. So every one of the source rows has `g=0`; no large target block can be produced. This excludes `k` even on the border.

Equivalently, on the square slice the target determinant is a product of the independent large and small generic determinants. A source `b×b` pencil would need a degree-`b` factor; it cannot include a degree-`b−1` factor since there is no degree-one irreducible target factor available to complete it. Proper projective factorization prevents a degeneration from removing this obstruction.

## Upper bound

Spend one width-`b` call per job on its large product, cropping a single coordinate on each of the width axes. A single further call handles **all** the small products: put the `k` independent 2×2 right operands in disjoint diagonal blocks. Put each left input in the corresponding two columns of the first `b/2` rows, and select the matching output columns. Since `2k≤b`, all blocks fit. No cross terms occur because the right matrix has zero off-diagonal blocks. This gives `k+1` and matches the lower bound.

For example with `b=16`, eight copies of a pair of shapes `(16,15,15)` and `(8,2,2)` require exactly 9 ordinary 16×16 calls, whereas solving eight jobs separately costs exactly 16 calls. All 29,056 nonzero ordered coefficients and all zeros are checked for this example. For larger `k` at fixed `b`, the same construction gives an upper bound `k+ceil(2k/b)`, not claimed to be sharp.

Replay with `python3 -B gap.py | cmp - gap.json` and `shasum -a 256 -c GAP.sha256`. The verifier compares sparse expansions of all three variable families without relying on pseudorandom tests.
