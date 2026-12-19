# One ordinary rectangular multiplication, unbounded batching gain

No mixed-format job, no tensor catalyst. For any positive integer `q`, set

    b=4q+2,      u=b²/4=(2q+1)²,
    J=MM(u,4,4).

A job multiplies an ordinary `u×4` matrix by an ordinary `4×4` matrix. Count independent `MM(b,b,b)` multiplication calls with arbitrary linear pre- and post-processing. Then:

- One job costs exactly **two calls**.
- For **k independent jobs** with separate right matrices, the exact cost is **k+1** whenever `1≤k≤q`. Thus 2k separately-optimal calls become k+1; the saving `k−1` is unbounded as the primitive size grows, even though the target inner and output widths stay fixed at four.
- For a **single taller product** `MM(ku,4,4)` (one shared right matrix), the exact cost is **k+1** throughout the larger range `1≤k≤2q`.

These minima still hold when an opponent may use a border restriction. The upper bounds are exact linear maps, not degenerations. For example, with `b=18`, four independent multiplications of `81×4` by `4×4` need **five** ordinary 18×18 calls, rather than eight separately. With a shared right matrix, a single `648×4` by `4×4` multiplication needs exactly nine such calls.

## Lower bound

Each job has `4u=b²` variables in each outside mode, so `k` jobs need at least `k` source calls. With exactly `k` calls the outside modes are saturated. The square-mode determinant of any restricted source slice is zero or a constant times `product_i f_i^b`, where every `f_i` has degree `b`. This form of factorization is also necessary on the border, since it is projectively closed (see [transport proof](TRANSPORT.md)).

For independent jobs the target determinant is `product_j det(X_j)^u`; for one taller product it is `det(X)^(ku)`. All irreducible factors have degree four. But `b=4q+2` is not a multiple of four. No source `f_i` can divide the target determinant. Hence `k` calls are impossible in both cases.

## Upper bound

A single source call has room for `q` disjoint diagonal 4×4 right-matrix blocks and up to `b` outside rows per block. The two unused width coordinates are zero. Split each independent target's rows into `q` groups of length `b` and one group of length `b/2`: `u=bq+b/2`. Every group fits a slot. Placing the `k(q+1)` slots, potentially from different jobs, in groups of `q` gives `k+ceil(k/q)` calls. At `k≤q` this matches the lower bound. If the right matrix is shared, adjacent jobs' partial row groups may instead be joined; the `ku` total rows occupy `ceil(ku/b)` slots, giving `k+ceil(k/(2q))` calls. This matches the lower bound up to `2q`. No optimality claim is made outside the stated ranges.

Both lower and upper proofs work over any field. These are counts of a fixed square tensor primitive, not scalar tensor rank, BLAS performance, or an asymptotic-exponent advance. The primitive width varies in the unbounded-gap statement.

Replay: `python3 -B single_gap.py | cmp - single_gap.json`; `shasum -a 256 -c SINGLE-GAP.sha256`. The two sets of variables for independent jobs are never identified in the coefficient verification.
