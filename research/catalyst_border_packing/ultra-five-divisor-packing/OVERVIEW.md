# Exact matrix-tensor conversions and batch costs

**Main result:** [Complete saturated transport for arbitrary rectangular shapes](FULL-TRANSPORT.md). When the two outside variable spaces are saturated, a direct sum of matrix products can border-restrict to another such sum if and only if a single nonnegative integer matrix matches both widths and the row multiplicities. Every permitted conversion has an exact block construction over the original field. The short [square-slice proof](TRANSPORT.md) uses polynomial factorization; the aspect-free proof normalizes an arbitrary limiting matrix pencil by formal changes of bases.

**Concrete consequences**

- [Prescribe any activation period](PERIOD.md): for any `m≥2` a fixed ordinary square primitive and a fixed job have exact all-batch cost `2k + indicator(m∤k)`. [At width 16](FIXED-PARITY.md) the cost is 3, 4, 7, 8, … for 1, 2, 3, 4, … jobs.
- [A single ordinary rectangular format](SINGLE-GAP.md): four independent 81×4 by 4×4 products need exactly **five** independent 18×18 matrix calls, rather than eight separately. The general formula gives an unbounded strict savings in fixed-primitive call counts.
- [Catalysis](CATALYST.md): a job requiring nine 4×4 calls can be obtained from eight when both sides are tensored with the same direct sum of a 2×2 and a 4×4 multiplication. That factor is not free. [Without a catalyst](BATCH.md), two such jobs use exactly 17 calls.
- [Beyond saturation](SLACK.md): a forbidden saturated transport cannot be rescued by sublinear outside-dimension losses when its row multiplicities scale at fixed widths. [Amplified maximum slice ranks](CONVEX.md) see rational, not necessarily integral, transport.
- [One surplus width](SINGLE-TARGET.md): the largest row count obtainable from `MM(a,qv+1,qv+1)` at target width `v≥2` is exactly `a q`, even with a border restriction.

The bounds are on a **specified square-multiplication primitive**, or on a one-source conversion, not on scalar rank, elapsed time, or the unrestricted exponent. No claim is made of priority over the literature. All algorithms are for ordinary matrix products. Detailed scope, full proofs and checks are in the linked notes.

**Replay all results:** from this directory run `python3 -B run_all.py` and `shasum -a 256 -c CURRENT.sha256`. All fourteen local programs use only the standard library. The earlier `ALL.sha256` and `reproduce.py` retain the first ten-result checkpoint.
