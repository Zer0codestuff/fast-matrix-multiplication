# Mixed-aspect catalysts: complete spectral screen, exact limits

The results here concern fixed matrix-multiplication tensor resources. Catalysts are tensor factors on both sides, not free extra calls. All positive conversions use exact coordinate operations. The work makes no claim about scalar bilinear rank, running time, an improved matrix multiplication exponent, or publication priority.

- [Complete spectral criterion for arbitrary aspects](CATALYST-NONGRID.md). All strict power moments plus two logarithmic endpoint tests exactly characterize when any catalyst can remove the convex aspect-profile obstruction, unless the two measures already agree. The proof constructs a rational finite catalyst by a geometric-grid sandwich and a positive polynomial multiplier. The earlier [spectrum note](CATALYST-SPECTRUM.md) gives the finite-grid calculation and identifies the relaxed problem.
- [No spectral-only characterization of actual catalysis](CATALYST-PEELING.md). A yes instance and a no instance have identical complete weighted aspect measures and identical ordered variable dimensions on each side. Both pass every strict moment test. A hidden common extreme sector blocks the no case even against arbitrary border catalysts.
- [Minimal genuine catalyst with unequal aspects](CATALYST-SPECTRUM.md). An explicit source/target pair outside dimensions (36,21) does not convert even by a border restriction. Adding an ordinary catalyst of dimensions (2,3) makes it exact, with 120 verified ordered coefficients. The outside dimension sum 5 is optimal against arbitrary tensor catalysts; the reversed (3,2) also fails.
- [Exact replacement when the weighted aspect measures agree](CATALYST-ASPECTS.md). Even with several different rectangular aspects, arbitrary border catalysis can be replaced by an exact ordinary matrix-product-sum catalyst with the same two concise outside dimensions. Its proof tracks all mixed slope grades using the earlier generated-algebra lemma. Together with the spectral tests it gives cancellation of two-way catalytic equivalence between arbitrary direct sums.

The complete spectral criterion is also a classification of **fractional transport after some ordinary catalyst**: once the catalyst is fixed, [fractional transport](CONVEX.md) is exactly the same convex order condition. Actual transport needs integers, and the yes/no pair above proves the distinction persists even under arbitrary catalysts.

For earlier fixed-resource transport, batching and tensor-power results, start at [CATALYST-INDEX.md](CATALYST-INDEX.md). Reproduce this full local checkpoint with:

    python3 -B run_aspects.py
    shasum -a 256 -c ASPECT-CHECKPOINT.sha256

All 27 programs use standard-library Python. The previously saved replay and integrity snapshots are left intact.
