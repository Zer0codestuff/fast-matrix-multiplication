# Exponential minimum catalyst dimensions for fixed matrix-product formats

[The exact theorem and construction](CATALYST-EXPONENTIAL.md) give two fixed source formats, five fixed target formats, and a family indexed by m. Each member has 4m source calls and 20m−1 target calls, with the two relevant outside dimensions equal at (400m,100m). Without a catalyst the border conversion fails. With a returned ordinary tensor factor it works exactly. Against arbitrary nonzero tensor catalysts, even for border restrictions, the minimum largest mode dimension M_m satisfies

    π sqrt(m) − O(1) ≤ log₂ M_m ≤ π sqrt(m) + O(log m).

The same leading constant holds if only the larger outside mode is counted. An explicit finite example at m=100 uses 400 source calls and 1,999 target calls and forces the larger catalyst outside dimension to be at least 2^28. The upper construction is a separate, not necessarily minimal, witness. There is no polynomial dimension cap in the unrolled packet count for this family.

The mechanism separates the classical polynomial fact from the tensor statement:

- A tensor catalyst gives a convex-order condition on a canonical positive aspect measure. Rounding arbitrary ratios to the nearest grid preserves all grid hinges. The nonnegative-multiple or path-eigenvector threshold therefore forces an exponentially wide ratio range in the original catalyst, not just in a selected witness.
- The rounded sine polynomial has exact positive integer coefficients. Its source slots split locally into four adjacent-aspect tiles or five equal-aspect tiles, filling both outside widths exactly. This turns the feasible profile into an actual ordinary fixed-format tensor conversion.

The [primary literature check](CATALYST-EXPONENTIAL-PRIOR.md) credits the classical quadratic coefficient theorem and the geometric-grid majorization method, and distinguishes the finite tensor dimension theorem from asymptotic FMM catalyst barriers. No universal priority is claimed. This is not a scalar-product bound, runtime result, or exponent improvement.

Two peers independently checked the mathematical argument. Exact replay checks 2,541 off-grid hinge identities, 4,864 and 119,808 separately labelled ordered trace terms, and compressed integers for representative instances up to m=10,000. Reproduce the complete local branch:

    python3 -B run_exponential.py
    shasum -a 256 -c EXPONENTIAL-CHECKPOINT.sha256

The [earlier packet-count checkpoint](PACKET-COUNT-INDEX.md) and its hashes remain intact. Nothing was pushed or published.
