# Quadratic saving hardness over Q and Z

On explicit, correct ordinary square multiplication tapes, it is PSPACE-hard to distinguish a local saving of at least \(cn^2\) products from no local saving, for some constant \(c>0\). The tapes may be supplied over either the rationals or the integers and have the optimal exponent \(n^{9/4+o(1)}\). The positive path uses only nonincreasing two-product shears and merges **over the supplied domain**. In the negative case there are no shortcuts even if intermediate coefficients may lie in a characteristic-zero field extension.

With near-optimal tapes, the allowed peak increase and the number of slots touched in an exact move may both reach \(\lfloor n^{1/4}\rfloor\). With polynomial-size tapes, each may be a sufficiently small fixed multiple of \(n^2\). The integer construction is division-free and uses a single observer per constraint edge. Its batched compensation removes a factor of the packet dimension from the leading cost.

- [Gap proof and division-free observer moves](PROOF.md)
- [Batched exact compensation and peak range](BATCHED-STENCIL.md)

    set -o pipefail
    shasum -a 256 -c SHA256SUMS
    python3 -B verify.py | cmp - verified.json
    python3 -B verify_batched.py | cmp - batched-verified.json

The fixtures compare 272 literal integral shears and merges coefficient by coefficient, and check two entire compensated 4-square formulas and each of their interpolation windows. The asymptotic claim comes from the proof. [Navot's all-rings upper bound](https://github.com/selanavot/omega_le_nine_quarters_all_rings) and the [ordinary rational lower bound](https://github.com/openai/math/blob/main/lean/docs/107.md) supply the exponent comparator, not a new matrix multiplication rank record.
