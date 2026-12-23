# The one-bank read-once work–space frontier for exact matrix multiplication

This research note studies fixed formal arithmetic tapes over a field with immutable raw inputs, write-only final results, and no writable spill. Read protection is imposed on only one input bank; the other may be reread in any order.

The main unconditional example is multiplication of an \(N^3\times N\) matrix by an \(N\times N^4\) matrix in linear writable space. Protecting one bank gives an exact work exponent of 8. Ordinary Strassen tiling, permitted to reread both banks under otherwise identical rules, achieves \((13+\log_2 7)/2<8\). This is an arithmetic separation, not a practical timing result. It does not follow from a bound on total traffic in a model that permits writable spills.

[The paper](PAPER.md) gives the finite read-count bounds, the rectangular frontier in terms of actual matrix multiplication exponents, and restrictions on the timing of arbitrary rereads. Exact numbers in the broader conditional ranges use separate recent exponent results, whose proof and formal-verification scope are cited in the paper. No new unrestricted matrix multiplication exponent, aggregate-traffic frontier, or priority claim is made.

## Reproduction

Run with Python 3 and no additional packages:

```sh
python3 -B verify.py
python3 -B verify_asymmetric.py
```

These are exact finite checks of quotient identities, strip schedules, chronology and the comparator arithmetic. The asymptotic claims are proved in the paper, not by the checks. `SHA256SUMS` pins the paper and replay sources.
