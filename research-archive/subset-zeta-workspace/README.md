# The exact no-spill time–space exponent of the subset zeta transform

The full subset zeta transform takes one scalar per subset of a `k`-element set and returns, for every subset, the sum of input scalars indexed by all its supersets. This research note gives the optimal asymptotic work exponent for every fixed writable-space exponent between zero and one, with immutable random-access input and an unreadable final-output stream.

[The paper](PAPER.md) gives a uniform addition-only algorithm and matching formal arithmetic and input-read lower bounds over every field. It separately treats classical and quantum query lower bounds over fixed finite fields in the stated input-oracle and space model. This is a transform result, not a new dense matrix multiplication exponent or a measured hardware result.

## Reproduction

Run with Python 3 and no third-party packages:

```sh
python3 -B verify.py | cmp - replay.json
```

The replay checks exact ordered coefficients and input-read counts of finite instances of the uniform construction. It supplements, but does not replace, the mathematical proof. `SHA256SUMS` pins all included files.
