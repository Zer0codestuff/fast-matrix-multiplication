# Sharp matrix multiplication repair exponents, with returned pair labels

This proves the exact exponent of repairing an ordinary matrix
multiplication core that loses arbitrary linear directions in any
combination of its three factors. It covers all rectangular ambient
shapes and independent loss rates. For square side N and N^alpha
lost directions on each input, the correction exponent is
1+alpha/2+alpha²/16. At alpha=1 it is 25/16.

The ambient matrix multiplication exponent is not being improved:
the result measures correction cost, without charging for the
compressed core. The source theorem used for evaluating the
formula is the [known exact ordinary rectangular exponent](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf),
also stated in the
[official Lean formalization scope](https://github.com/openai/math/blob/main/lean/docs/107.md).
The proof itself does not use spectral geometry or need to choose
spectral points.

[Full proof](PROOF.md). The central operation is an exact
restriction from a masked multiplication with one paired label
to a dense rectangle with the **same label returned**. The label
can be reused through successive tensor copies. Applying this to
powers of the mask makes the recovered rectangular area match
the number of allowed coordinates at the exponent scale.
An echelon torus degeneration handles oblique directions.

## Exact replay

Run from this directory with Python 3.9+:

    set -o pipefail
    shasum -a 256 -c SHA256SUMS
    python3 -B verify.py | cmp - verified.json

The verifier checks 1,166 pair-wire maps covering 278,856 ordered
coefficient positions, plus nine returned-label fixtures
through one to three consecutive exact restrictions. The latter
cover 12,476,820 ordered positions (including zero positions by
exact sparse-support comparison). It also checks three torus
limits, the arithmetic of 26,364 clipped shapes, and two
rectangular repairs. The general claims follow from the proof,
not from extrapolation of these checks.
