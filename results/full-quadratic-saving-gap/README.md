# A quadratic gap for exact local matrix multiplication search

For every fixed finite field, some positive constant \(c\) makes it PSPACE-hard to distinguish a correct ordinary \(n\)-square formula that can save \(cn^2\) products from one that cannot save a single product. The input formula uses \(n^{\omega+o(1)}\) products. The positive paths use only exact two-product shears and merges. The no case includes arbitrary exact local replacements under the stated peak and packet caps, even when both caps grow polynomially.

The [proof](PROOF.md) obtains the full quadratic saving, rather than the earlier exponent gap \(n^{2-\varepsilon}\), by using a constant-gap source reconfiguration problem and a deterministic observer code with only a constant number of replicas per edge. It does not change any ordinary scalar-rank bound and says nothing about unrestricted rank.

Replay with Python 3 and no dependencies:

    set -o pipefail
    shasum -a 256 -c SHA256SUMS
    python3 -B verify.py | cmp - verified.json
    python3 -B verify_birth_free.py | cmp - birth-free-verified.json

The checks cover 432 exact Schur defect matrices, 12,077 legal-choice tests in the approximate readback cubes, finite observer groups over two fields, and 4,320 exact ranks across birth-free updates over three fields. The previous ordinary Brent compensation checks remain in the [quadratic-core package](../quadratic-core-shortening/README.md). The asymptotic hardness follows from the proof, not from extrapolating the fixtures.
