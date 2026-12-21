# Near-optimal matrix multiplication tapes with long local-search barriers

An exact formula for ordinary square matrix multiplication can be only a subpolynomial factor above minimum rank and still require \(2^{\Omega(n^2)}\) local moves before its first net saving. These examples have a saving route. The lower bound applies at any fixed peak allowance and fixed packet width, including the usual flips and plus moves, over every fixed finite field.

A second theorem allows both the extra-product allowance and the number of products touched per move to grow as \(n^\delta\). It is PSPACE-hard to distinguish a saving of \(n^\eta\) from no net saving, for every fixed \(\eta<2\) and \(\delta<(\omega-2)/5\). The proof removes the one-output-row requirement from the earlier [net-saving gap](../net-saving-gap/README.md), then constructs the padded exact formula with a polynomial-size feature bank. Both statements also hold in the physical symmetry quotient.

Read [the proof](QUADRATIC-CORE.md). To reproduce the scoped coefficient checks with Python 3 and no dependencies:

    shasum -a 256 -c SHA256SUMS
    python3 -B verify.py | cmp - verified.json

The replay checks all 12,288 ordered Brent coefficients of three 4-square compensation fixtures, changing pool projections in three characteristics, and exact finite-field stencils. The fixtures isolate the new identities; they do not enumerate long search paths. The exponential path estimate comes from the proof. Neither result improves the ordinary square scalar rank or exponent.
