# Net shortening can be hard even with a polynomial saving gap

Start with one correct ordinary square matrix multiplication
scheme. Allow flips, merges and plus moves, but cap the number of
intermediate products at the starting count plus a fixed allowance.
For every fixed η<1 it is PSPACE-hard to distinguish a route that
saves at least n^η products from a case in which no route can save
even one. Here n is matrix side length. The starting formula can
have n^(omega+o(1)) products, within a subpolynomial factor of
optimal rank. The result holds over every fixed finite field and
after quotienting by physical matrix multiplication symmetries.

This is a one-input optimization decision, not connectivity to a
supplied formula. Returning to the starting count after a plus
does not count as a saving. The theorem concerns the difficulty of
local search; it does not improve the scalar count of ordinary
multiplication or its exponent.

- [Net shortening with a fixed gap](NET-SHORTENING.md)
- [Polynomial saving gap](POLYNOMIAL-SAVING-GAP.md)

The polynomial extension uses a shared linear code to observe the
target edge configuration and sparse expander-walk triples to test
legality. Its conditional scalar-pinning bound charges the temporary
slack, not the size of the saving gap.

## Exact checks

From this directory in the same checkout as the earlier
[bounded-peak package](../bounded-peak-flip-graph/):

    set -o pipefail
    shasum -a 256 -c SHA256SUMS
    python3 -B verify_net_shortening.py | cmp - net-shortening-replay.jsonl
    python3 -B verify_coded_gap.py | cmp - coded-gap-replay.jsonl

The first verifier checks 33,199,170 core coefficient positions by
exact sparse equality, including all zeros, and exact local moves
over F₂, F₃ and F₅. The second checks small concatenated codes,
592,704 exact ordered witness-cover cases, and discrepancy-matrix
basis updates over those three fields. These verify the local
identities, not an enumeration of the asymptotic hard instances.
