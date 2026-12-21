# Exact two-row outer products over the dual numbers

Multiplying each of two shared dual-number scalars by b independent
dual-number scalars requires exactly ceil(11b/2) split scalar products,
over every field and for every positive integer b. The construction
has integer coefficients and needs no division.

Equivalently, ordinary 2×2 by 2×b multiplication cannot use fewer
products if arbitrary bilinear functions of the low coefficient
vectors may be added to the crossed outputs. This is an exact rank
stability statement, not an improvement to any ordinary square
matrix multiplication bound.

[Proof](PROOF.md). The lower bound permits arbitrary exact encoders
that mix all grades and columns. It uses a symmetric tensor lift
and a quadratic moment in the right-input quotient. The upper
bound uses two products per low column and groups the high
products by ordinary two-column Strassen blocks. For widths
1,2,3,4,5, the respective counts are 6,11,17,22,28.

## Exact replay

    set -o pipefail
    shasum -a 256 -c SHA256SUMS
    python3 -B verify.py | cmp - verified.jsonl

The standalone verifier uses only Python's standard library. It
checks all 2,862,080 ordered coefficient positions of the integer
witnesses through width 64, tests the symmetric and outside-quotient
moment calculations over four finite fields, and verifies exact
substitution and reconstruction on randomly disturbed fixtures.
The proof, not the fixtures, establishes the unrestricted lower
bound. The published ordinary <2,2,b> rank comparator is discussed
in PROOF.md. No claim of historical priority is made on the basis
of a targeted search alone.
