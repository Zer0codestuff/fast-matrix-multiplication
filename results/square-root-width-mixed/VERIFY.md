# Exact replay and proof scope

Run with Python 3 and a shell supporting pipefail:

    shasum -a 256 -c SHA256SUMS
    set -o pipefail
    python3 -B verify.py | cmp - VERIFIED.json

The standard-library replay uses exact integer and rational arithmetic.
It checks 90,000 ordered Brent positions in a cropped Kronecker example,
350 axiswise encoder positions, 474 width and cost ledgers, and 1,422
relative flooring ledgers. The small fixture's rank is not a new record.
The proof and sources, not the finite fixtures, justify the asymptotic
work bound.

The symmetric construction was developed by FMM research agent Ultra1,
using its prior audited localized selector. Ultra3 independently checked
the Kronecker maps. Ultra6 independently replayed the source manifest,
read the primary uniform work bounds and verified the uniform tilted
width, margin, alpha-relative flooring, and work balance. The source
core manifest SHA-256 is
e6f7105ec0c7fd0238732be368fe852767f514edfa471fdccaf87d0a30df8fcf.
The two replay files are unchanged; only wording and release scope were
adjusted. The unequal-aspect and proxy-model notes are not included.
