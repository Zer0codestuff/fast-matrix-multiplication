# Reproduction and provenance

Run from this directory with Python 3 (standard library only):

    set -o pipefail
    shasum -a 256 -c SHA256SUMS
    python3 -B verify.py | cmp - verified.json

The exact replay constructs 120 opposed-helper Laurent fixtures
over the integers and F₂, F₃, F₅ and F₇. The cases exercise dense
auxiliary output factors, both explicitly shared banks, and
a second valuation parameter. It compares 24,600 ordered
constant-coefficient positions to the target plus auxiliary,
and verifies 20,507 higher terms, including 6,518 with actual
poles in the source parameter. The tape has no negative term
in the extraction parameter. The script also checks 255
exact rational slack controls. These are tests of the identity
and the algebraic optimization, not an enumeration of schemes
at large square sizes and not a benchmark.

The construction combines a common-input single-helper
calculation, the independently proposed opposite shared
helper to cancel the other mixed term, and the arbitrary
rectangular-auxiliary specialization. The earlier single-helper
checkpoint is not part of this release. An independent proof
review checked the arbitrary auxiliary, both mixed cancellations,
and the formal specialization despite poles. A second reviewed
spectral maximizer symmetry, the auxiliary shape and the
absolute every-field border-rank overhead in the primary
December source. Both reviewers independently matched
the complete byte replay. The repository coordinator repeated the
same check on this allowlisted copy before publication.
