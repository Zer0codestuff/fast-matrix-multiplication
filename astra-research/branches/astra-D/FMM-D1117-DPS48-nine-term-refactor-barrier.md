# The D1046 integral 336 witness is frozen even under ≤9-term exact refactors

Over characteristic zero, starting at the integral Eisenstein-vertex
8³/336 witness D1046, every finite sequence of exact nonincreasing
refactors with at most nine selected products preserves the 48 original
MM₂ leaf subtotals. Therefore 335 cannot be reached by any such path.
This is a fixed-start, bounded-packet statement, not an unrestricted
tensor-rank lower, and not a claim for temporary insertions. The new
nine-packet proof uses mixed finite-characteristic certificates only
for rational directness; unlike earlier proofs, it does not assert the
entire result over F₂₅₁.

## Compression to four independent finite-field sectors

At each of the 144 factor planes (3 modes × 48 leaves), reduce the
integer generating matrices mod 2 and work over F₄, adjoining omega with
omega²+omega+1=0. On each physical 2×2 block apply the same similarity
from the eigenbasis of the Eisenstein companion. The replay verifies
that each of the four sectors, indexed by a pair of eigenlines, has
rank **one** as a projected 16-dimensional ray. The original plane
has dimension four over F₄. Since the sectors are direct and the sum
of their ranks is already four, the plane is exactly the direct sum
of those four rays. This also accounts for the two exceptional
odd-prime lattice repairs in the fixed tape; no assumption that their
raw coefficient entries were diagonal is needed.

Hence multiple whole factor planes are direct exactly when their
corresponding rays are independent in all four sectors. An F₄ success
certifies a nonzero original integer minor mod 2 after descending field
rank, and therefore rational/characteristic-zero directness. A failure
is conservatively not interpreted in characteristic zero. The packed
F₄ incremental elimination branches through exactly the lexicographic
prefixes whose sectors may still be independent. It encodes each
vector as 16 two-bit GF(4) scalars, and checks multiplication and
inversion directly in the polynomial basis. Every distinct seven-leaf
set is represented by its colex index, including those skipped for an
already deficient prefix. Direct-set counts, out of 73,629,072 per
mode, are 72,370,528 / 72,370,528 / 71,134,496.

## Refactor proof

For at least five terms in one leaf, D1115 handles all cases by an
exact splitting argument (6/7 cases) or the connected-component form
of Lovitz–Petrov (5 cases). In particular all 1,120 relevant
five-leaf/two-deficient/large-leaf flags have in each deficient mode
a direct four-subcohort *containing* the large leaf. This uses the
standard five-term Strassen mode triples, not an untrue assertion
that a pure five-term subset is uniquely decomposed.

For at most four terms per old leaf, Lovitz–Petrov applies once total
factor span ≥20 for the full selected nine, and the proper subpacket
tests have already been established by D1100/D1104/D1107. Where up to
six leaves have two globally direct modes, the small occurrence table
keeps the largest two per-leaf span contributions in the weak leg.
All entries pass. For five/six leaves with at least two deficient
modes, maximize the weighted lower bound over explicitly certified
direct subcohorts. For seven/eight leaves use the same test for every
potential extra occupied leaf: the weight of an occupied leaf in a mode
is its local rank of 1, 2, or 3 actual products; the table uses the
four possible triple profiles. The downward subset-max recurrence
over a fixed chosen leaf set stores the largest certified direct
subcohort containing any requested heavy-label subset, so no search
over continuous factor values is required.

For nine distinct leaves, check all 1,677,106,640 choices (most are
certified in a whole prefix group): two direct 7-subcohorts in separate
modes and a direct 6-subcohort in the remaining mode suffice. A certified
prefix remains valid on every extension. Of all nine-sets only **480**
remain after these F₄/mod-251 tests. An independent dense modulo-251
fallback produces explicit direct larger subcohort minors: aggregate
span lower bounds 21 in 96 cases and 23 in 384 cases. This closes all
nine cases; the fallback does not assume that every whole nine-set
has directness in all modes.

Induct across refactors as in D1107: a within-leaf seven-product
replacement remains a rank-seven Strassen isotope, preserving the
local mode-profile classification. No reduction occurs in any step.
The proof permits arbitrary factor coefficients within the field,
arbitrary choices of the replaced terms, and arbitrarily many steps.

## Exact local replay artifacts

* Sector basis `scout_D1114_DPS48_four_sector_planes.py`, followed by
  `scout_D1114_DPS48_four_sector_seven_direct.cpp` executed with argument
  `7 D1114-D1046-f4-four-sector-rays.in D1114-F4-direct-seven-flags.bin`.
* Weighted and prefix census `scout_D1116_DPS48_nine_packet_census.cpp`
  with `D1061-macro6.out D1104-strassen-small-types.txt D1114-F4-direct-seven-flags.bin`;
  save stdout in `D1116-nine-packet.out`.
* Independent dense fallback `verify_D1117_DPS48_nine_packet_exceptions.py`
  verifies all 480 explicit cases. JSON
  `597edb0bd75aa5a868275455dbd0a89a6091ef43b4fb821a9c895e987c5c5ed8`.
* Summarized pins and small occurrence table
  `verify-D1117-DPS48-nine-term-census.json`
  SHA256 `4165f9f242f113bf3a9368200141f1ca182132118ec60ca5e72fcc74d3134d4c`.
* The local splitting priority and source are
  [Lovitz–Petrov Corollary 10 and Theorem 2](https://doi.org/10.1017/fms.2023.20).
