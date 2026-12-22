# The D1046 integral 336 witness is frozen under ≤10-term rational refactors

Over any characteristic-zero field **not containing a root of
z²−z+1**, in particular Q or R, every exact nonincreasing refactor of up
to ten products starting from D1046 preserves all 48 original native
MM₂ leaf subtotals. Therefore 335 cannot be reached by any finite path
of such steps. In particular this rules out arbitrary integer steps
of this size. The nine-packet bound D1117 applied over characteristic
zero generally, but this decisive tenth argument genuinely uses Galois
conjugation: no tenth result is claimed over C or the Eisenstein field.

## Grouped reduction criterion

With seven selected terms from one old leaf, the other at most three terms
split by the already verified D1107 heavy-leaf block lemma. Otherwise it
suffices to certify sum of old factor spans at least 22 for the whole
ten products. In fact apply Lovitz–Petrov's splitting condition to the
connected parts of the signed union of old and proposed new atoms.
A connected part mixing two old leaves and using fewer than ten old
atoms cannot have at most that many new atoms: D1117 would force separation
into exact leaf subtotals. The native pair-support spaces form a direct
sum (D1119/D1121), so then its full old and new multiset splits by its exact
leaf supports, a contradiction to connectedness. A single-leaf part needs
at least its old number by rank minimality, and a part with no old atoms
only spends new terms. A mixing component containing all ten old atoms
cannot itself be connected within the ten-new-term budget if the old
span sum is ≥22, by Lovitz–Petrov Corollary 10. Consequently the budget
forces every part purely native, without asking five-term or six-term
single-leaf subsets to be uniquely decomposed internally.

The ordered product count and valid within-leaf Strassen isotope support
are therefore preserved at the next state, proving the induction. This
uses an inductive refactor statement about all *smaller* selected subtotals,
not a blanket assumption that CP decompositions of every proper packet
are themselves unique.

## Exact support census through the last 24

The small-strata table (D1122) uses the precise Strassen rank triples through
six terms and the available direct subcohorts. In the 6+1+1+1+1 case
with two deficient modes, use a direct four-subcohort including the
large leaf in each weak mode; with one deficient mode, a direct triple
including that leaf suffices. For 5+2+1+1+1 with two deficient modes, the
given total lower is 11+5+3+3=22. At six or more leaves use the weighted
proper-subcohort checks; this includes 5+1+1+1+1+1. If all three direct
mode bounds or two direct modes with the generic two-largest profile
table already certify the target, no fallback is needed.

For many leaves, avoid storing every eighth independence flag: by
matroid heredity an eight-set is independent in the F₄ sector
arrangement iff all its seven-deletions pass and it is not one of the
listed minimal eight-circuits. Those 17,044/17,044/17,028 circuits were
obtained by testing every possible dependent last extension of an
independent prefix and rereading all seven-deletions. These are native
four-plane independence flags in each mode, not small observed native
factor ranks. Combine them with D1061 and D1114. The 10-distinct branch
checks all 6,540,715,896 choices, mostly by an already sufficient prefix.
It leaves 56 explicit fallbacks. D1127 gives 32 with full sum ≥25 using
exact mod-251 minors and the remaining **24** at sum lower 21, without
claiming that a mod-p rank failure is a characteristic-zero failure.

## Galois obstruction in the 24 critical cases

On each mode of each remaining case, use the exact four-sector direct
plane decomposition over K(zeta) of D1121. For arbitrary nonzero vectors
chosen, one in each plane, assign each vector its *first* nonzero sector
in any order of the four sectors. The rank of the whole factor list
is at least the sum of ranks of the ray lists in the assigned groups:
choose an independent set in each leading projected group; the selected
vectors remain independent by the block-echelon argument on the first
nonzero group. Ranks of the exact rays are bounded below by their verified
F₄ reductions, whose projective data are computed from the exact D1121
sector charts. This rule allows degenerate sector patterns and does not
assume the chosen factors themselves are supported on exactly one sector.

All three mode minima are ≥7 for the 24 critical lists. In mode C,
the **only** assignments attaining the F₄ lower value seven are the four
monochromatic assignments (D1128/D1129, exact subset-minimum DP and
exhaustive minimizing branches). If an actual list has C-rank seven,
for every sector that occurs in any factor it must occur in every factor:
otherwise order that sector first, yielding a nonmonochromatic leading
pattern, which would give rank at least eight.

Galois conjugation of the exact Eisenstein coordinates swaps sector
0 with 3 and 1 with 2. Every original factor is over K, so any occupied
sector entails its conjugate partner. Each occupied sector projection of
the 10 vectors therefore has full projected rank 7 with its original
labelled ray list, up to arbitrary nonzero individual scales. If the
actual span has dimension 7, each projection is a linear isomorphism
on that span and the two labelled conjugate configurations necessarily
become projectively equivalent.

The exact Q(zeta) check D1131 excludes **both** conjectured projective
equivalences in each of the 24 supports, hence also over K(zeta). It uses
a common seven-label basis in the two rays, checks all source
coordinates of the exact basis expansions, and tests whether ratios of
the remaining columns can be written as row scalars divided by column
scalars. A nonzero mismatch of the ratio propagated along a bipartite
cycle excludes equivalence. No finite-field equivalence inference,
bounded-height assumption, or assumed compatibility of the new refactor
terms is used here. Thus C-rank is at least eight over nonsplit K,
and the old sum is at least 7+7+8=22, closing the last cases.

The artifact `verify-D1132-DPS48-ten-term-refactor-barrier.json` records
the actual source pins, and the independent final exact arithmetic proof
uses `verify_D1131_DPS48_ten_galois_projective_obstruction.py` with
`verify-D1131-DPS48-ten-galois-projective-obstruction.json`
SHA256 `3827581d8e32f580d685b235b23e3ef6c22aca883a36534f1a06bbb219fce087`.
The analytical grouping uses
[Lovitz–Petrov Corollary 10](https://doi.org/10.1017/fms.2023.20).
This is a fixed-start refactor obstruction, not a proof of 8×8 rank 336.
