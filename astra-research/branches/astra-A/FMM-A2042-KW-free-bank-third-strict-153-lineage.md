# A2042 — Nonuniform opposite-coefficient retraction gives a third strict 6³/153 chart

This is an exact 153-product algorithm over any associative unital ring, not
an improvement over the known 153 or a proof of rank 153. The strict-ternary
tape is FMM-A2031-KW-153-new-ternary-lift-result-TERNARY-EXACT-0.json
(SHA c55f65dacaafe5cb88dab63154282f22646d1261faf475f5d4f3b77313a3ec4e).
The output weights are cyclic/trace-oriented (transpose the third indices
for ordinary row-major output). A2033 performs a separate ordered integer
replay of all 46,656 coefficients, zero errors.

The new per-product characteristic-zero matrix-rank multiset is distinct
from both earlier A1538 variants and A1993, even after every permutation
of the three axes (A2034). For example it has twelve products with three
rank-one factor matrices, compared with 24 or 30 in those three exact
reference tapes. This proves inequivalence under physical GL₆³ gauges,
product and factor scalings/permutations and global axis relabeling, not
inequivalence from every published 153 scheme. It still shares 122
literal binary products with A1993, so we claim no separation of flip
components.

## Construction and exact local optimum

Start with the exact archived 186-product 6×6×7 parent
FMM-A1990-KW-proj-aware-19.txt, ultimately descended from the
[Kauers–Wood 183](https://arxiv.org/abs/2505.05896) rectangular seed.
Rigidly kill the physical column e₀ on the B side, and use matching
coordinate inclusion on C. Allow *all* changes of C weights preserving
the entire tensor, not just changing the physical inclusion section.

For the projected dyad matrix D whose columns are U⊗V, coefficients of
every C-slice solve one common affine system. If K is a basis matrix for
ker D, all re-encodings are H' = H+KX, with X a matrix of free linear-form
rows. A slot i vanishes iff K_i·X = −H_i. Split by the disjoint support
components of a chosen kernel basis: all choices are independent across
these components. Any feasible set of zero slots extends to zero slots
whose K_i form a full basis in their component, because an additional
independent equation always has a solution. Thus the finite enumeration
of independent bases is exact; it is not merely ordinary paired column
basis re-encoding, which may force unnecessary nonzero slots.

Over Q the rigid cut leaves 161 dyad slots and rank D=157. The three
nontrivial kernel components have respectively (8,7,4) slots and
nullities (2,1,1); independent constraint basis searches (13,6,3 checked)
kill at most (3,2,2) slots, and all optima combine: 161−7=154. No remaining
coefficient is fractional. The [−8,8] integer tape FMM-A2030-KW-free-bank-r154-exact-Q.json
has SHA 8420571f5b5172572c9f1b0cd4c4b9b3385e189775c7e386dc5bbda67d2e16f9
and has both the direct sparse and independent dense-oriented exact
Brent checks. This beats the previous best 155 obtained from this
specific archived parent by its prior separable projection pipeline,
but again not the public square record.

Over F2, one additional input slot is already zero; three independent
kernel components have (7,7,4) slots and nullity one each, kill two per
component and reach the same 154. Starting from this exact F2 seed,
A2029 discovers exact 153 by 47,095 bounded steps. A2031 then solves its
strict ternary signs: 2,343 variables, parity rank 2,314, 29 free bits
and zero remaining sign-count constraints. The solved signs yield the
fully verified exact integer tape above.

## What has not reached 152

The 564,837-step binary walk A2032 and 5,000,000-step integer walk A2034
on this new lineage stay at 153 (these are completed bounded controls,
not obstructions). A2038 exactly optimizes all opposite coefficients
when each A2031 paired dictionary is enlarged by the 16/15/14 new
rank-one dyads found in the complete *specified* 10,323–10,716 direction
charts of A2037. Minima remain 153; this does not assert saturation of
every possible rank-one dyad in the span. The larger union of six
lineages retains unresolved 56–59 slot components: A2035 and A2036
timed out, not disproved. The best exact known count remains the
[Moosbauer–Poole 153, catalog replay](https://fmm.univ-lille.fr/6x6x6.html).

Files A2026 and A2039–A2041 contain separate work. The exact A2026
Fano-triangle certificate on one local 15-product residual is not
a global lower bound, and does not directly advance the construction.
