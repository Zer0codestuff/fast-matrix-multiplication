# F61 — Closure of the 11-removal neighborhood of DPS201

**Statement (binary, local).** No decomposition of the 4×4 MM tensor into at
most 48 nonzero rank-one terms over F₂ shares at least 38 literal products
with the certified DPS201 binary rank-49 orbit. This includes the reductions
of D's three exceptional integral 49s (F59 gives the explicit isotopies).
In particular, no integral 48 can have such a reduction. This is not a
global obstruction over F₂ or Z, nor a bound over Q.

## Restriction to nine local gadgets

For each mode, let W be the span of the 49 original pair factors, which
are independent. If the overlap is 49−n and the marginal of the n removed
products in this mode has rank d, the intersection of the new pair span
with W contains the independent 49−n shared pair factors and d independent
residual slices supported on the other original pair factors. Thus its
quotient by W has dimension at most n−1−d. F59 excludes quotient dimensions
0–2 for any binary ≤48, so d≤n−4 in all modes. Projecting each factor of a
replacement to the concise spaces of the n old products fixes the target
and does not increase its rank. Hence only these deep local tensors need
to be tested at target rank ≤n−1.

Radii through ten were closed in F59. For eleven removals, the complete
monotone-pruning census accounts for all 29,135,916,264 subsets: 848 of
marginals (7,7,7), two of (6,6,6), and no other cases satisfy the three
bounds. The fast relation-isomorphism classification and the original
canonical-label classification both give nine types. A shared
permutation of the eleven terms, a permutation of the three modes and
the corresponding dependencies between factor masks give invertible
maps of the concise charts, so the local tensor rank is preserved.

The eight 7×7×7 types (848 masks, multiplicities
228,228,76,152,152,4,6,2) have no decomposition of length at most ten.
For a minimal decomposition the pair factors are independent; dependence
would merge one away. The pair span contains the fixed seven-dimensional
slice space, so the needed extension has dimension 0, 1, 2 or 3. The
existing exact local pair-space enumerators handle precisely these
possibilities; their uncapped per-type outputs contain no solution.

## The exceptional 6×6×6 type

The two masks are 292547534976 and 22888099880960, in the native 49-term
order at the fixed representative. Here is a purely necessary-condition
certificate which does not encode the CP polynomial equations.

For a tensor in A⊗B⊗C, the pth Koszul flattening on A takes
∧^p A⊗B* to ∧^(p+1) A⊗C. A rank-one term contributes rank
binomial(dim(A)−1,p), because wedging with a nonzero vector maps only
monomials not containing that vector in a basis adapted to it. Thus the
ceiling of flattening rank divided by this binomial is a lower bound,
also in characteristic two. In all three modes, contracting via the
quotient by any nonzero direction drops the dimension to five and gives
a middle Koszul rank of 51–58. Each term after that projection contributes
at most six. For an original decomposition of ≤9, projecting away any of
its factors leaves ≤8 terms, impossible since 8·6<51. For a hypothetical
ten-term decomposition, this equally excludes repeated directions in
each mode. Moreover its ten distinct directions all belong to the 28
directions whose quotient has Koszul rank at most 54.

For every subspace U of dimensions 2 through 5 in each six-dimensional
mode, project the tensor modulo U and take the strongest Koszul bound
L among all exterior degrees in that mode. At most 10−L selected directions
can lie in U. It is harmless to discard tautologies or to keep only the
strictest bound at a repeated intersection with the 28 eligible directions.
This yields 4,554 explicit inequalities across the three modes.

For each pair of modes, project each by one eligible direction. On the
5×5×6 quotient (up to permutation), compute the largest of the two
middle Koszul ranks on the five-dimensional modes. Exactly 67 of the
784 choices in each pair have rank 49. If both directions occur in the
hypothetical ten-term decomposition, they must come from the same
product, since otherwise the quotient kills at least two terms and
49>8·6. Therefore the selected induced graph of such forced coincidences
cannot have a path connecting two different directions in the same mode.
The CNF uses 522 direct two-neighbor restrictions plus 1,881 paths of
length three; no sufficiency is assumed.

The direction-only CNF (79,690 variables incl. auxiliary variables,
245,781 clauses) is UNSAT. CaDiCaL generated the ASCII DRAT certificate;
drat-trim independently returned VERIFIED (736 core input clauses,
117 core lemmas, 8,705 resolution steps, no RAT lemmas). This excludes the
final two masks. Two direct CryptoMiniSat encodings of the CP equations
also returned UNSAT, both with and without the single/two-direction cuts.

## Exact replay, from class-seeds/arbitrary-single

    head -50 ../../rank48-public/full_binary_rank49_population_flips.in |
      ./pair49_deep_removals.run 11 7 yes >pair49_deep_removals_0_n11.txt \
      2>pair49_deep_removals_0_n11.log
    python3 -B deep_removals_types_match.py 11
    python3 -B pair49_deep_local.py 11
    python3 -B pair49_deep_n11_substitution_koszul.py
    python3 -B pair49_n11_subspace_cuts.py
    python3 -B pair49_n11_direction_sat.py
    ../../rank48-public/proofs/drat-trim.run pair49_deep_n11_direction.cnf \
      pair49_deep_n11_direction.drat -w

Source of census: pair49_deep_removals.cpp. Results of local searches:
pair49_deep_n11_local_results.json and their per-type logs. The fast class
numbers/coordinates are not the same representatives as the slow
canonical classifier; type 5 in both is uniquely detected by (6,6,6).
The Koszul/SAT files use the fast representative. SHA-256 of the full
direction CNF:
91c09590d39427b6ec3ae29b6fb774180da71cf02d4251860cc397ac846cac9f.
SHA-256 of the independently checked DRAT proof:
eace06ae99c61c28c4ed1c52950bec312a346888e73d9150233f2dd513e8cf33.

**Frontier:** at least 12 original DPS201 products must change. The
12-removal census has been started separately; this note gives no claim
above eleven removals.
