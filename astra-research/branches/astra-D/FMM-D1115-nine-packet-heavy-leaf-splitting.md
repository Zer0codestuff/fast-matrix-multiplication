# The heavy-slot cases are closed for nine-term refactors of D1046

Every exact nonincreasing nine-product refactor whose selected terms use
at least five products of one native Strassen leaf preserves all leaf
subtotals. This is a preparatory result, not a full nine-packet claim.

If the large leaf has six or seven terms the remainder has at most three,
so the D1107 heavy-leaf block argument applies as written. When the main
leaf contributes exactly five, use Lovitz–Petrov's splitting theorem in
its matroid form. It suffices that every **mixed** old subpacket S has
sum of three factor spans at least 2|S|+2, and that each within-leaf old
subpacket is minimal. Indeed take the connected components of the
multiset of positive old and negative new complete atoms. Each component
has sum zero by the direct splitting, and if it has k old terms from a
single leaf it needs at least k new terms by rank minimality. If its k
old terms mix leaves it needs strictly more than k new terms, because
otherwise the component would itself split by Lovitz–Petrov Corollary 10.
A component with no old atoms also consumes a strictly positive budget.
The total cannot grow, so each connected component has a single old
leaf and a matching new count; the resulting within-leaf minimal
decompositions stay in their intrinsic factor supports.

All proper mixed subsets with at most four from the main leaf follow
D1107. For the other mixed subsets, at most four leaves always have two
fully direct modes. The finite profile table uses five-term Strassen
rank triples (3,4,4) and cyclic variants or (4,4,4); consult the actual
scope table in the certificate. In the only five-leaf case 5+1+1+1+1,
two direct modes already suffice by that table. With only one direct
mode, each of the two deficient modes has a **direct four-subcohort
including the large leaf**: all 1,120 exact selection pairs checked
using D1061. The factor spans are therefore bounded by the heavy leaf's
three local ranks plus 4+3+3, at least 21, whereas the required sum is 20.
No pure five-term subset is incorrectly assumed unique.

The new grouped condition is an application of
[Lovitz–Petrov Corollary 10](https://doi.org/10.1017/fms.2023.20).
The proof uses exactly the connected-component rather than global CP
uniqueness conclusion. Modular directness used here certifies rational
directness, with no inference made from a modular failure.
