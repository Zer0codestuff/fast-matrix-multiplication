# The D1046 integral 336 witness is frozen even under ≤7-term exact refactors

Starting from the 48 separated Strassen/MM₂ leaves of the exact 8³/336
integral D1046 witness, **any finite sequence of exact replacements of at most
seven products by no more products** preserves the 48 leaf subtotals and
cannot shorten the tape. This is characteristic zero (also holds over F₂₅₁
using the rank-seven Strassen isotopy theorem there), without assuming
elementary flips, bounded coefficients, a fixed analytic chart, or a bound
on path length. It is not a lower bound for arbitrary 8×8 decompositions,
for other initial witnesses, or for larger packets/temporary insertions.

## A strong two-direct-mode block splitting lemma

Let T be a rank-r tensor in A₀⊗B₀⊗C₀, and append k nonzero atoms
a_i⊗b_i⊗c_i, where the b_i and c_i respectively form independent exterior
lines in complementary spaces B₁ and C₁ to the old factors. Each a_i is
outside A₀; no joint independence modulo A₀ is required. Then every
decomposition of the sum of length at most r+k splits into a minimal
r-decomposition of T and a k-decomposition of the appended subtotal
supported on B₁,C₁.

To prove this choose any k of the proposed terms whose B projections give
a basis of B₁ in the quotient by B₀. They exist by B-flattening. Eliminate
them by projecting B onto B₀ with their B-factors as kernel. The r or
fewer survivors now sum to T+Σ a_i⊗x_i⊗c_i. If some projected x_i is
nonzero, this tensor still has nonzero A projection modulo A₀ (use the
independence of the c_i, and a_i outside A₀). Eliminate one of its actual
contributing terms with nonzero A factor outside A₀ by a map fixing A₀
and killing that factor; after projecting C onto C₀ this gives T with at
most r−1 products, a contradiction. Hence all x_i vanish. The kernel of
that first projection was exactly B₁; since any nonzero external B
projection can extend to the chosen basis, every proposed term has its
B factor purely in B₀ or purely in B₁. There are exactly k with B₁
factors: at least k by exterior flattening, at most k by rank-r projection
onto the old legs. The same holds for C. The B₁,C₁ projection has rank k
and requires at least k slots with both factors exterior, so those two
sets of slots coincide. Project to the two blocks; this concludes.
No rank-additivity conjecture or condition on the A₁ subspace was used.

For 6+1 and 5+2 occupancies of a seven-term move, the large subtotal is
in a single leaf and has minimal rank equal to its number of products
(otherwise the entire rank-seven leaf would shorten). The one/two small
atoms have independent factors in B,C and A directions outside the
large leaf by pairwise plane disjointness. For 5+1+1 there are at least
two modes globally direct across the three leaves (D1100), so the lemma
still applies in those modes; the two individual other directions
are outside the large leaf in the remaining mode. The appended two
products are independent in all three modes even when this last mode
is not globally direct, because their two leaves are pairwise disjoint.
The two-product subtotal has its unique length-two decomposition by the
Lovitz–Petrov criterion (or by the two independent rank-one directions
in its opposite pair span). Thus the original two complete products
are kept literally; the other five products keep their own leaf subtotal.
Any rank-minimal decomposition of the latter stays in its own intrinsic
mode supports.

## All other seven-term mixed packets

With at most four products per leaf, Lovitz–Petrov reduces uniqueness to
every subpacket having sum of three factor spans at least 2s+2. The tests
for proper subpackets hold by D1100 because none contains five products
from a single leaf. For s=7:

* For at most four leaves, two globally direct modes exist and in the
  remaining mode any two leaves are direct. The replay's small Strassen
  rank-profile table retains the two largest contributions in the weak
  mode. Every occupancy holds even if the leaf strains and weak mode
  are chosen adversarially.
* For five leaves at least two direct modes: the occupancies are
  (3,1,1,1,1) and (2,2,1,1,1). In the latter both direct modes give 7
  and a weak mode at least 4. In the former the triple has ranks at least
  (2,3,3) in sorted order. If a direct mode has rank 2 for that triple,
  total is at least 6+7+(3+1); otherwise use 7+7+(2+1).
* For six leaves at least two direct modes: the only repeated leaf gives
  independent directions, so factor ranks at least 7+7+2.
* For the remaining five/six-leaf cases, independently maximize the rank
  lower of each mode across all certified direct subcohorts of that mode,
  after weighting an included leaf by its actual allowable Strassen
  factor rank in that mode. The only required source data is the
  complete D1061 directness census up to size six.
* For seven distinct leaves, check all 73,629,072 choices. Any direct
  six-subcohort gives a lower span of six; likewise a direct five gives
  five. If those tests are insufficient, maximize independently on
  all direct proper subcohorts (never assume the whole seven is direct).
  Every choice gives sum at least 16.

The actual counts of weighted tests are 6,720 at five leaves, 65,808 at
six, and 73,629,072 at seven. No unresolved case. The census uses modular
directness only to certify exact rational directness; a modular failure
is conservatively not treated as an exact failure. This does not impose
a native ray constraint on later moves; within-leaf shortening is
impossible and any replacement at seven products remains an isotope of
Strassen (de Groote). Consequently all the rank-profile bounds remain
valid at the next state, proving the induction. An entire original
seven-term leaf may be refactored freely; that does not escape its support.

Census replay:
```
clang++ -O3 -std=c++20 scout_D1104_DPS48_seven_packet_census.cpp -o scout_D1104_DPS48_seven_packet_census.run
./scout_D1104_DPS48_seven_packet_census.run D1061-macro6.out D1104-strassen-small-types.txt
```
The pinned D1061 table may itself be regenerated with
`scout_D1059_DPS48_macro_two_direct.cpp` depth 6 on `D1048-planes.in`.
The small rank profiles come from D1100. Relevant prior references:
[Lovitz–Petrov, Theorem 2](https://doi.org/10.1017/fms.2023.20);
[Rupniewski, rank additivity for small tensors](https://doi.org/10.1016/j.laa.2024.06.016)
gives related rank equality, whereas the required fixed-block splitting
above is proved directly with the two-direction hypotheses.
