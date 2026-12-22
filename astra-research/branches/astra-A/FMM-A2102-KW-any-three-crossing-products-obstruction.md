# A2102 — Every binary 152 scheme would need at least four genuine crossings of the KW A2031 packet partition

This is a nonlocal, fixed-chart boundary, not a 6³ rank lower bound.
Allow **arbitrary** replacement of the 153-product tape, including
changing every old term. The statement restricts only how many new terms
lie outside all 129 intrinsic product spaces of its packet partition.
No fixed supports, flips, coefficient-relations, or update model are
assumed for that replacement.

## Exact reduction

Work over F₂. A2052/A2053 proves three hypotheses for the pinned A2031
chart: each T_p has the exact rank r_p charged by the old tape;
A_p∩A_q=B_p∩B_q=C_p∩C_q=0 for distinct packets; and the full paired
envelopes, e.g. ⊕_p(B_p⊗C_p), are direct in all three modes. Write a
hypothetical replacement as internal packets T'_p with widths r'_p,
plus m genuinely crossing products. Let D_p=T_p−T'_p and D=Σ_p D_p.
Any replacement of width <153 satisfies

    Σ_p rank(D_p) ≥ Σ_p(r_p−r'_p) > m ≥ rank(D).

All intrinsic marginals of each D_p are in the corresponding marginal
of D: apply contractions supported on just the p-th direct paired
space and extend each functional to the ambient paired space. Also, the
intrinsic marginals of any two D_p still meet trivially in each mode.
At least two D_p are nonzero: otherwise the displayed strict inequality
is impossible. Thus finding a replacement with m≤3 requires a failure
of rank additivity **in actual marginal dimension at most three in
every mode, with pairwise separated spaces**; arbitrary cancellation
past rank or temporary poles in producing the replacement is immaterial.

- m=0,1: nonzero D_p occupy incompatible separated margins, so there
  cannot be two active packets in any mode of rank ≤1.
- m=2: with two active packets all intrinsic dimensions must be one.
  Strict improvement requires ≥3 rank-one packets, and at most three
  exist since F₂² has three nonzero lines. On each mode the three lines
  are the full projective line, with every relabeling induced by an
  invertible transformation. The normalized tensor is the sum of
  e1³,e2³,(e1+e2)³. The determinant of its two-dimensional matrix pencil
  is x²+xy+y², has no F₂ root and is nonsingular on each nonzero slice.
  A length-two concise tensor is diagonal and has a singular nonzero
  slice. Hence rank is three and this case is impossible.
- m=3 and all D_p rank one: shortening needs ≥4 active packets; thus all
  ambient intrinsic dimensions are exactly three, and rank(D)=3 makes
  D equivalent to Δ₃=Σ_i e_i⊗e_i⊗e_i. Every active line list is injective
  per mode. A2099 exhausts possible lengths 4,5,6,7: no such decomposition
  of Δ₃. Independent A2101 swaps the paired axes and uses a subset-sum
  multimap instead of echelon/kernel reconstruction, again no hit.
- m=3 and some D_p rank >1: every marginal dim of that packet is at
  most two (because another active packet exists), and at least two
  dimensions are two (one high dimension and two one-dimensional
  modes cannot be concise). There is at most one such packet: another
  would share a high-dimensional mode and force total dimension ≥4.
  Its shape, after mode permutation, is (2,2,d), d=1 or 2. The residual
  tensor D has shape (3,3,k), and any length-three representation has
  first and second factor lists bases. Normalize both and classify its
  last list as (1,1,1), (1,1,2), (1,2,3) or (1,2,4), according to span and
  equality. In each of A,B choose one of seven possible planes for the
  large packet; in C choose any line/plane. Remaining singleton factors
  are coordinate lists outside those spaces with no repetitions in any
  mode. There are at most four singleton packets, and in the length
  rank3 case d=1 at least two would be required. A2100 subtracts every
  candidate and checks exact marginal equalities + true F₂ ranks; no
  case with total packet rank ≥4. A2101 independently solves the two
  normal-contraction equations via bit sums before testing the C
  marginal and uses an independently generated exact 2³ ranks table;
  zero shortening coincidences. A neutral residual with one matrix-rank
  two packet and one singleton is retained by both, a positive control.

Thus any binary scheme with ≤152 products must contain ≥4 genuinely
crossing products relative to A2031. In particular any integral formula
with ≤152 products must have ≥4 crossings in its nonzero reduced binary
tape. The conclusion applies to reduced factors, not to an arbitrary
rational chart with denominators divisible by two.

## Reproduction (Mac, branch A)

- `clang++ -O3 -std=c++17 fmm_a2099_F2_diagonal_distinct_lines.cc -o FMM-A2099-F2-diagonal-distinct-lines.bin` then run it. It searches 29,400 / 52,920 / 35,280 / 5,040 labeled A/B line pairings and solves the exact affine systems in C.
- `python3 -Bu fmm_a2100_triple_crossing_classify.py` generates the 256 exact tiny ranks and checks all candidate complements in the normalized charts. The first pass has no unverified case or random component.
- `python3 -Bu fmm_a2101_crossings_independent.py` exercises a distinct projection/symbolic solver and separately reconfirms the Δ₃ exclusions. Its raw affine-solution counts differ from the A2099 count of consistent affine *spaces*: resulting line-injective solution counts coincide.

This scope is stronger than the A2061 one-native-plus shell in its
freedom of refactoring, but neither result implies the other. The next
construction question is whether a small circuit survives the first
possible crossing count, four, or whether physical packet marginal
relations rule it out without running more conventional flip walks.
