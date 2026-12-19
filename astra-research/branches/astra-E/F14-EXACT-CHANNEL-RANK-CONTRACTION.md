# Rank compression inside unequal shared-factor grouping

Let a group of outer slots have proportional local first input
matrices. Normalize to the same padded first matrix A and absorb
each scalar into its scatter. The i-th effective second-input
column is a vector-valued linear map B_i: V → Q^b; its output
column is scattered by C_i: Q^a → W. Their total contribution is
    sum_i C_i A B_i.
Include all ragged zero extensions in these B_i and C_i maps.

Flatten the channel contraction
    H = sum_i B_i ⊗ C_i
across Hom(V,Q^b) and Hom(Q^a,W). Any exact rank factorization of H
into r rank-one map dyads gives the same contribution for every A
by bilinearity of (B,C) ↦ C A B. Consequently the wider inner
multiplication needs only r columns (and the corresponding linear
output scatter), not the raw stack width. Rank(B map list) and
rank(C map list) are both sufficient upper bounds; the exact paired
rank can be strictly lower than either separately. Over Q this is
ordinary exact rank factorization. Over Z an integer map tensor
admits rank-r integer factorization via a basis of its image lattice,
but the resulting wider matrix multiplication must also be over Z
before claiming an integer final algorithm.

At floor/ceil widths, all ordinary local column positions have the
same inner factor projection model. Their physical variable/scatter
indices lie in disjoint position classes, so their contraction ranks
can be computed independently and summed. Handle the possibly
short final position under its own exact row/inner/column support
masks. This preserves existing support clipping and can find strict
additional savings. For arbitrary width vectors one can use the
same reasoning on every interval between adjacent c-axis widths.
The ordinary column-stacking fallback is recovered if all channel
dyads are independent.

Cap64 trial, only 13,360 candidate plans from our previously recorded
ragged winner rows, using the same leaf price table as those rows:
- F13 second-input map rank alone: 551 distinct shape refinements,
  938 leaf-slot reductions.
- F14 paired B/C channel rank: 783 shape refinements, 1,337
  leaf-slot reductions.
These count within that staged menu; not a claim that every
refinement survives a broader closure or is a first-time method.

Concrete independent exact compression: Perminov public strict
2×3×7/r35 source 129ebee, outer slots (3,18), target (32,48,58).
That grouped leaf wants 18 output channels but one high position
is linearly dependent after physical projection. F15 computes its
actual B and C maps over Q and certifies the physical factored
contraction; 17 channels remain. This replaces an exact
16×16×18 leaf of rank 2,594 by 16×16×17 of rank 2,385, saving 209.
F21 uses all the same independently validated component prices
as the original uncompressed 41,469 plan, and exports **41,260**
physical rational terms. All 7,936,671,744 exact Brent coefficients
plus 3 block trials passed, zero. SHA
738f006cdc7e0d8bcf287e2988e1d0363f050c974f228d3721bd780f496838a0.
Standalone exact proofs of three tight leaves are in F21-INNER-EXACT.log.
The conservative alternative F17 (simpler fallback leaves) is
41,453 and likewise fully verified.

See F14-TWO-SIDED-COMPRESSED-STACKED-TAILS-cap64.json,
F15-CHANNEL-FACTORIZATION-32x48x58.json,
F21-32x48x58-full-exact.log, and the archive/certificate in this branch.
No claimed novelty for linear rank factorization itself or exponent.
