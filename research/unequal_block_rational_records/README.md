# Verified unequal-block matrix multiplication

Two explicit rank bounds over the rationals improve the same pinned comparison:

| Shape | Explicit products | Strong comparison | Saved | Exact coefficient checks |
|---|---:|---:|---:|---:|
| ⟨13,20,28⟩ | **4,192** | 4,270 | 78 | 52,998,400 |
| ⟨8,29,29⟩ | **3,891** | 3,945 | 54 | 45,265,984 |

Both artifacts have zero violations and pass the repository's three independent
noncommuting-block tests. Live Lille displays 4,271 and 3,952, respectively.
The fixed strengthened comparison includes the pinned original source table,
the owner's 55 rational algorithms, eligible local explicit FMMQ1 headers,
Perminov's rational/integer snapshot, the Lille digest, and the original
even-LITA reference restrictions, closed under shape permutations,
coordinate cropping, axis splits, and Kronecker products up to cap64.
Both differences survive that stronger closure. Adding only these two
explicit certificates improves 15 shapes at cap64, including the two direct
ones; the 13 others are compositions, not independently generated tensors.
These comparisons do not prove a globally optimal rank or a new exponent.

## Explicit constructions

For a fixed outer decomposition on group grid (a,b,c), pad each physical
block at the bottom and right. In each outer term the formula evaluates
one ordinary inner product. Along a shared axis, retain only the min of
the two adjacent forms' largest active group lengths. This uses the output
form as well as the two input forms; coordinates outside it are unused. After
substituting an exact inner decomposition any padded coefficient is literally
omitted. The trilinear identity over rationals verifies all unpadded entries.
Unequal block substitution is prior art; the concrete bounds and evidence,
not the general idea, are the result here.

* **13×20×28:** outer rank-48 4×4×4 seed (local Astra F full-rank residual
  rational curve endpoint 0,0,0,1). The shared groups have sizes (3,4,3,3).
  Uniform row and column group sizes are 5 and 7. The exact support counts
  are 32 short inner products of size 5×3×7 (79 products each) and 16 long
  ones of size 5×4×7 (104 each), giving 4,192, not 48×104=4,992.
  [Lille short inner tensor](https://fmm.univ-lille.fr/3x5x7.html);
  [Lille long inner tensor](https://fmm.univ-lille.fr/4x5x7.html).
* **8×29×29:** ordinary Strassen with group lengths (4,4), (14,15), (14,15).
  Output clipping and inner-axis support give one 4×14×14, four
  4×14×15 up to permutation, and two 4×15×15 subproducts.
  The exact Orly inputs have ranks 521, 551 and 583: 521+4×551+2×583=3,891.
  [Pinned Orly rational leaves](https://github.com/avivorly/matmul-explicit-schemes/tree/5409bc96ac7af970e59cacd66c7bc1a17c6e843f/r13).

## Search and verification scope

* Composition testing: 416,489,216 five-box pinwheel costs on each of the
  two cap32 input tables, no improvement over slicing plus cropping and
  Kronecker closure. This says nothing about general box covers.
* Termwise two-level scan: 14 exact outer support profiles, 671,086,768 cost
  evaluations, 81 shapes with some cost-table improvement. Do not count
  the other 79 as independently verified rank improvements: not every
  cost-table leaf has been materialized in this branch.
* An arbitrary one-axis allocation can be optimized exactly for fixed other
  two group axes. For a prefix set S in the order of nondecreasing lengths,
  L(S) counts outer terms for which either neighboring support is entirely
  contained in S. The group last added to S activates L(S)−L(S−j) terms.
  The recurrence compares carrying over a shorter max width against adding
  width w and charging this activation count times the ordinary inner rank.
  axis_dp.cpp stores predecessors and independently evaluates every reported
  assignment from raw supports. This covers all positive assignments
  on a single varying axis, not simultaneous variation of all axes.
* Exact projective pair and single-locked-factor refactoring produced no
  savings on these two explicit constructions; see the graft JSON checks.
  This is not a global rank obstruction.

## Replay

This directory contains the two ragged Q gzip artifacts, the VERIFIED exact
checks, and CLOSURE_64.json. Run the repository's verify.cpp on either artifact.
outer_seeds.py, inputs.py, pinwheel.cpp, ragged.cpp, axis_dp.cpp, emit.py and
broader.py capture the bounded search and assembly; publiclille/ and
publicorly/ hold the source leaves. Input factors are parsed as numbers,
not executed as Maple. The scheme coefficients require rationals; no claim
about the same rank over the integers or about wall-clock performance.

Prior art: Benoit Chatain Lacelle, [A catalog of fast matrix multiplication
algorithms with frontier-closure search](https://arxiv.org/abs/2606.13408v2),
§§5.3–5.4; [live Lille comparison 13×20×28](https://fmm.univ-lille.fr/13x20x28.html);
[8×29×29](https://fmm.univ-lille.fr/8x29x29.html).
