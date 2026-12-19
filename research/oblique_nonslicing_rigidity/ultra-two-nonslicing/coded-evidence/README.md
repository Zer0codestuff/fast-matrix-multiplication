# Row-dependent parity decoding for exact ordinary matrix multiplication

| Target (up to permutation) | Explicit rank | Fixed local comparison | Gain | Complete tensor checks |
|---|---:|---:|---:|---:|
| 3×8×9 | **160** | 162 (Perminov Q, Lille digest, and matched cap96 closure) | 2 | 46,656; two independent verifiers |
| 28×42×58 | **30,831** | 32,146 (stronger local cap96 header/table comparison) | 1,315 | 4,652,331,264; exact repository C++ verifier |

Each witness also passed three ordered noncommuting-block tests. These are
exact upper bounds over the rationals. No claim of global priority,
optimality, improved asymptotic exponent, lower floating-point error, or
improvement in wall-clock time. Neither witness lowers the 7×7×9 cost 313.
The large comparison is intentionally scoped: the earlier table before
additional local headers was 32,814; adding all headers reduced it to 32,146.
The latter exploratory table may include false positives, so its possible
extra improvements cannot establish a full catalogue genealogy. The
explicit 30,831 count is unconditional on either comparison.

## Why the scheme works

Split the right input into k equal column blocks B0,…,B(k−1). Encode them
as the k original blocks plus a parity block P=B0+…+B(k−1). Split rows of
the left input into k+1 sectors, of sizes h0,…,hk summing to M. For each
j<k compute A[all rows except sector j] Bj, and for j=k compute
A[all rows except sector k] P. Every row receives exactly k of k+1 symbols.
If it missed P, all outputs are already there. If it missed Bj, subtract
the other k−1 outputs from the parity product. This is exact over every
associative ring, including noncommuting blocks: multiplication is never
reordered and the coding coefficients are only 0,1,−1. Individual inner
schemes can impose stricter field requirements, as they do here. Therefore

    R(M,s,kr) ≤ Σ_{j=0}^k R(M−h_j,s,r).

The output decoder is row-dependent and generally is **not** a single
left/right sandwich map for each call. There is no contradiction with the
oblique sandwich-model obstruction in the parent directory. No coding
redundancy in scalar volume is required: the subcall volumes sum to Mskr.
This observation is not claimed to be the first application of linear
coding or parity to distributed matrix multiplication.

* **3×8×9:** work in orientation (8,3,9), k=3, h_j=2. Four copies of the
  pinned Smirnov (6,3,3) rank-40 seed give exactly 160 products. The final
  denominator is 64. `independent_160.py` verifies all coefficients over
  `Fraction`, independently of the C++ checker. All three pair-factor
  flattenings have rank 160 modulo 101, so no single factor-pair relation
  deletes a product in this fixed file; this is not a tensor-rank lower bound.
* **28×42×58:** use orientation (42,28,58), k=2, all three h_j=14. Three
  (28,28,29) rank-10,277 calls give 30,831, using the existing exact Q seed
  in the owner's `schemes/`. The large factor file is under 5 MB compressed.
  The 8×3×9 and 42×28×58 output conventions are FMMQ1 trace order.

### General rational uniform-block rule

More than one parity is possible over Q (or a field with enough distinct
symbols). For any positive loads x_j≤M such that Σ_j x_j=kM, lay out the
M row indices cyclically k times and assign x_j successive entries to call
j. No call sees the same row twice; every physical row participates in k
different calls. Encode B0,…,B(k−1) by the rows of an L×k Vandermonde
matrix at L distinct nodes, where L is the number of calls. On each row
invert its k×k minor. Thus R(M,s,kr)≤Σ_j R(x_j,s,r). The cost is minimized
by unbounded integer knapsack with total weight kM and x≤M. The parity-only
case above needs no division and suffices for both explicit improvements.
`../coded.cpp` explores the fixed catalogue closure; its thousands of
improved **price rows are not thousands of independently verified tensors**.

### Offline reproduction

From the lane directory `ultra-two-nonslicing/` (all paths are relative):

```
python3 -B coded-evidence/emit_parity.py ../astra-E/3x3x6_m40_Q_F135-Smirnov40.txt.gz /tmp/8x3x9_m160_Q.txt.gz 2 3 3 3
python3 -B coded-evidence/emit_three.py ../../../schemes/28x28x29_m10277_Q.txt.gz /tmp/42x28x58_m30831_Q.txt.gz 28 28 29
c++ -O3 -std=c++17 -Wall -Wextra -Werror ../../../verify.cpp -lz -o /tmp/fmm-check
/tmp/fmm-check /tmp/8x3x9_m160_Q.txt.gz /tmp/42x28x58_m30831_Q.txt.gz
python3 -B coded-evidence/independent_160.py
```

Uncompressed SHA-256: `20e4bb219ca0ed6a3ae15f21dd9fa87ed924565b67e281b324d92e882a1904e5`
(small), `68004f66e4e7f3ebc3ca669a214abc6961b770f417035ae6456c2ecbbf945962`
(large). A **different**, larger-coefficient 1,929-product candidate is
intentionally not included in the certified results: the C++ verifier
cannot accept its oversized integers. A header or numerical spot check
does not substitute for that missing full audit.

### Additional certified compositions

`single_verified_leaf_portfolio.csv` deliberately restricts results to
repeating one of the owner's 55 already checked schemes or the separately
rechecked Smirnov-40 seed. Of 6,383 admissible repeated-leaf constructions
up to side 96, **58 distinct targets** improve their stated local comparison;
46 use single-parity decoding and 12 use rational Vandermonde decoding.
Twenty-two distinct source files participate. `verify_portfolio.py` checks
all source hashes against the exact verification receipts and verifies
13,632 scalar row-decoder identities with rational arithmetic. The bound
uses no estimated or filename-only rank as a component. The largest saving
in this strictly defined portfolio is (26,45,78), from 43,528 to **42,125**:
five rank-8,425 (27,26,26) calls at three data symbols, with interpolation.
These 58 are **verified compositions**, not 58 independently expanded
end-to-end factor audits. Only the two output factors above received the
latter check here. No square format in this portfolio beats the comparison.

The 160 tensor's denominator 64 also makes it exact over every field of
odd characteristic and associative algebras over such fields; nothing is
inferred for characteristic two. The 30,831 tensor's common denominator
is 2¹⁰·3⁶·5·11². The mathematical distinction between exact sandwich
maps, their limits, and full output decoding is proved in
[SANDWICH-BORDER.md](SANDWICH-BORDER.md).

### Why pair-dependency compression cannot cross these coded calls

For the incidence construction with exactly k arrivals per row, the full
external output decoder is a *linear isomorphism*: it is block diagonal
by physical row, with the invertible local k-by-k decoder (and identity
on the within-block coordinate). Thus the output-factor spaces belonging
to distinct calls form a direct sum. Consequently the paired A–output and
B–output ambient coefficient spaces are direct across calls as well.
For the A–B pair, fix a physical left-row coordinate. Calls containing it
use k linearly independent encoded right symbols; their B coefficient
spaces are therefore direct. The internal-index input coordinates just
tensor these spaces with full vector spaces. Direct sum over all physical
rows proves the A–B ambient pair spaces are also direct. It follows that
in any of the three modes the pair-factor column rank of the assembled
scheme is the *sum* of those ranks for its leaves. No cross-call dependency
in a single factor pair can be used to delete a multiplication, even after
changing internal leaf bases or identities. This does not exclude coupled
refactorings outside these ambient call spaces, and is not an optimum
claim for the resulting tensor.
