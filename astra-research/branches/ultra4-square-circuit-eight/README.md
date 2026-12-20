# Direct ordinary 8×8 rank search, private Mac checkpoint

No new ordinary product-count record was obtained this round. The
ordinary benchmarks remain 336/Q and 343/Z; the 329/Q fine-47 lift and
the direct 335/Q target remain open. Relevant owner and imported
progress was read without changes. All artifacts stay on the
MacBook; no publication, push or Flywheel operation occurred.

## Two direct routes

- [Coarse-cube coherence](CUBE-COHERENCE.md) proves the exact
  4,096-pattern full unweighted split-cube classification and a
  weighted near/full coherence theorem, with all 45 rank-seven
  schemes explicitly replayed. It also builds the complete rational
  41-of-48 physical port atlas for three fine stocks and shows why
  its 64-element transport group cannot glue a 335-product cube.
  Actual incomplete ports outside that atlas remain open.
- No literal seven-, eight-, or nine-product replacement across
  the three pinned fine stocks reduces rank, with all potential
  replacement tensors arbitrary over Q. Pinned DPS also has no
  literal ten-to-nine replacement. These are within one fine
  copy, not a result about all cross-leaf subsets of 336. The
  stock pair spaces are each rank-one rigid by the independent
  wedge certificates in the earlier punctured/dyad checkpoints.
  Therefore a packet with a marginal of r or r−1 is already
  rank r by flattening or by the hyperplane slice obstruction.

The packed exact F3 traversal and its second prime cover 220,887,216
nominal seven-label subsets, 1,132,046,982 eight-label subsets, and
5,031,319,920 nine-label subsets across these three formulas.
An already forbidden modular marginal prunes all its supersets
in the fixed cardinality pass. No seven-label set remained.
For eight, 84 low-marginal packets all have explicit modular
commutator lower bounds eight. For nine, of 4,656 low-marginal
packets, 4,608 have explicit commutator lower bounds nine.
The remaining 48 have concise dimensions 6×7×7, exact normal
rank six and collective kernel span U of dimension four.
The determinant and adjugate coefficient witnesses use exact
Cauchy–Binet expansion; no sampled determinant zero is treated
as identity.

If one of these singular packets had rank ≤8, its outside
arrays have rank seven. At a generic slice, its one-dimensional
right kernel maps under the invertible diagonal encoder times
the outside embedding onto the entire one-dimensional left
coefficient kernel. Group proportional decoder forms. The
distinct reciprocal linear forms are independent after clearing
denominators and restricting to one hyperplane at a time.
It follows that the image of U in the encoder coordinates is
the direct sum of the active projected kernel lines. The
restriction to U would then use four terms, one per active group.
Both the decoder and restricted outside marginals are four,
so a generic covector in the remaining leg would give a rank-four
slice of that restriction. But its exact normal rank is three:
the remaining slice space has three coordinates, and all 4×4
minors vanish on the degree-four interpolation grid. This
checks 90,000 integer determinants across 48 packets and
exhibits a rank-three slice in each. See `nine-normal-cert.log`.

The pinned ten-set pass covers all 6,540,715,896 nominal subsets.
It retained 67,784; exact commutators certify 67,688. The final
96 are transported to six exact representatives by 32 common
physical factor permutations with checked scalar weights. Each
representative has a projected Koszul bound of ten, so none
can save a product. The commutator/Koszul arithmetic reduces
any fourth coefficient factor separately before using int64;
early overflow outputs were discarded and replayed.

Unrestricted numerical 47-product variable projection (28
starts) and free-decoder anchored quotient search (144 starts)
found no candidate near exact reconstruction. The numerical
small disjoint-split seven-product search approached degenerating
residuals but gave no exact solution; the independent exact
lower bound in the cube note supersedes it. The search
objectives are not rank claims.

## Replay

The Mac branch was run with the existing NumPy/SciPy and SymPy
environments, with no installation or owner edits. Build with
`clang++ -O3 -std=c++20`. Run the following in this directory.

```sh
python3 -B fine_packet_bank.py > fine-packet-bank.in
clang++ -O3 -std=c++20 fine_packet_bank.cpp -o fine-packet-bank.run
for n in 7 8 9; do
  ./fine-packet-bank.run "$n" < fine-packet-bank.in > "fine-packet-${n}.txt"
done
python3 -B packet_exact_tests.py fine-packet-8.txt
python3 -B packet_exact_tests.py fine-packet-9.txt
python3 -B singular_nine.py
python3 -B nine_normal_cert.py
./fine-packet-bank.run 10 0 < fine-packet-bank.in > fine-packet-10-pinned.txt
clang++ -O3 -std=c++20 fast_commutator.cpp -o fast-commutator.run
./fast-commutator.run weighted-packet-bank.in fine-packet-10-pinned.txt > fine-packet-10-commutator.txt
python3 -B packet_orbits.py
export PYTHONPATH="$PWD/../ultra4-square-punctured"
python3 -B ten_koszul.py
python3 -B split_cube_cert.py
python3 -B standardize_palettes.py
python3 -B physical_palettes_41.py
python3 -B palette_face_holonomy.py
shasum -a 256 -c SHA256SUMS
```

The current reproducible rational/integer comparator audit is
`../ultra4-square-interpolation/ORDINARY8-AUDIT.md`. These branch
findings are insufficient on their own for a historical rank claim.
