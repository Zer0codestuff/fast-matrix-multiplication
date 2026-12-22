# Square ordinary integer matrix multiplication: matched audit

We compare **ordinary ordered bilinear tapes with integer coefficients**, valid without division over any associative ring. This deliberately does not include unrestricted scalar algorithms exploiting commutativity, or formulas over Q. The construction is an instantiation of the prior D1069 48-call identity, not a new dilation principle.

| Side | D1069 exact products | Public integral control | Improvement | Exact ordered coefficients checked per tape |
|---|---:|---:|---:|---:|
| 12 | 1,104 | **1,068** | −36 | 2,985,984 |
| 16 | **2,352** | 2,401 | 49 | 16,777,216 |
| 20 | **4,464** | 4,551 | 87 | 64,000,000 |
| 24 | **7,344** | 7,476 | **132** | **191,102,976** |

### Matched controls and scope

The published direct controls for 12 and 16 are [Perminov 12³/1,068](https://github.com/dronperminov/FastMatrixMultiplication/blob/master/schemes/results/ZT/12x12x12_m1068_ZT.json) and [Perminov 16³/2,401](https://github.com/dronperminov/FastMatrixMultiplication/blob/master/schemes/results/ZT/16x16x16_m2401_ZT.json). The 24 control is seven copies of the 1,068 tape inside exact Strassen. For 20, the strongest ordinary-catalogue comparator is the published construction using [Pan paired aggregation](https://arxiv.org/abs/1412.1145): (651+3(10^3+3·10^2)=4,551). In detail, we substitute three pairs among the seven ordered Strassen subproducts with the Pan correction identity and use 7×93 for the last subproduct. No divisors, commutative flips, or equal-input assumptions enter. The often convenient 49×93 ordinary product gives **4,557**, not 4,551. The 4,551 tape itself was generated and independently replayed on all 64,000,000 coefficients, not merely taken as metadata.

The ordinary rank comparison is a fixed point of the frozen public noncommutative integer catalogue plus classical leaves, all axis permutations, zero padding, sums and ordinary tensor products. Caps 24, 28, 32, and 36 all give the same four controls. A second check covers 28 explicitly replayed small integral outers: all positive coordinate widths for max side ≤3, and all two-level widths (including uniform widths) for max side 4, on the ordinary cap-36 prices. Counts are 754,266 / 4,654,870 / 18,551,622 / 57,352,386 matched plans; none lowered the four controls. This does not exhaust arbitrary bases, all recursive adaptive compositions, or all possible integer formulas.

On the owner palette 16 is already implied by the previously checked 8³/336 and 7-product doubling, and 20 was already replayed in the preceding rectangular task. The new checkpoint is the physical 24³ witness and matched 7,476 control, not a claim that the multiplication 48×153 is a new idea. The published integer [6³/153 leaf](https://github.com/dronperminov/FastMatrixMultiplication/blob/master/schemes/results/naive_addition_reduced_ZT/6x6x6_m153_c2171_ZT.json) itself was independently replayed at 46,656 coefficients before dilation.

### Recent published Q and commutative alternatives

We inspected the primary full coefficient data for [Orly 12³/1,038](https://github.com/avivorly/matmul-explicit-schemes/blob/5409bc96ac7af970e59cacd66c7bc1a17c6e843f/r18/12x12x12-r1038.json) and Khoruzhii’s [16³/2,228](https://github.com/khoruzhii/lita/blob/1486ce42b393f689f509ecd79717f8bc98a9d57b/schemes/16x16x16_r2228.npz), [20³/3,984](https://github.com/khoruzhii/lita/blob/1486ce42b393f689f509ecd79717f8bc98a9d57b/schemes/20x20x20_r3984.npz), [24³/6,476](https://github.com/khoruzhii/lita/blob/1486ce42b393f689f509ecd79717f8bc98a9d57b/schemes/24x24x24_r6476.npz). The counts of genuinely nonintegral individual summands are **960, 1,002, 1,530 and 2,170**. This follows by reducing each leg to a primitive integer direction times a rational content: the gcd content of the outer product is the product of those three rational numbers, so individual contents with a denominator cannot be removed by balancing the three factors. It says nothing about a new integral refactor. The earlier smaller Q files on the Lille pages were checked separately as well. See `recent-public-rational-scope.json` and `rational-scope.json`.

If arbitrary commutative scalar multiplication is permitted, division-free Winograd pairwise aggregation already gives e.g. 1,008 at 12, 2,304 at 16, 4,400 at 20, or 7×1,008=7,056 at 24. It uses same-side multiplication, not one left-input linear form times one right-input linear form, and needs commutation for the mixed factors. These examples explain why the bilinear convention is essential; they are not asserted to be commutative optima. See [Rosowski, Fast Commutative Matrix Algorithm](https://arxiv.org/abs/1904.07683) for the distinction and other exact algorithms.

### Addition costs and complete replay

For the strongest new rectangle-to-square instance (24), the same two-stage coefficient-ratio CSE compiler gives:
- D1069: 7,344 products + **57,934** binary add/sub (15,708 / 17,778 / 24,448).
- Matched baseline: 7,476 products + **44,818** binary add/sub (12,623 / 11,482 / 20,713).

The 132 products are saved at the cost of 13,116 additions in these measured circuits. Break-even in a uniform weighted operation count is 13,116/132 ≈99.36 additions per product. This is not a guaranteed best circuit, count on a commutative-specialized implementation, or measured runtime. `square24-executable-*.json.gz` has only actual add/sub gates and ordered products. The compiler expands the three emitted DAGs, verifies equality of every factor to the corresponding fixed archived tape up to compensating signs, then checks four dense noncommutative M₂(Z) fixtures for each. The baseline and candidate also have same-method literal two-stage/no-CSE ledgers in `square24-layered-add-count.json`; the flat literal counts in the independent replay are not optimized schedules.

The independent C++ verifier checks every ordered elementary coefficient, using one A-coordinate slice at a time (only 2.65 MB coefficient accumulator for 24). A checked term-content bound guarantees exact int64 accumulation. The archive-only replay uses these files directly, separately from all generation and compilation. To reproduce it:

```sh
c++ -O3 -std=c++20 check.cpp -o check.run
python3 replay.py
```

- D1069 24³/7,344 certificate SHA-256 `b97e50750624b697fc978cb5a528fd899bae6e87bc9de38e78af3be11cfcc7d5`.
- Matched 24³/7,476 control SHA-256 `eea17e526f95ca1835f2261eaf81374e42e9a99b4236e577e55bfd32f45c8a8e`.
- Independent 8-tape replay `independent-square-replay.json` SHA-256 `094468e8ae44ba2fb5f74c8f25e6238add60bbd33268bb5f01dc1f9fa14137cc`.
- Matched search `square-comparison.json` SHA-256 `63ba1f14a2ee23209dd5f1b369f38a7e5eb0c1bad40d08ac2fed3da4eb22601d`.
