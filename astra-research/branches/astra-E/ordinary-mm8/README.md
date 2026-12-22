# Published ordinary 8×8 matrix products: exact local replay

Scope: verifiable identities only. No search for new decompositions, no publication, and no assertion of a lower bound or global optimality over Z.

| Conventional input/output coordinates | Bilinear products | Addition/subtraction gates |
|---|---:|---:|
| Classical 8×8 | 512 | 448 |
| One integer Bodrato–Winograd layer, classical 4×4 leaves | 448 | 576 |
| Two integer Bodrato–Winograd layers, classical 2×2 leaves | 392 | 856 |
| Three Strassen layers | 343 | 1,674 |
| Three Bodrato–Winograd layers | 343 | 1,395 |
| Cenk–Hasan §4, full recursion | **343** | **1,314** |

All six displayed circuits are division-free with integer coefficients, and their flat tensors have coefficients in {-1,0,1}. Each has 262,144 exact coefficient comparisons (512 ones, the remainder zero), eight additional tests whose entries are noncommuting 2×2 integer matrices, and a rejected coefficient-sign mutant. In particular these are ordered bilinear identities, not formulas requiring the two input entries to commute. Counts do not include memory operations and are not timing measurements. For the four standard Winograd cutoff points, the abstract marginal multiplication-to-addition cost thresholds are 2, 5 and 11. The Cenk–Hasan full-depth schedule is 81 additions better than the same-rank ordinary Winograd schedule, a replay of a published technique, not a discovery of a better product count.

Sources:
* V. Strassen, [Gaussian elimination is not optimal](https://doi.org/10.1007/BF02165411), Numer. Math. 13 (1969), pp. 354–356: seven-product recursive identity.
* M. Bodrato, [A Strassen-like matrix multiplication suited for squaring and higher power computation](https://doi.org/10.1145/1837934.1837987) (2010), and [FLINT's formulation](https://flintlib.org/doc/algorithms/linear-algebra/strassen-winograd.html#the-formulas): the signed seven-product Winograd order used here.
* M. Cenk and M. A. Hasan, [On the arithmetic complexity of Strassen-like matrix multiplications](https://doi.org/10.1016/j.jsc.2016.07.004), JSC 80 (2017), 484–501. [Full primary copy](https://open.metu.edu.tr/bitstream/handle/11511/31534/index.pdf), §4 equations (12),(13),(15): separate compressed left/right component formation, 343 component products, delayed reconstruction. At size eight the two input transformations take 340 additions each, reconstruction 634, total 1,314.

## Dyadic comparison, not integer-coefficient input data

The published Dumas–Pernet–Sedoglavic 4×4 scheme ([paper](https://arxiv.org/abs/2506.13242), [author catalog](https://fmm.univ-lille.fr/4x4x4.html), [coefficient data](https://fmm.univ-lille.fr/4x4x4_LRP.mpl.bz2)) composes by ordinary block recursion with seven-product Strassen to give 336 products at size eight over rings with an inverse of 2. Source byte SHA-256: cdee0e01d6becca3033a62e081c3883f567d3960dd084b6f50b5223e4537046a. The input factor matrices in the author Maple LRP use column-major coordinates; its output map is row-major. The implementation converts both input legs and checks all coefficient equations; ignoring the coordinate conversion fails the replay.

For this **literal** composition all 336 individual rank-one term tensors are nonintegral, with least common denominator 8. The verifier establishes the integer identity for 8AB after clearing 8. Dividing the resulting 64 output coordinates by 8 is exact on integer inputs, but incurs an explicit exact division and does not yield a division-free integer-coefficient bilinear scheme or a formula valid over arbitrary rings. This observation does not rule out a different integer-coefficient 336-product formula.

## Replay

From this directory:
~~~sh
python3 verify_published_mm8.py --published-dyadic4 dps_4x4x4_LRP.mpl.bz2
python3 verify_cenk_hasan_mm8.py
~~~

Both scripts use only Python's standard library. The replay logs are published_mm8_replay.json (SHA-256 42fbca94fee386a73dead02815d58e1bdfaee92a9b028e35635b68935cc534d8) and cenk_hasan_exact_replay.json (SHA-256 c97e296dddfa26b63d4039eb29883b0f450599a1d192c0e067201094f7b9a493).
