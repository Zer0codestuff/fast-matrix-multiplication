# Off-Target Coefficient Leakage and Mixed-Precision / Structural-Zero Rounding Dichotomies

Self-contained archive covering four companion results on floating-point matrix multiplication obstructions:
1. Quantitative off-target coefficient leakage (`ultra4-leakage/`): `L_1 + L_2 + L_3 >= (10/3)(N - r)` for any rank-r bilinear algorithm on `m x n x p` (`N = mnp`), refining Webb Miller (1975).
2. Deterministic rounded zero-preservation barrier (`ultra4-deterministic-zero/`): fixed-radix/precision rounded scalar products force `r >= mnp` for universal structural-zero preservation.
3. Arbitrary mixed-precision / mixed-radix dichotomy (`ultra4-mixed-accuracy/`): Cesaro logarithmic averaging extends the barrier to arbitrary mixed radices and precisions, with `Omega(u^-2)` amplification (`> 4.65e7` in binary16) and a 2,520-pair universal binary16 failure suite (404,600 exact scalar rounds).
4. Full rounded linear encoder/decoder local-accuracy barrier (`ultra4-local-accuracy/`): outputs with `< n` doubly-pure products suffer `>= 100%` row/column-scaled error, with 191 native binary16/binary32 hardware replays.

## Verify from an empty directory
```sh
bash verify_all.sh
```
Requires Python 3.10+ (standard library only, offline) and a C compiler (`cc`) supporting `_Float16` for native binary16/32 checks.
