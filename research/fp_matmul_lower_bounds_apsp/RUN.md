# Multiplication Lower Bounds for Rounded Arithmetic Circuits and Componentwise MatMul / Max-Plus Equivalence

This self-contained archive verifies two complementary results on componentwise floating-point matrix multiplication:
1. Rounded arithmetic circuit lower bounds (`ultra4-arithmetic-lower-bound/`): any fixed straight-line arithmetic circuit with dyadic constants (allowing nonlinear preprocessing, arbitrary FMA, fixed-size compensated arithmetic, and mixed nearest-even binary precisions) using fewer than mnp data-data multiplications has liminf worst local row/column-scaled error >= 1; any fixed finite adaptive portfolio of L such circuits is defeated on a common dyadic input with error > 1/(4 n L^2); exact block-local optimal count is sum R_dyadic; plus normal-range binary16 counterexamples for Winograd and all four Strassen phases and output addition trees.
2. Componentwise floating-point MatMul and exact max-plus / APSP equivalence (`ultra4-componentwise-equivalence/`): under compressed signed integer exponents, componentwise |A||B|-scaled matrix multiplication at any fixed tolerance 0 < eps <= 1/2 is randomized fine-grained equivalent (up to O(eps^-2 log(mp/rho)) calls) to exact integer max-plus matrix multiplication, with explicit finite-bit quantization, signed splitting, and prior-art screen (`PRIOR-ART.md`).

## Requirements
- Python 3.10+ (standard library only, no third-party packages, no network access)
- A C compiler (`cc`) supporting `_Float16` (used by `replay_native.py` inside `ultra4-arithmetic-lower-bound/`)

## Verify from an empty directory
```sh
bash verify_all.sh
```
