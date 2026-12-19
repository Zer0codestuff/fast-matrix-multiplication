# Deterministic Truly Subcubic Componentwise Matrix Multiplication

Self-contained archive (`ultra4-deterministic-componentwise/`) verifying the signed weighted all-target reduction and exact head-window numerical composition giving a deterministic `O~(n^2.99825)` algorithm (and conservative max-plus oracle `O~(n^2.99985)` bound) for `2^-p |A||B|`-scaled componentwise matrix multiplication under compressed `O(log n)`-bit exponents, building on Alman and Vassilevska Williams (arXiv:2610.06783v1).

## Verify from an empty directory
```sh
bash verify_all.sh
```
Requires Python 3.10+ (standard library only, offline).
