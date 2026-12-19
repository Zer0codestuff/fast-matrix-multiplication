# Signed-Gram Roundoff Bounds for Strassen and Ternary <7,7,9>:313

This self-contained archive verifies:
1. Stationary unmodified Strassen max-norm forward-error growth base < 9.656855 (exact optimum 4 + 4*sqrt(2) in the diagonal-Gram family, down from the classical 12) and stationary ternary <7,7,9>:313 < 1157.991 (`ultra4-signed-roundoff/`).
2. Two-state switched Strassen (zero added arithmetic) max-norm forward-error growth base < 7.769777 at mask 13 and < 7.779320 at mask 19 using signed triangles, plus 63-state ternary 313 < 630.940857 (`ultra4-switched-roundoff/`).
3. Optimized diagonal majorizers for two-state switched Strassen mask 19: < 7.506884 (depth 4, pure Python exact fraction-free elimination), < 7.480823 (depth 4 balanced, 128 exact 128-bit residual PSD checks, binary16 higher-order base < 7.52), < 7.463644 (depth 5, 256 exact 128-bit residual PSD checks), and exact SDP dual lower bound > 7.437360 for the depth-4 class (`ultra4-synth-switch/`).

## Requirements
- Python 3.10+ (standard library only, no third-party packages, no network access)
- A C++17 compiler (`c++`) with `__int128_t` support (only for the fast 128-bit residual PSD checker `residual_pd.cpp`)

## Verify from an empty directory
```sh
bash verify_all.sh
```
