# Symmetry-Constrained Matrix Multiplication Lower Bounds and Exact Native-Field Spectra

Self-contained 100-file archive (`ultra-three-inner-symmetry/`) verifying:
- Single inner-index rotation forces naive product count `mnp` over every field, including border closure (`README.md`).
- Prime-power field dichotomy (`field-dichotomy.md`): exact exponent `3` (finite minimum `n^3`) in defining characteristic `p` vs `1/2 + omega_K(1, 1/2, 1)` in every other characteristic.
- Complete 100-entry manifest / 40 exact replays covering transitive orbits, rational valuations (`r * l^D >= mnp`), normal Sylow subgroups, unipotent transvections, signed `GL_n(F_q)` frame synchronizations (4n, 5n, 6n rates), poset incidence groups, and Borel triangular flags (`3n` square / `m+n+c` rectangular rates).

## Verify from an empty directory
```sh
bash verify_all.sh
```
Requires Python 3.10+ (standard library only, offline).
