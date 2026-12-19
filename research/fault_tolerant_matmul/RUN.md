# Fault-Tolerant Matrix Multiplication: Ternary <7,7,9>:313, Untiled Strassen Rigidity, and Universal Ring Bounds

Self-contained archive (`ultra1-fault-correction/`) covering four exact fault-tolerance packages:
1. One-fault-tolerant ternary <7,7,9>:313 (`release_candidate/`): 338 clean / 359 worst-case products over every associative ring, plus universal `O(f log(2 + D/f))` all-ring checks and multi-fault adaptive trees.
2. Tiled vs untiled recursive Strassen separation (`joint-strassen/`): full-support rank-n detector rigidity over every field and adaptive 1-fault barrier `n + max(2, ceil(3n/(368 log2 n)))` (and `n + ceil(3n/(32 sqrt(log2 n)))` if clean-optimal; exact 4 at `n=2`) for untiled recursive Strassen (`UNTILED-RIGIDITY.md`).
3. Unrestricted fault-resilient matrix multiplication (`unrestricted/`): exact `a + b + 2f - 1` matrix-vector count over large fields (possible over F_q iff `q + 1 >= a + b + 2f - 1`), and F_2 dot-product separation (`2n + 1` adaptive vs `2n + Omega(log n)` fixed).
4. Fixed fault protection for dot products over arbitrary rings (`universal-dot/`): signed Boolean-cube construction achieving `2n + O(n log(f+1)/sqrt(log n) + f sqrt(n))` with no division or field-size requirement, and F_2 lower bound `N >= 2n + sqrt(N/6)`.

## Verify from an empty directory
```sh
bash verify_all.sh
```
Requires Python 3.10+ (standard library only, offline).
