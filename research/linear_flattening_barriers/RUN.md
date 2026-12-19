# Universal Rectangular Linear-Flattening Barrier and Fixed-Slice Border-Rank Separations

Self-contained archive covering four complementary tensor border-rank / linear-flattening barrier packages:
1. Universal linear-flattening potency ceiling for arbitrary rectangular formats (`ultra-six-rectangular-potency/`): `Pi(a,b,c) <= min(ab, 2abc/(ab+c))` for `a <= b <= c`, sharp at `Pi(a,n,n) = 2an/(a+1)` for odd `a = 2e-1` (`3n/2`, `5n/3`).
2. Fixed five-slice separation from all linear flattenings (`ultra-six-five-cactus/`): `5 x N x N` tensors with cactus rank `N` (every linear flattening certifies `<= N`) and geometric border rank `>= N + (1/32 - o(1))N`, plus proof that cactus variety equals secant variety for `<= 3` slices.
3. Growing one-mode Koszul gap (`ultra-six-koszul-gap/`): explicit integer `3 x n x n` family with border rank `>= floor(11n/8)` vs Koszul bound `5n/4` (`>= floor(n/8)` gap for `4|n >= 16`).
4. Polynomial-bit growing Koszul gap (`ultra-six-short-border/`): deterministic poly-time, poly-bit integer `3 x N x N` family with border rank `>= 7N/6 + Omega(sqrt(log N / log log N))` vs exact one-mode Koszul ceiling `7N/6`.

## Verify from an empty directory
```sh
bash verify_all.sh
```
Requires Python 3.10+ (standard library only, offline).
