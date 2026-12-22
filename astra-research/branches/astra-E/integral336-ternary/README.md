# An exact ternary 8×8/336 matrix multiplication formula

## Result and provenance

The fixed 336-product D1047 bilinear formula has an exact global physical rebase with every coefficient in {−1,0,+1}. All 336 products are nonzero. The rebase changes only the integer bases of the three physical 8-dimensional spaces; it preserves D1047's ordered atom list and multiplication count. The formula evaluates two 8×8 matrices over any associative ring in left-input/right-input order, without division or nonunit fixed scalars in the formulas. It is not a reduction of the 336-product rational or unrestricted-integer upper bound, or a proof that 336 products are necessary.

The factor tape is `8x8x8-r336-ZT-rebased.json.gz`, SHA-256 `d4c84e378be91941b439c4a2f03fb1c2e396326188dd8b309da57afb268c9e1a`. Its source is the already verified integral local D1047 tape, SHA-256 `9d885e9297938ebd085839a833f78a6b38bd0c1ec0976edb9d8e0a213ce6be70`. Both source and output use row-major A, B and ordinary output C (not its transpose).

## Explicit rebase and derivation

Write U,V,W for the cyclic trace factor matrices of one atom, where W is the transpose of the ordinary-output coefficient matrix. Using zero-based indices, let E_ij have its single 1 at (i,j). The three gauges are
```
G0 = I + E02 + E04 + E06 + E13 + E15 + E17
G1 = I + E20 + E30 + E42 - E50 - E60 - E71
G2 = I - E20 - E31 - E40 - E51 - E60 - E71 .
```
Each is a triangular integer unit. For G0 and G2 the off-diagonal part N squares to 0; for G1 it cubes to 0. Thus the inverses are I−N, I−N+N², and I−N, respectively. Rebase the cyclic factors to
```
(G0 U G1^-1, G1 V G2^-1, G2 W G0^-1).
```
This preserves the ordered matrix-multiplication tensor. One elementary check is to write a coefficient matrix as the entry pairing tr(UᵀA) and the target as tr(ABCᵀ); the three changes of variables telescope cyclically. The scalar identities are equalities in a polynomial tensor with *separately labelled left and right input coefficients*: the ensuing integer bilinear rule is valid even when the ring entries do not commute. The compact witness includes the inverses and the complete rebased factors, so neither the original source nor a basis-change implementation is needed to evaluate it. No term normalization is necessary.

The gauges were found by elementary integral row shears at a vertex and reciprocal inverse column shears on the adjacent cyclic leg. The search is heuristic, while the displayed certificate and the exact rebase identity are not.

## Exact checks and public comparison

* `verify_ternary.py` combines exact inverse verification with a sparse coefficient replay. There are 262,144 ordered Brent coefficients, all checked over integers with zero residual. The individual factor nonzero counts are 3,628 / 3,416 / 3,448. A separate dense D1172 replay independently checked all 64,512 gauge coefficients and all 262,144 coefficients of each of the source and output, zero.
* `python3 replay.py` is a standard-library checker: it verifies all ordered coefficients and eight independent dense tests over M₂(Z). `--source /path/to/D1047.json` additionally recomputes all 64,512 gauge coefficients from the exact pinned source. The checked receipt is `portable-replay.json`.
* The strongest publicly reproducible strict integer-ternary 8-cube witness found in this comparison was [Perminov's 343-product tape](https://github.com/dronperminov/FastMatrixMultiplication/blob/8e63d7055ba069f383fd67d16b3e4ac46bfc4828/schemes/results/ZT/8x8x8_m343_ZT.json). The current checked public repository HEAD is 8e63d7055ba069f383fd67d16b3e4ac46bfc4828, dated 2026-12-20 in that repository; its relevant tree inventory is `public-perminov-8cube-paths.txt`. The pinned 343 file is strictly ternary, non-modular, and independently replayed at all 262,144 coefficients with zero residual. This is a verified 7-product improvement on that public strict-ternary baseline, not a proof of absolute priority across all sources.
* [The Lille 336-entry](https://fmm.univ-lille.fr/8x8x8.html) explicitly uses the ordinary Kronecker product of rank 7 with its [4×4 rank-48 tape](https://fmm.univ-lille.fr/4x4x4.html), whose catalogue distinguishes the prior complex and rational forms. The [Dumas–Pernet–Sedoglavic–Stapleton–Tichavský rational variant](https://arxiv.org/html/2609.12027v2) specifies rings with an inverse of 2. That public unrestricted/rational 336 does not establish a strict integer-ternary witness. Keep modular ternary coefficients (operations in F₃) distinct from signed integer coefficients evaluated over arbitrary rings.

## Arithmetic and optional alternate tape

The same rebased 336 terms have a verified circuit with 2,747 additions and subtractions: 776 / 847 / 1,124. The circuit uses only actual signed gates and needs no final scalar negations outside its count. The prior D1047 circuit had 2,868. The public 343-product Cenk–Hasan comparison, independently reproduced earlier, has 1,314 adds/subs, so this is not an improvement in additions over that algorithm or a claim about hardware speed.

A separate optional tape `8x8x8-r336-ZT-local-polish.json.gz` keeps the same global physical gauge and chooses per-slot inner Strassen rebases only when they remain strictly ternary. It has 10,062 nonzeros (versus 10,492) and a 2,732-add/sub executable. Its coefficients are independently replayed; it is not the unchanged-atom rebase, which is the main certificate. `python3 replay_schedules.py` checks all real gate operations and reconstructs every factor of both executables up to compensating signs.

Kronecker powers of the ternary witness remain ternary. They give a (336^k)-product upper bound for size (8^k), not an unrestricted new exponent or a claim that the strongest scaled algorithms are beaten.

## Scoped negative controls

The early rank-one box sieve is a finite reduction for all compatible physical rebases. A rank-one matrix U=u vᵀ with primitive integer u,v and unit content must keep each of its two physical vectors ternary after an integral unimodular rebase. Each of the six incident leg dictionaries contains eight independent vectors. Prescribing their evaluations to be −1,0,+1 gives at most (3^8) possible rows or dual columns per dictionary, without an entry-size ansatz. Exact saturated primitive and mod-2 span filters then prove that no solution can keep every row of G0 in support at most 2 regardless of G1 inverse, nor every row in support at most 3 while every column of G1 inverse has support at most 6. This excludes many narrow/block-preserving attempts but is not an obstruction to dense integral rebases; the witness above realizes support 4 in G0. See `gauge_complete.py`, `biclique_rank.py` and `support-scope.json`.
