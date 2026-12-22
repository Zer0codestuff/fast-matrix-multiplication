# Exact rational two-parameter middle surface via eight rank-two strips

Fix the outer coordinates of the marked D948 palette at −1 and allow both middle coordinates x,y to vary. The profile of the D1069 core at the corresponding rational seed has, in each of two physical modes, four two-dimensional flag spaces. In mode 0 use column flags from core pairs (0,10), (1,8), (4,13), (7,11); in mode 1 use row flags from (2,6), (3,15), (5,9), (12,14), zero-based. Intersect each with its eight-dimensional residual mode support. Each intersection is exactly two-dimensional over Q(x,y), and four in each mode form a direct sum. This is certified by exact local rational row reduction in the pinned physical gauge, with pivot denominators regular at the seed.

This gives a 4×4 array of 2×2×8 tensor blocks. Assign the blocks with row+column odd to their rows, and the rest to their columns. There are four disjoint row strips and four disjoint column strips. After transposing the two small modes of the latter, each strip is 2×4×8. **All eight strips have multilinear rank exactly (2,2,2)** over Q(x,y), checked by exact rational elimination. In a projected concise 2×2×2 strip, choose an invertible first pencil slice and consider the characteristic polynomial of the relative second slice. The discriminant is nonzero, and its square class for the row strips equals
\[
  D_x=(-x)(1-x)(1-y)/4.
\]
For the column strips the square class is \(D_y=(-y)(1-x)(1-y)/4\). The replay verifies each ratio to these formulas is a rational-function square. Each strip thus decomposes into two summands over Q(x,y)(sqrt(D_x),sqrt(D_y)) using ordinary 2×2 pencil diagonalization. Exact support rank eight of the original residual gives its physical lift: each needed concise projection is invertible within that support. This construction checks the tensor strip-by-strip, not through guessed CP interpolation.

## A dominant rational surface

For x independent, write \(A=(-x)(1-x)\). Introduce \(r\) with \(y=xr^2\), so \(D_y/D_x=r^2\). The equation \(4q^2=A(1-xr^2)\) is a conic in \(r,q\). It has the rational point \(r_0=1/x,q_0=(1-x)/2\). Using a line of slope k through it gives
\[
  \Delta=\frac{-2A-8q_0k}{4k^2+Ax},\quad
  r=\frac1x+\Delta,\quad q=q_0+k\Delta,\quad y=xr^2.
\]
Thus both required roots are rational in the independently variable pair x,k, namely \(q,rq\). At x=−1,k=−1/2 the parameters give the seed and the derivative of y with respect to k is 16. The resulting 2D chart is dominant onto the marked middle pair and nonreciprocal off a proper locus. On the nonempty open where the pencil and projection denominators are defined, this yields exact rational MM4 formulas of ordinary length 48. It says nothing about integral length48 or lower product counts.

## Reproduction and limitations

Run `../../../.local/env/bin/python -B f472-replay/verify_F505_checkerboard_middle_surface.py 7 28`. Exact strip ranks, nonzero discriminants, and comparison of all eight square classes: JSON SHA-256 80823ef4ccd4bcc22009c821f2bb109f3ff577b6ecc788bb099093404cccd6e1. F490 independently replayed the full physical rational point x=−15,y=−289/240 in all 4096 slots and all 768 physical rank minors (artifact 95818089…). The proof here is exact tensor rank at most 16 for the completion, not a generic lower16 or generic assertion about rank-two physical profile. It is not yet a full six-coordinate family; the analogous moving outer flags are a distinct extension. No publication.
