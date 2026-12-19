# Uniform full products from the one-defect double cohort

The masked lemma is in B-E35-ONE-DEFECT-DOUBLE-COHORT-BAND.md. These
are parameterized constructions of **full** matrix multiplication
tensors, with holes only in individual inner leaves. Denote the
proved one-/two-defect odd leaves by O1(d), O2(d), their source being
size 2d+1, the even size 2d square by E(d), and the final one-defect
k=5 E51 family by H5(d). Vertices and coefficient field as in E35.

## Family I: Winograd 71×77×77 at d=19

For d≥13 use widths (2d,2d−5), (2d,2d+1), (2d+1,2d), target
(4d−5,4d+1,4d+1). The seven Winograd products are:

1. O2(d), local (2d,2d,2d+1).
2. O1(d), local (2d,2d+1,2d+1).
3. O2(d), local (2d,2d+1,2d).
4. H5(d), local (2d−5,2d+1,2d+1).
5. E11 even five-cut leaf, E(d)−39d−11, local (2d−5,2d,2d).
6. O1(d) with a 1-column B tail hole and a 5-column C tail hole.
7. Same even five-cut leaf as product 5.

In product 6, the B form is B11−B12+B22: its last inner row
comes only from B22, in the shorter column block, hence misses the
shared last column. Its output scatters to C12,C21,C22: the long
last column only reaches C21, whose row block is shorter by five.
Consequently the E35 one-defect doubling applies to exactly those
two legs and saves 6d. The overall bound is

    (56 d^3 + 300 d^2 − 41 d − 180) / 3.

This follows from 2 O2 + 2 O1 + H5 + 2(E−39d−11) − 6d;
H5 = Rodd −2d²−47d−55. At d19, the formula gives 163,815;
the existing verified d19 stronger even leaf 22,082 trims both
copies by eight, yielding the explicit 163,799 instance.
The plain same-wrapper rank is 114 more; the wider profile
comparator is 163,840 (net 41).

## Family II: Strassen 72×89×87 at h=7

Let h≥5 and d=3h+1. Use widths (4h,6h+2), (6h+2,6h+3),
(6h+3,6h); target (10h+2,12h+5,12h+3).

1. O1(d) with 3-column B and (2h+2)-column C tail holes.
2. O2(d), local (6h+2,6h+2,6h+3).
3. 4 E(h)+11 O2(h), local (4h,6h+2,6h).
4. O1(d), local (6h+2,6h+3,6h+3).
5. 15 O2(h), local (4h,6h+3,6h).
6. Established primary even two-cut E(d)−16d−1,
   local (6h+2,6h+2,6h).
7. 15 O1(h), local (4h,6h+3,6h+3).

The standard first Strassen product combines diagonal blocks
(A11+A22)(B11+B22) and contributes only to C11 and C22.
The long inner coordinate exists in B22 only, missing the three
last columns. The long output column is routed exclusively to
C11, with the short 4h row block, missing 2h+2 outputs. The two
band widths satisfy the shared-coordinate compatibility.
The d(2h+5) saving is 6h²+17h+5.

Product 3 is the literal Hopcroft–Kerr 2×3×3/15 stencil with
widths (2h,2h)/(2h,2h,2h)/(2h+1,2h+1,2h), in a transposed
orientation if needed. Four terms need only the short third
extent 2h (the projected effective width is the minimum of the
largest widths supported on the two adjacent factors), and
eleven use width 2h+1. The source stencil is the exact HK
implementation constructed/section3/2x3x3-r15-hk71-d169dc7.json.
Products 5 and 7 are the uniform HK tensor product with O2/O1
respectively. Product 6 is the existing parametric primary cut.

Thus the full rational rank bound is

    408 h^3 + 1456 h^2 + 1309 h + 193.

At h7 it is 220,644, 418 fewer than the same all-full-leaf
wrapper and 402 fewer than the wider scoped measured cap96
comparator 221,046. No global optimum/exponent claim. This proof
uses only exact identities and geometry, not empirical extrapolation.
