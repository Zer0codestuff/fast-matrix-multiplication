# No rank drop by two consecutive complete same-factor rebases of A255

**Claim.** Take the exact ternary rank-313 A255 scheme. In one mode, simultaneously apply arbitrary product-preserving rational basis changes inside all classes of proportional factors. Recompute the classes, then do the same in a second mode. No pair-factor projection of the resulting scheme has column rank below 313 over Q. In particular no elimination of one product via a pair-column dependence is possible anywhere in this two-stage family. There is no bound on the basis coefficients, class sizes, or number of altered slots. This is not a general rank lower bound and does not cover three alternating stages, adding/swapping slots, or more general deformations.

## Finite criterion

Call the first shared mode `k`, the second `i`, and the third `j`. Before the first change write each class `g` using a normalized factor `a_g` in `k` and bases `B_g` and `C_g` in `i,j`. Each class's two lists are independent. Changing a class varies the two bases contragrediently, and keeps both spans. The two pair-projection spans containing `k` remain unchanged; the remaining projection has full column rank throughout this first step by A270: the within-class dyads of the other modes are independent as one family (337, 331, or 375 columns according to `k`).

Two slots in the second shared `i` mode can be proportional only if their original `B_g,B_h` spans intersect. Within an individual `g` no two slots share an `i` line. The pair projection in `k,j` after an `i`-class rebase consists of linear combinations of the following atoms, expressed in the new `j` bases from the first stage:

* ordinary atoms `a_g ⊗ C_g`;
* cross atoms `a_h ⊗ C_g` for each ordered pair of distinct old groups `(g,h)` with nonzero `span(B_g) ∩ span(B_h)`.

The full family of atoms is independent: A271 lists all contacts using an exact rational intersection on each mod-2 candidate, A272 tests all cross columns jointly by exact rational quotient elimination, A273 checks both coverage and full rank independently at prime 1009 using the actual matrix of tensor-product columns. The ranks/column counts are `uv 336`, `uw 395`, `vu 337`, `vw 388`, `wu 380`, `wv 345`.

This independence survives any choice of `C_g` bases. A second-stage `i` class contains at most one slot from any old `g`; its column-space block is the tensor products of its subset of `a_h` with the corresponding new `C_g` **slots**, with some nonzero scalar gauge factors. Different second-stage classes use distinct `C_g` slots and therefore disjoint subsets of the independent atoms, even if they reuse an ordered `(g,h)` channel. In each class a rebase acts on the independent coefficient matrices by invertible conjugacy, so its transformed diagonal columns are independent and cannot meet any other block. That proves rank 313 in the pair projection opposite `i`. The other two projections contain `i` and preserve their column spans and their ranks under this last step. A second step in the same mode merges into the first rebase since its fixed factors and classes cannot change.

## Reproduction

All paths relative to this branch. Python with `flint` is the project's existing `../../../.local/env/bin/python`; run with `-B` and one BLAS thread. The original source SHA-256 is `3d628b407fbbae4dc43d768b86972fe7025342fc3dbd6e45d110894dcaff4eef`.

- `fmm_a270_same_factor_simultaneous_semisimple.py` → `FMM-A270-native313-same-factor-simultaneous-dyad-orbit.json`.
- `fmm_a271_two_axis_rebase_then_flip.py` → `FMM-A271-native313-two-axis-orbit-and-determinant.json`.
- `fmm_a272_cross_axis_quotient_contact_circuits.py` → `FMM-A272-native313-cross-axis-multiflip-quotient.json`.
- `fmm_a273_independent_two_stage_full_orbit_audit.py` → `FMM-A273-native313-two-stage-orbit-independent-audit.json`.
