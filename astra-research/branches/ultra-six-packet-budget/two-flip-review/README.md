# Complexity of the ordinary fixed-level flip graph

For ordinary square matrix multiplication over a fixed finite field, deciding whether two explicit same-count schemes are connected by exact two-product flips at that count is PSPACE-complete. This holds in the standard quotient by matrix-multiplication symmetries, the model of [Kauers–Moosbauer](https://arxiv.org/abs/2212.01175), and answers their Question 4 on fixed-level component membership. The result also holds for fixed-coordinate integral schemes with every factor entry in {-1,0,1}, where the positive paths use only the ordinary shared-factor shears. No scalar-product record is claimed. This does not resolve reachability from the standard algorithm or reachability when count-increasing transitions are allowed.

Read `TWO-FLIP-PSPACE.md` first. The proof makes a legal orientation in Hearn–Demaine constraint logic readable from a minimum anchored tensor decomposition. A two-product move changes at most one edge in paired readbacks; explicit short shears lift every legal source edge move. A residual stencil embeds the exact core in an ordinary square product and freezes all other gates. `ORBIT-QUOTIENT.md` pins individual guard gates by their matrix-rank profiles, so quotienting by the full standard symmetry group cannot introduce an escape. `ALL-FIELDS.md` extends the binary proof to all fixed finite fields. `DIAMETER.md` is a separate quantitative corollary from the published universal-quantifier chain.

## Exact replays

```sh
set -o pipefail
shasum -a 256 -c SHA256SUMS
python3 -B two_flip_fixture.py | cmp - two-flip-replay.json
python3 -B orbit_fixture.py | cmp - orbit-replay.json
```

Both scripts use only Python's standard library. The first builds three actual 14-square endpoints with 43,209 products and checks all 7,529,536 coefficients at each endpoint. Its 138,096 exact affine-stencil checks certify the compression to coordinate anchors before the dense scan. It also checks each of 24 nonincreasing elementary two-slot moves as an exact tensor identity, covering both AND/OR witness swaps and two edge flips. No numerical fitting is used.

The second checks all 316 concrete rank-profile guards and their quotient distinctness for a side-80 instance over F2, F3 and F5. It verifies the sparse ordinary contract after exact reduction to coordinate anchors and the complete 15-moment certificate that justifies that reduction for every Brent coefficient, including zeros. The 405 feature arithmetic probes are supplementary; the all-node rank guarantee follows from the proof for polynomials in a nilpotent shift. This replay is compressed and does not enumerate 262 billion zero/dense coefficient positions one at a time.

Private checkpoint prepared for coordinated review only. The proof uses the prior art's exact move and standard symmetry action, not an unrestricted claim about all low-rank search or all reachable reductions.
