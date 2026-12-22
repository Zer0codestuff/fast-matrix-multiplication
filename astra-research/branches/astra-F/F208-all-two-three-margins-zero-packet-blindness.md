# F208 — Every binary zero-packet dual having two marginal ranks at most 3 is blind

**Scope.** The infinitesimal lifting test for collectively zero binary tapes, in any dimensions. If a binary dual Φ annihilates each termwise tangent and has two marginal ranks ≤3, then Φ cannot detect their first carry modulo 4. In consequence any obstructable binary zero packet has at least **10** products (the known examples have 28). This is not a classification for fixed nonzero targets, nor a global unliftability or matrix-multiplication rank bound.

## Intrinsic slice-space reduction

A rank below three in either leg is already handled by F201's scalar tape part. Project into the three marginal spaces of Φ; outside factors may be discarded, since a projected-zero factor gives a vanishing scalar contribution and vanishings modulo two do not affect the argument. More precisely choose bases of each dual marginal extended to an ambient basis and lift the corresponding primal basis changes and inverse integrally modulo four. The choice of lift of Φ differs from its canonical coefficients by twice some linear functional; on a zero tape the total modification is zero modulo four. The choice of primal product lifts changes the scalar only by twice a termwise derivative, zero because Φ is stationary there. Thus it suffices to classify format 3×3×d with full C flattening; in fact the independent sign audit below also tests charts with non-full A or B.

Write the d independent 3×3 matrix slices as (M_i). The group GL_d changes the slice basis but not its subspace S⊂F₂^9, and GL₃² acts by independent row/column changes. It suffices to run the stationary-atom test on all orbits of d-subspaces of F₂^9. Complement identifies the d and 9−d orbit sets: taking the annihilator applies the transpose inverse to any GL₃² transport, which is still inside that same group. At d=9 every nonzero xy gives a nonzero contraction with some slice, so there is no compatible nonzero atom. d=0 is zero dual.

For a fixed slice basis and binary atom (x,y,z), the tangent tests are
    xᵀM_i y = 0 for each i;  M_z y = 0;  xᵀM_z = 0
with M_z the F₂ linear combination. On successful atoms compute the integer evaluation E=Σ_i z_i xᵀ M_i y of the binary representatives. Its half modulo two is well-defined and is tested as an extra bit over the exact binary product column. If there is no odd dependence, then the added bit is an actual linear functional on the span of legal atoms: in particular Φ admits one fixed mod-4 coefficient correction for which its scalar evaluation on **every** compatible atom is zero. Summing with this corrected Φ over a binary zero tape has no effect on its total carry pairing.

## Exhaustive certificate

C++ code generates all RREF d-subspaces for d=1…4, choosing pivot masks and all positions allowed to the right of that row's pivot, excluding pivot columns. Pivot mask and compressed free entries give a dense collision-free index; visited indices store the group orbits with no random sampling. A cycle and a basic transvection on each matrix side generate GL₃²: the per-leg closure is independently checked to contain 168 elements, equal to (8−1)(8−2)(8−4). All bit counts and elimination are exact. Results:

| d | subspaces | orbits | full A/B/C orbits | obstructing |
|--:|--:|--:|--:|--:|
| 1 | 511 | 3 | 1 | 0 |
| 2 | 43,435 | 17 | 8 | 0 |
| 3 | 788,035 | 95 | 75 | 0 |
| 4 | 3,309,747 | 239 | 226 | 0 |
| 5 | 3,309,747 | 239 | 235 | 0 |
| 6 | 788,035 | 95 | 93 | 0 |
| 7 | 43,435 | 17 | 17 | 0 |
| 8 | 511 | 3 | 3 | 0 |

Independently, Python reads only the resulting slice bases, expands all scalar derivatives with separate coordinate order, solves for the actual common coefficient correction rather than reporting a column-rank test, and verifies all original modular evaluations by direct substitution. This replays all 708 listed orbits, and 4,504 compatible atoms including non-full A/B charts. It does not duplicate the orbit coverage algorithm.

## Packet-size consequence

Partition into circuits and restrict the surviving detecting dual as in F206. Circuit marginal dimensions sort as d₁≤d₂≤d₃. F201 requires d₁≥3 and the new classification requires d₂≥4, hence d₃≥4. Lovitz–Petrov Corollary 10 gives a circuit at least d₁+d₂+d₃−1≥10, with equality only at (3,4,4). The unrestricted length interval is now [10,28]. The threshold 7 on the CP rank of the dual is still F205; a matrix whose modes have those dimensions could of course have larger CP rank.

Reproduce:
    clang++ -O3 -std=c++20 recursive-poison/zero_packet_two_three_spaces.cpp -o recursive-poison/zero_packet_two_three_spaces.run
    for d in 1 2 3 4; do recursive-poison/zero_packet_two_three_spaces.run $d dump; done
    python3 recursive-poison/zero_packet_two_three_spaces_check.py

C++ output with `dump` is saved as `recursive-poison/zero_packet_two_three_spaces_reps.log`, which is the Python input. `zero_packet_two_three_spaces_result.log` is the compact ledger. Only the finite binary proof is asserted, not a result over all fields or an external priority claim.
