# F217 — Universal 3×4×d zero-carry blindness, all widths d

A binary trilinear dual with marginal ranks at most 3 on one side and at most 4 on a second side cannot detect any collectively zero tape's first carry, irrespective of the third margin. This includes all ordinary CP ranks possible in the shape. It leaves formats with larger first or second margins open, is not a statement for nonzero targets, and does not claim a new matrix-multiplication rank bound.

Reduce to intrinsic margins (3,4,d) by F201/F208. F214 covers d≤4; F216's codimension-five result covers d≥7 because the AB flattening kernel then has dimension 12−d≤5. We close the two remaining cases d=5 or 6 by a compact kernel flag, not a census of all 3×4×d tensors.

## Kernel flag coverage

Let K be the (12−d)-dimensional kernel in F₂³⊗F₂⁴ of the dual's AB flattening. For each nonzero x∈F₂³, let V_x={y:x⊗y∈K}, a subspace of F₂⁴. If the x whose V_x are nonzero do not span three dimensions, any compatible tape is restricted in its first leg to at most two and is blind (intrinsic restriction as F206, F201). Otherwise select a basis x₁,x₂,x₃ greedily, maximizing dim V_x outside the previous span. Fix it by a GL₃ relabeling to e₁,e₂,e₃. Its dimensions u≥v≥w≥1 have u≤3 (otherwise x₁ annihilates the whole AB flattening, violating full A margin). The distinct-pair capacity bound of F216 and global minimum ≥12 of F211 imply
    (2^u−1) + 2(2^v−1) + 4(2^w−1) ≥ 12.
There is one nonzero x in the first span, two new x in the second, and four new in the third. The greedy dimensions bound the contribution of every such group. Thus u≥2 and u+v+w≥5. This latter fact is critical: K's dimension is 6 or 7, so we add at most two further dimensions after fixing the three flags.

Use GL₄ to take V_{e₁} to its coordinate u-space. The exact stabilizer of that subspace is transitive on v-spaces of a fixed intersection dimension with it: adjoining independent vectors in both spaces and completing a basis gives an explicit transport. We may choose V_{e₂} with the first i axes in the u-space and remaining v−i axes outside. Enumerate all (not just some orbits of) w-spaces as V_{e₃}. This gives an explicit direct sum H=e₁⊗V_{e₁} ⊕ e₂⊗V_{e₂} ⊕ e₃⊗V_{e₃} contained in K, occupying u+v+w≥5 coordinates. Enumerate all quotient subspaces K/H of dimension 12−d−dim H≤2, using any fixed basis complement (non-pivot coordinates under row reduction). Recompute all seven V_x, require exact chosen pivotal flags and the greedy dimension constraints, and check the raw distinct-pair capacity ≥12. No actual candidate is discarded by these necessary conditions.

Finally set the dual slices to a basis of K^⊥, which fixes the C-basis gauge. For every (x,y) with x⊗y∈K, use exact orthogonal equations on z for the other tangent legs. If fewer than 12 (x,y) pairs have a legal nonzero z, discard by the same merging lemma. Otherwise test all legal atom columns with their actual scalar half-carry bit for an odd dependence, as in F208.

| d | quotient extensions tried | retained raw capacity charts | legal atoms | actual pair-capacity ≥12 | obstructions |
|---:|---:|---:|---:|---:|---:|
| 5 | 208,630 | 23,842 | 958,198 | 14,238 | 0 |
| 6 | 9,660 | 671 | 69,333 | 671 | 0 |

An independent Python replay re-expands every retained chart's contractions via a cached binary orthogonality table, independently constructs the affine equations in a different coordinate order, and tests all parity dependencies (including charts rejected by the effective pair capacity). It matches all chart counts; no numerical error or randomness. Orbit coverage follows the explicit flag argument, and the precise tests concern a dual's stationary atoms, not a guessed matrix-multiplication tape.

Replay `recursive-poison/zero_packet_34d_kernel_flags.cpp` with d=5,6 (optional second argument `dump` saves per-chart input), and `recursive-poison/zero_packet_34d_kernel_flags_check.py`.
