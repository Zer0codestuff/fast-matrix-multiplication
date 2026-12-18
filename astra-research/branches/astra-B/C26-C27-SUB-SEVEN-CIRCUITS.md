# The C26 and both C27 rank families admit sub-7r linear circuits

All formulas are exact over Q in standard basis, d≥11, m=d−6, N=2d, R=(N³+9N²+17N+12)/3. A linear operation is binary add/sub or rational nonunit scale, with signs and aliases free. No new rank record is claimed; the result compiles C's independently certified ranks with better controlled arithmetic.

| Family and native shape | Products r | Uniform linear upper bound |
|---|---:|---:|
| C26 (N−6,N,N) | R−48d−44 | 7r−d³+42d²+794d−306 |
| C27 homogeneous (N−7,N,N) | R−54d−66 | 7r−d³+42d²+845d−46 |
| C27 mixed (N−6,N−1,N) | R−57d−17 | 7r−d³+42d²+857d−301 |

All have leading coefficient (53/8)r vs the seven-per-product two-add-per-factor construction. Other cost measures and practical running time are not inferred from these counts.

## Completions and global rank updates

The two C26 simultaneous completions choose independent fills on the disjoint deleted row and column coordinates. The exact Q(m) inverse blocks have the published determinants. Take the support of each fixed coordinate's expansion, and decompose moving-coordinate coefficients into global invariant plus local vertex differences (as for E12). The actual support requests have no off-diagonal ordinary-ordinary aggregate: the two leg plans cost **11m+180 and 12m+180**. See C26-AFFINE-FILL-PLANS.json. This includes each scale and the shared sums, not an estimate from sparsity counts at one d.

The A and C global pivots have the same normalized cubic correction profile in the natural raw forms: triangle in either colour loses P, and triangle_cube gains P. In each leg, one ordinary-column table changes beta by P/3; equivalently the raw four Y blocks change by (+1,−1,−1,+1)P/3 on ordinary offdiagonal pairs. This automatically gives the precise three-edge updates while leaving the 15-gate template valid. When building H, restore the 4m row/column aggregates by subtracting (m−1)P/3 in the two affected signed blocks. The ordinary edge terms instead use g_T+7P/6 and g_pi+P/3; their exact slot identities were checked in both phases. Each remaining degree-2 triangle correction can be placed on either fixed–ordinary edge, giving a matching/vertex cover of 28 tables per leg. All leftover degree-0/1 corrections take ≤336+276m adds. The two column tables, 8m H restores, 56m tables, four g additions and 14 cached nonunit pivot multiples bring the complete overhead to **342m+354**. C26-UPDATE-ORBITS.json and C26-SHIFT-TABLE-BUDGET.json give the exact Q(m) profiles.

Neither pivot modifies the fifteen old source terms of C's three boundary pencils. For each of these three pencils, compute rational coordinates relative to its five old forms. Write the two 4×4 slices as M and N, choose a regular T=M+αN and diagonalize T⁻¹N=SΔS⁻¹. Then M=(TS)(I−αΔ)S⁻¹ and N=(TS)ΔS⁻¹ give four products. The existence of such diagonalization at every d≥11 is C's exact squarefree-annihilator certificate; our implementation reconstructs each old form and checks both matrices exactly. Each of the 36 new factor forms is a combination of at most five old forms, hence needs ≤9 linears; even reserving twelve extra weights gives ≤336. The weights on old source A forms may share the baseline budget for those fifteen terms.

## Seventh completions

A C27 seventh-stage row completion acts on the **input of** the verified C26 circuit, before the simultaneous sixth completes. The other factor simply inserts the lost-coordinate zero. Their exact extra plans have costs **13m+206** (homogeneous) and **9m+221** (mixed); see C27-SEVENTH-FILL-PLANS.json. Both request only fixed or one-index sums. For mixed, build the pencil coefficient recipes before projecting; the new pivot is the simple λ=0 term of the r=2 pencil. Its B factor vanishes under the seventh fill, checked coefficientwise on the concrete circuit, which removes exactly this product. This avoids changing the meaning of the chosen eigenvector after slicing.

The remaining analytic budget uses all R baseline source forms before the deletions and new terms. It reuses the fused basis, edge-pair formulas, 15-gate template and output-pivot rescaling from E12-CUBIC-SAVING.md. For the output synthetic weight t, there are ≤4d(d−1)+8d relevant raw Y's, ≤28m shifted Y's, and at most one unit-magnitude old ghost pivot among degree 0/1 synthetic triangles (three reserved for slack). Gram weights are factored before the final adjoint; no additional addition is needed by partitioning contributions into weight classes and collecting again. The exact scalar-saving allowance is ≥4d²−12d−28m−3. The transpose adjustment r−(physical third-factor input count) uses each family's native dimensions. These terms yield the displayed polynomials; audit_c26_c27_bound.py evaluates them and verifies the arithmetic crossover at every d thereafter using positive finite differences.

## Local reproductions and validation

- C26 d14: **9,116 products +74,015 linears**, 1,848 exact dense outputs; d20: **25,360 +193,060**, 4,080 exact dense outputs.
- C27 homogeneous d19: **21,750 +167,314**, 3,534 exact dense outputs.
- C27 mixed d20: **25,207 +192,142**, 4,080 exact dense outputs.

The C26 d20, C27 d19 homogeneous and C27 d20 mixed circuits also match **all** weighted products as multisets in two independent exact rational contractions against each pinned C archive (including the C27 mixed cyclic orientation). This is separate from the direct dense product tests; the analytic cut and pencil certificates give the symbolic proof. In particular these are not rank claims based on random checks.

Reproduction from this directory: export_c26_affine_plans.py, audit_c26_update_orbits.py, audit_c26_shift_tables.py, and export_c27_seventh_plans.py use the existing FLINT-enabled Python environment. Then run c26_circuit.py 14, c26_circuit.py 19 homogeneous, c26_circuit.py 20 mixed, audit_c26_c27_bound.py and verify_c26_catalog.py once per desired d/variant. The root and peer reports refer to these saved local artifacts; nothing was published.

## Faster fixed circuits after exact signal merging

The additional fixed-parameter pass (optimize_c26_portfolio.py) tests signed and proportional aliases. Modular signatures are only used to shortlist a match; each alias is proved by exact rational expansion of the difference back to independent physical coordinates, with zero nodes checked in the same way. The compensated ratios move through the products into an exact factored-weight adjoint. This does not change the stated uniform bound.

| Family | Shape | Products | Linear operations |
|---|---|---:|---:|
| C26 d14 | 22×28×28 | 9,116 | 70,249 |
| C27 homogeneous d19 | 31×38×38 | 21,750 | 161,291 |
| C27 mixed d20 | 34×39×40 | 25,207 | 186,580 |

Three independently evaluated dense rational products pass for each. Compared with classical leaves of the same block size, C26 d14 is strictly favorable at 4×4 leaves (normalized margin 3,307) and C27 mixed d20 is favorable already at 3×3 leaves (normalized margin 4,265). The canonical C27 mixed file's factor ordering is cyclically different, which the catalog audit handles before computing the same trilinear contraction.

## C33 integral pencil option, tightened constants

Each boundary patch can instead use C's common integral pencil identity. Its old basis has C0,C2,C4=C0−C2, A0,A1,A2,A4 with A3=−A0−2A1−A2, and B0,B1,B2,B3 with B4=B0−B1 (indices here are the positions within the five-term boundary packet). The new A computations are A0+A1, P=A3+A2, and P+A4. The new B computations are B0+B4, B2−B3, and B4+B3. The other A/B/C factors are available aliases. Thus each patch pays six adds, no extra nonunit scales, and the optional mixed λ=0 deletion removes two of those adds. This replaces the conservative 336-operation ceiling by 18 (or 16 mixed). Final polynomial constants improve to **−624 (C26), −364 (C27 homogeneous), and −621 (C27 mixed)**. The floating-point-free integral path is implemented with the --integral option. The mixed zero B factor is verified on its independent input coefficients. Two direct benchmarks: C26 d14, 9,116+73,937 and C27 mixed d20, 25,207+192,053, three dense Q checks each. The finite-field localization and concrete modular runs are in FMM-CIRCUIT-LOCALIZATION.md.
