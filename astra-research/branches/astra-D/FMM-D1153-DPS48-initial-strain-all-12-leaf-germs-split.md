# D1153 — the original integral D1046 strain actually splits on every ≤12-leaf germ

Keep the precise original ordered seven-product formulas of the integral
D1046 8×8 witness. Select any packet on at most twelve different leaves,
with any number of products per leaf (thus up to 84). Its unrestricted
Brent germ is smooth and splits by native leaf, and no finite product
vanishes on the component through the displayed point.

Unlike D1143's eleven-leaf theorem, this is **specific to the initial
D1046 leaf strain**. Not asserted for arbitrary separated states after
within-leaf isotopy, nor for nonlocal replacements. The distinction is
real already at the tangent level: some split-field pure strain
twelve-packets have a one-dimensional excess tangent.

## Four exceptional supports of the full-plane comparison

Run the same covering routine as D1143 with threshold twelve, but do
not stop after finding a feasible subspace. Recurse on every covering
child and record the block-support masks at terminal subspaces with at
most twelve nonzero block maps. The previous threshold-eleven result
implies each such mask has exactly twelve positions and every nonzero
vector there occupies it. Thus the modified routine gives a complete
list, not a scout taking one witness per sector. There are exactly four
masks, each occurring in sixteen triple-sector blocks. In the 48 other
sectors, or any other twelve-leaf support, the full-plane comparison is
already direct. The code and log are
`verify_D1149_DPS48_sector_tangent_all_twelve_supports.cpp` and
`D1149-all-twelve-supports.log`.

## Actual-packet compatibility annihilates all remaining relations

Work at the split prime 65521. Use the same exact sector rays lifted
in D1121. For each of the four possible masks, the sixteen surviving
sectors have kernel dimension one each by direct modular rank replay
(551 of 552). In a fixed leaf h, vary any number of its original
seven displayed products. Project the subtotal derivative to the
quotient by its home factor space in one leg. Its opposite dyadic
factor must belong to the seven-dimensional span P_h of the seven
unchanged opposite pairs, even if fewer than seven products are
selected. This condition is necessary independently in each leg.

In the modular calculation the coordinates of the original displayed
factors in the native sector rays are checked exactly in every cell.
The seven dyads have rank seven in the sixteen-dimensional pair
space, so P_h has an exactly liftable 9-dimensional annihilator
at this prime: choose a nonzero 7-minor, use its inversion over the
localized coefficient ring, and reduce. Similarly all four native-ray
quotient maps used here come from unit pivots. Apply the induced
linear constraints to the sixteen full-plane code columns for each
mask. The rank is 16 each time, with minor residues 13069, 65503,
44129, and 65512. Equivalently the combined first-order linear
system made of the zero-sum sector equations and these necessary
quotient constraints has trivial kernel modulo a good prime.
The other 48 sectors may be omitted from this second calculation
because their modes were already eliminated over characteristic zero
by their F₄ directness. For the sixteen sectors, full column rank
of this combined system over the smaller residue field certifies
full rank in characteristic zero; no modular rank deficiency is
treated as a rational deficiency.

Thus every allowed derivative separately vanishes as a native
subtotal. As in D1143, independence of the selected opposite
dyads forces all changed factors to stay home, and the smooth
partial-Strassen stabilizer orbits from D1126 realize the entire
tangent. Their product is the unique local component, and the
nonvanishing conclusion follows from rank minimality of each
fixed selected subtotal.

Replay: `OPENBLAS_NUM_THREADS=1 SYMPY_GROUND_TYPES=flint ../../../.local/env/bin/python -B verify_D1153_DPS48_actual_every_twelve_leaf_tangent_annihilator.py`.
Receipt SHA256 `3b5d3267f28362d8f1032bb8ca5b7bd1ae184804639ce6349d353d1303cb844e`.
