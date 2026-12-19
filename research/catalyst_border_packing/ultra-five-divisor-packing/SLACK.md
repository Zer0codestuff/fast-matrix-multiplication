# Protected matrix units with slack in both outside modes

The [complete classification](FULL-TRANSPORT.md) needs both outside spaces to be saturated. The same formal argument also yields a quantitative necessary condition when they are not. Let the outside dimension slacks be

    d_U = sum_i a_i b_i − sum_j u_j v_j,
    d_V = sum_i a_i c_i − sum_j u_j w_j.

After ruling out a negative slack by concision, set

    h_i = max(0, a_i − d_U b_i − d_V c_i).

For every source with `h_i>0`, even a **border restriction** requires integers `e_ij≥0` with

    sum_j e_ij v_j=b_i,     sum_j e_ij w_j=c_i,
    sum_i h_i e_ij ≤ u_j  for every j.

Only the rows with positive `h_i` participate. In general the test is not sufficient. At zero slacks the missing column inequalities become equalities by dimension counting, reproducing the saturated rule.

## Proof

Pass to the generic exact restriction along the formal border family, where the candidate target dimensions are concise. In the source domain the actual outside restriction retains a subspace `D` of codimension `d_U`; on the range it quotients by a kernel `K` of dimension `d_V`. The chosen slice pencils prior to these operations commute with the source multiplicity algebras.

Fix source component `i` and write its multiplicity space as `A_i` of dimension `a_i`. The `d_U` defining covectors of `D` supply at most `d_U b_i` linear constraints on a vector `x∈A_i` for `x⊗K^{b_i}⊂D`. The `d_V` generators of the range kernel have, in this component, at most `d_V c_i` column vectors in `A_i`; let their span be `F_i`. Choose an `h_i`-dimensional space `W_i` in the common domain nullspace and disjoint from `F_i`, and choose a complement to `W_i` that contains `F_i`. These choices follow from the elementary dimension bounds just given.

The algebra of `h_i × h_i` matrix units on `W_i`, extended by zero on the complement, preserves `D` (its image lies in `W_i⊗K^{b_i}⊂D`) and kills the range kernel. It therefore descends to an algebra of endomorphisms of the genuinely compressed slice tuple. A primitive diagonal unit has rank exactly `b_i` on the retained domain and exactly `c_i` in the range quotient, since its original image is contained in the retained domain and disjoint from the range kernel. Components are orthogonal; one may add the complementary identity if necessary. Here the symbol `K` in tensor powers denotes the generic coefficient field when used as `K^{b_i}`, not the quotient kernel.

Now apply the target's [formal-slice normalization lemma](FULL-TRANSPORT.md), which does not require saturation to place the **generic target-sized** commutant inside the constant special commutant. The surviving units act inside `product_j Mat_(u_j)`. Their primitive ranks give the two exact width equations, and their multiplicities can consume at most `u_j` dimensions of each target multiplicity space. This proves the claimed integer constraints over any characteristic.

For instance `MM(99,7,7)` cannot border-produce `MM(49,2,12) ⊕ MM(49,12,2)`. All three variable dimensions fit: the two outside spaces each have slack seven, and the target middle dimension is 48 versus 49 available. Here `h=99−7·7−7·7=1`. No protected 7-by-7 slot can be assembled from the target widths (each pair has a side 12). The saturated theorem alone does not apply to this example.

## Robustness under scaling multiplicities

Fix a **forbidden saturated** source/target pair. Multiply every source multiplicity by `t`; allow target multiplicities no bigger than `t u_j`, keeping all widths fixed. A successful border packing cannot have `d_U+d_V=o(t)`. An explicit uniform bound is

    d_U+d_V ≥ t / ( B · sum_i b_i ),       B=max_i max(b_i,c_i).

Indeed if the sum of slacks is smaller, all protected rows are present. Each row has `sum_j e_ij v_j=b_i`, so for a given column `sum_i e_ij≤sum_i b_i`. The protected column bound then gives
`t sum_i a_i e_ij ≤ t u_j + B(d_U+d_V)sum_i b_i < t(u_j+1)`.
Integrality implies `sum_i a_i e_ij≤u_j`; the original saturated dimension sum forces equality throughout. This contradicts the forbidden base transport. Thus the obstruction cannot disappear at a merely sublinear loss of outside dimensions in this stated directional scaling. The bound is conservative and is not an asymptotic tensor-power claim.

Replay with `python3 -B slack.py | cmp - slack.json`; `shasum -a 256 -c SLACK.sha256`. The test constructs explicit protected vectors and dual units for small random compression subspaces in characteristics 2, 3 and 7, and checks their required annihilation and unit equations.
