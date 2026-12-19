# F12S 49×96×84 / 153,610, exact compositional replay

The archive 49x96x84_m153610_Q_F12S-ragged-grouped-outer.txt.gz
has uncompressed SHA-256
b462568d00b955f51aa8f8fb2453e969aad822b2cdc5a39413506edeaba1fa23.

Independently replayed exact premises:

1. Public Perminov 2×4×7/r46 pinned source: all 3,136 rational
   scalar Brent coefficients, and its partition into 23 pairs of
   proportional first linear forms.
2. Exact LITA leaf 24³/r6476 in sparse dual integer bases: all
   191,102,976 cleared rational coefficients and three block checks,
   zero (F12S-24x24x24-exact-leaf.log; D repeats independently).
3. E35 doubly trimmed 24²×25/r6809: all 207,360,000 cleared
   rational coefficients and three block checks, zero; rotate cyclic
   axes to 25×24×24 to insert into the 14 wide groups.
4. Independent F22 C++ archive generator/replayer: read actual
   weights and three sparse integer factors from both leaf files;
   infer the 23 first-factor groups from outer rows independently;
   reconstruct all row/column index maps from (25,24), (24)⁴, (12)⁷;
   compare each stored factor and rational weight with the exact
   expected physical row. All 153,610 rows passed; nonzero counts by
   leg 11,610,459 /15,151,618 /10,886,786. D separately repeated
   its own blocked-scatter rowwise audit and got the same SHA.

These checks certify the exact FMM tensor by the valid common-factor
stacking and substitution identity. A separate redundant direct flat
Brent sweep at the full size is not required for this compositional
certificate; when describing the audit, do not claim that redundant
sweep finished unless its log says so.

Matched comparison: same available rational exact source tables,
published uniform/common-factor grouping repriced to its fixed point,
ordinary concatenation/Kronecker/padding closure, and D's prior exact
GL₂ / two-positive-width outer profiles plus 137 eligible source
coordinate patterns. Best currently measured pre-unequal-group
bound 156,607, from padding a bigger known uniform grouped
parent (50,96,84). Improvement 2,997 (1.914%). This is a fixed
catalogue and operator comparison only, not a worldwide lower bound,
rank optimality, or any advance in the exponent. The homogeneous
shared-factor grouping rule was already implemented by Perminov;
the result combines it with exact varying effective sizes.
