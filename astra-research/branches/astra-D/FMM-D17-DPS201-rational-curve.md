# D17 — DPS201 anchored rank-49 over Z and a moving rational family

**Scope.** These are certificates for fixed 32 anchors of the public DPS201
rank-48 rational scheme. Rank 49 over Z for 4×4×4 was already known. No claim
of a global integral rank bound below 49, of uniqueness, or of lower
addition count is made.

## Independent audit of rank 49

The imported F witness passes all 4,096 Brent equations over Z,
(49) active products, primitive coefficients at most 2, uncompressed
SHA-256 `b07f38ff2790b0d8e20f1372aa6e3c919cc49c735c51f8697d4abdcaf0896e82`.
A second parser replays the original three native SMS tables, transposing
P to convert output to the trace convention. It compares all 32 frozen
native terms, checks the integer embedding and retraction, and verifies all
512 residual coefficients independently. See
`audit_F_DPS201_rank49.json` and
`audit_F_DPS201_native_anchors_result.json`.

## Characteristic-zero structure

With two projective gauges per term fixed, the compact rank-17 residual has a
374-column Jacobian of exact rank 370. Four exact independent null vectors
are reconstructed and checked. Three belong to the commuting semisimple
local stabilizer acting on six terms (indices 0,3,5,6,7,13). The six-term
tensor has marginal dimensions 4,4,4 and is precisely the trace
2×2 multiplication tensor minus the E00 tensor-cube in suitable rational
bases. The fourth tangent is not induced by a global stabilization and
moves terms outside this six-term packet.

To integrate the fourth direction, solve the exact coefficient equations
formally to order 24. Rechart the series by
(u=((B_{16}[4]/B_{16}[5])+2/3)/(4/9)) (zero-based). The 11 outer terms
reconstruct as rational factors in u. Rather than extrapolate the original
formal inner factors, subtract the exact 11 from the fixed residual, compute
the three rational rank-four marginals, and prove that the local remainder is
isotopic over Q(u) to the same punctured tensor. For the latter step the
five-dimensional rational stabilizer gives a split semisimple chart; its
antisymmetric linear relations choose the label order, and the final signs,
scales, and basis maps are checked as tensor identities. Splice a rational
Strassen decomposition minus the specified rank-one corner. The construction
gives 17 explicit rank-one terms over Q(u), with nonconstant outer
projective configurations. Direct exact 512-coefficient arithmetic gives a
separate replay at -1, 1/3, 1/2, 1.

Artifacts: `audit_F_DPS201_rank17_{tangent,stabilizers,formal_curve}_result.json`,
`audit_F_DPS201_reparameterized_series_result.json`,
`audit_F_DPS201_reparam_local_diagonal_result.json`,
`audit_F_DPS201_full_rational_family_result.json` (actual verified factors).
The exploratory `audit_F_DPS201_reparam_exact_result.json` is used **only**
for the 11 outer factors and the corresponding subtracted tensor; its
guesses at the 6 inner factors do not certify the identity.

## Integral specializations of the outer factors

Termwise projective products, not their displayed factor gauges, must be
integral. For primitive u=a/b (b>0), the indicated linear combinations of
outer product coefficients force D=8a²+48ab−9b² to divide both 108ab
and 144a², and force E=56a²−24ab−9b² to divide both 54ab and 72a².
Using gcd(a,D/E) dividing 9 and gcd(3b,4a) dividing 12 gives
|D|≤3888, |E|≤1944 (see the exact combinations in the executable
certificate). If c=3b−2a, then |ac|≤243 and D=36a²+12ac−c²; hence
|a|≤42 and b≤109. Exhaustive exact checks yield just -3/4, 0, 3/8, 3/2.
At each value all apparent gauge poles are canceled productwise via
valuation and leading coefficient; no term is lost. At infinity a required
coefficient combination tends to 9/7. See
`audit_F_DPS201_integer_curve_proof.py` and its result,
`audit_F_DPS201_exceptional_closed_tensors_result.json`.

The three nonzero specializations give new integral lifts of the same
residual, by constructing a separate Strassen-minus-corner expansion of the
actual closed punctured block at each pole. The complete decompositions are
in `4x4x4_49_DPS201_rational_curve_exceptional_{0,1,2}_Q1.txt.gz`.
Each is checked on all 512 compact and all 4,096 full Brent equations.
Amounts are 625, 709, and 602 straightforward additions, not improving
the known best 566 for this F population. They are distinct from each of
the 80 previously produced integral lifts modulo term order and projective
redistribution of scalars. However all three reductions have 17 active
terms and reproduce the same 192-element ambient orbit as all 80 F
schemes in characteristic two. They are not new starting orbits for
binary flip search. See `audit_F_DPS201_exceptional_integer_emit_result.json`
and `audit_F_DPS201_exceptional_f2_orbits_result.json`.

## Scope of the obstruction

For each of those four values and each pair-factor direction, the 11
external pair columns together with the 16-dimensional tensor product
of the local marginals have joint rank 27. Also none of the 11 external
single factors lies in the corresponding local marginal. Thus arbitrary
refactorization confined to the punctured block cannot create an exterior
pair dependence or simple contact. This does **not** preclude a rewrite
changing both the punctured block and exterior factors, release of anchors,
another rational curve component, or a more general rank-16 factorization.
`audit_F_DPS201_integer_curve_no_cross_merger_result.json` holds the exact
per-axis results.

This obstruction extends to **all rational projective parameters**. Gaussian
elimination in Q(u) exhibits a full-rank 27×27 minor in each joined pair
matrix, a rank-four puncture chart for each mode, and a rank-five mode
matrix after adjoining each individual outer factor. The rational roots
of its pivot numerators/denominators and input gauge denominators give the
finite superset ({-3/4,-3/10,0,3/8,3/5,3/2}). Re-evaluation via
termwise projective valuations at each candidate and at infinity gives
the same joined ranks and empty incidences. At each exceptional value a
fresh constant puncture chart and 512-coefficient replay show the
complement is still punctured 2×2 multiplication. The latter tensor has
rank exactly six: rank at most six by Strassen minus the corner, and
rank at least six since reinserting the corner would otherwise
decompose 2×2 multiplication in at most six terms. Hence no simple
specialization reduces the outer count 11 or the local count 6, and no
mixed pair-direction compression is available anywhere along this one
family. See `audit_F_DPS201_curve_uniform_pairs_result.json`.
