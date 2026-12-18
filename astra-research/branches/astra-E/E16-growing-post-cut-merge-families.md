# E16: linearly many exact pair merges after the sixth partial projection

This work strengthens the two E13 certificates beyond a fixed number of cancellations. Let `m=d−6` and `d≥13`. All formulas count rational noncommutative tensor products, not border rank or measured time.

## Shapes and bounds

| Family | Additional mean-independent merge count | Unaugmented after E13 | With compatible earlier reductions |
|---|---:|---:|---:|
| Sixth A0, shape ⟨2d−6,2d,2d⟩ | `m+6=d` | `R_LITA(2d)−44d−33` | `R_LITA(2d)−44d−34` with C17 |
| Sixth A2, shape ⟨2d−5,2d−1,2d⟩ | `2m+6=2d−6` | `R_LITA(2d)−46d−6` | **`R_LITA(2d)−46d−14`** with E12 and C17 |

Given `x'⊗y'=λ x⊗y`, replace `x⊗y⊗z + x'⊗y'⊗z'` by `x⊗y⊗(z+λz')`. The ratio is certified for each of the two relevant factors separately, on every coordinate equality type in Q(m). All products of ratios are exactly ±1. The orbit pairs involving an ordinary vertex pair only with the same vertex; each such pairing gives m disjoint reductions, and all fixed patterns are distinct. Factors updated by another E16 merge concern different tags. C17 only modifies the boundary f2 packet, whereas every E16 pair uses edge, triangle or cube tags, so it leaves these equations untouched. In A2 the same eight rules also check after the full E12 updates. Do not separately add E12 on A0: prior drop overlap and two resurrections eliminate its net gain, according to the D audit.

A2 checks 2,204 symbolic coefficient pairs and A0 checks 1,984. In A2, two of the six fixed pairs involve the synthetic vertex X; both have proved identities, not an accidental d27 specialization. They were initially missed in dense-file scouting because projecting a direct factor can leave a nonprimitive integer vector. Normalizing the integer gcd as well as the sign fixes the scout.

Reproduce `SYMPY_GROUND_TYPES=flint ../../../.local/env/bin/python -B certify_partial_pair_merges.py a2 e12` and `... certify_partial_pair_merges.py a0`. The exact certificates are `partial-a2-merge-certificate-e12.json` and `partial-a0-merge-certificate-pure.json`. The proofs use the same coefficient checker as E11–E14, and D independently checked E12/C17 compatibility before these pair merges. The finite merge replayer `merge_weighted_pairs_exact.py` compares full normalized integer pairs, additionally verifies signs and rational weights, and then the original independent C++ verifier checks the resulting tensor.

## Finite witnesses

* **49×53×54 in 60,290** (native ordering 49×54×53), d=27, A2+E12+C17+E16. The pre-merge sparse replay yielded 60,338; all 48 final pair merges are checked. Final original verifier: **19,666,696,644 coefficients**, zero failures, 3 noncommutative block trials. Uncompressed SHA-256 `4d1d2eda80f5debffff256b28ff7a09af152d8f46ef837dd49c837e3bb8736f8`. Previous cap64 Q/Z bound 60,712, a saving of 422 within this comparison. Against the scoped comparator already including E12–E14 and C17 unmerged families, the saving is 48.
* **32×38×38 in 21,973**, d=19, A0+E16 without C17. Final original verifier: 2,135,179,264 coefficients, zero failures, and 3 noncommutative block trials. The 19 removals split into 4 then 15 separately verified exact pair merges. The additional compatible C17 saves one more theoretically.

The scoped comparison table is `parametric-pair-merged-range-cap64.json`; it is not a claim of optimality or a new exponent. No publication or uploads.
