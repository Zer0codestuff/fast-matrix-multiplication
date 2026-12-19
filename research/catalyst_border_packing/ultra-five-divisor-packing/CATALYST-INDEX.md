# Arbitrary border catalysts for matrix-product sums

[The replacement theorem](CATALYST-COMPLETE.md) is the new main result. If an arbitrary nonzero tensor catalyst enables a border conversion between direct sums of square-slice matrix-product packets with equal outside dimensions, an ordinary rectangular matrix-product-sum catalyst enables the conversion exactly. Neither outside dimension must be increased. This applies even to catalysts with no invertible slice or with radical endomorphism algebras.

Consequences:

- [Sharp bounds against arbitrary catalysts](CATALYST-COMPLETE.md): in the order-3 construction, both catalyst outside dimensions must be at least seven. The ordinary catalyst of widths 1,2,4 achieves this minimum. Full residue orbits give sharp quadratic dimension bounds.
- [No catalysis for a single saturated product conversion](CATALYST-CANCEL.md): even an arbitrary border catalyst cannot help one ordinary rectangular product emulate another when both outside dimensions are equal, unless the common width ratio is already integral. A larger uniform-source-row, uniform-target-width class has the same exact cancellation property.
- [Common target aspect forces common source aspect](CATALYST-CANCEL.md): canonical slope profiles and strict Jensen rule out all heterogeneous source aspects, even with arbitrary border catalysts.
- [Invertible reference slices and radical algebras](CATALYST-WORDS.md): adapt the generated slice algebra, not the commutant, to lift exact matrix units along a border family. This is the intermediate result used in the full proof.

Start at the [earlier tensor-power research map](TENSOR-POWER-INDEX.md) for all preceding results. The only imported deep theorem in the arbitrary-catalyst extension is the standard full-rank case of the noncommutative rank min–max/blow-up theorem; see the full proof for the precise hypothesis. Exact coefficient and finite-field subspace checks are separate from mathematical proofs. These are fixed-resource tensor results, not scalar-rank improvements, timing measurements, or exponent estimates.

Replay:

    python3 -B run_catalysts.py
    shasum -a 256 -c CATALYST-CHECKPOINT.sha256

All 23 programs are standard-library Python. The previous checkpoint manifests remain valid.
