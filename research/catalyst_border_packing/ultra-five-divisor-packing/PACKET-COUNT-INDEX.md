# Full saturation: packet-count rigidity and unbounded catalyst requirements

[The packet-count theorem](CATALYST-PACKET-COUNT.md) is the new main result. If all three variable dimensions agree, an arbitrary tensor catalyst cannot lower the number of ordinary matrix-product packets. At equal packet counts, any catalytic border conversion forces the packet multisets to be identical. This holds even for arbitrary radicals, arbitrary catalyst shapes, and arbitrary linear maps over every characteristic.

- **A former open case is settled.** The six-packet ±1 family from the [prior radical checkpoint](RADICAL-INDEX.md) admits no arbitrary catalyst at all. The earlier conditional lower bound 2n is superseded for that family. All three pair-square-multiplicity gains and every strict aspect-moment screen favor the target, so neither of those tests detects the impossibility.
- **Arbitrary tensor products split through the centroid.** [The tensor-product theorem](CATALYST-MONOIDAL.md) proves that pair commutants and the three-mode centroid multiply on concise tensors. A fully saturated degeneration necessarily splits along its transported centroid groups. With equal centroid dimensions and primitive counts, the blocks match individually.
- **Increasing packet counts can demand unbounded catalysis at fixed primitive width.** [The fixed-width construction](CATALYST-FIXED-WIDTH.md) uses k independent n-square products versus k+1 ordinary packets of the same three ambient dimensions, with n fixed (even 2). Any arbitrary border catalyst must have centroid dimension at least (k+1)/2 and largest mode at least ((k+1)/2)^(2/3). With semisimple centroid, each mode is at least (k+1)/2. Existence for this family is open.

The key packet-rigidity argument was independently reviewed. All results are fixed-resource tensor theorems; no scalar-rank, runtime, exponent, or publication-priority claim is made.

Replay with:

    python3 -B run_packet_count.py
    shasum -a 256 -c PACKET-COUNT-CHECKPOINT.sha256

This runs all 34 exact standard-library programs and preserves all earlier manifests.
