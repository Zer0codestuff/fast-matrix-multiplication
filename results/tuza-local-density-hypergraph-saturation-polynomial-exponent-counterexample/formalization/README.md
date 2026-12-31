# Lean formalization: local density does not determine hypergraph saturation

This standalone project is the full formalization of the all-uniformity theorem in the preserved source manifest `98aa64194bd34a373d615cc1c115d3fd98909ce0d887379ba29e741a5255583d`. It proves the exact integer-power inequality equivalent to that theorem's real-exponent lower bound, not a surrogate statement conditional on the combinatorial proof.

## Main theorem statements

* `Tuza.local_density_one_r`: for every r >= 3, the numeric local-density minimum of maxima for the actual finite r-uniform pattern equals 1.
* `Tuza.saturation_lower_power`: for every r >= 3 and n >= r, every ordinary F_r-saturated r-uniform hypergraph H on `Fin n` satisfies

```
n^(r*(r+1)-1) ≤ (1000*r^6*H.card)^(r*(r+1)-2)
```

This is exactly `H.card >= n^(1+1/(r*(r+1)-2))/(1000*r^6)` over the nonnegative reals. `Tuza.Saturated` imposes actual uniformity, actual F_r-freeness and ordinary single-edge saturation. `Tuza.Contains` is actual injective copy containment, not induced containment. The actual `Tuza.pattern` is constructed as the image of the family of valid transversals, with distinguished coordinates as in the original proof. No assumed structural or counting lemma is used.

## Modules

- `Pattern.lean`: actual finite vertices and edges, special-edge uniqueness, overlap witnesses, numeric local density.
- `Saturation.lean`: literal embedding containment, ordinary saturation, two-shadow, actual special-edge witness, ordinary-to-role incidences and shadow-degree bound.
- `Support.lean`: finite bank indexing and size, actual host injection for the forbidden complete multipartite obstruction, support cardinality.
- `TupleCount.lean`: independent finite cylinder counting by injections, high-core cardinality and integer-power arithmetic for all parameters.
- `Frontier.lean`: literal eligible tuple cover, positivity of the edge count, integration, and final all-r statements.

The counting proof uses ordered tuples with replacement and includes the collision event, treating the small n regime separately. This avoids any assumption about random sampling or an oracle. It uses only kernel-checked finite counting and natural arithmetic. The proof does not depend on the exact-regression fixture.

## Reproduction

Lean is pinned to `leanprover/lean4:v4.38.0-rc2` and Mathlib to `bbbb05b640e11d0a3f7fbfa17418dee8d11a8e04`; `lake-manifest.json` records the dependency revisions. With elan installed, standard Lake reproduction is:

```
lake update
lake exe cache get
lake build
lake env lean Frontier.lean
```

For an already built matching Mathlib checkout, a separate cache-only reproduction is:

```
bash replay_cached.sh /path/to/that/lake/project/.lake/packages
```

It checks the pinned Mathlib revision and toolchain, allocates a fresh temporary directory containing only the five proof modules, then builds all five from source with `lean -o`, and prints both final theorems' axiom inventories from a freshly built `Frontier.lean`. The cached Mathlib dependency files are not copied or modified. `verified-build.txt` records the successful clean run. The two main theorems depend only on standard `propext`, `Classical.choice`, and `Quot.sound`.
