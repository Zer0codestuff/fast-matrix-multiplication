# Finite-alphabet ordinary flip graph: specified endpoints and fixed product count

The main theorem is **NP-completeness of deciding whether two explicitly supplied exact ordinary formulas can be connected in a given unary number of elementary moves**, with exactly constant product count and unordered terms, over F₂ or with every physical integer factor coefficient in {-1,0,1}. This is a fixed-endpoint path-length problem, not unrestricted connectivity. Product counts need not be competitive. `SPECIFIED-BINARY-ENDPOINTS.md` gives the binary free-permutation recorder lemma and exact ternary lift; `GRAPH-EMBEDDING.md` gives the isolated ordinary embedding. Li–Guan's published preprint reduction for fixed labelled wires is the machine-synthesis starting point, not claimed as new. The free-output version is needed because formula term lists are unordered.

The companion `TERNARY-REACHABILITY.md` (and the separate F₂ proof) shows that **target-count reachability with only nonincreasing moves** is NP-complete with a unary move bound, even from a locally irreducible input. It applies to true ternary integer coefficients throughout, not just integer coefficients whose values are unbounded. Without a length bound these target-count problems are NP-hard and in PSPACE; no PSPACE lower bound is claimed. `COMPLETION-COMPONENTS.md` gives a distinct algebraic obstruction at fixed count: scalar parameter changes in a completion require touching at least nine products and give different graph components within a polynomial family of exact ordinary formulas (fixed physical coordinates). These are local-move results, not ordinary rank or exponent improvements.

## Replay (Python standard library)

```
set -o pipefail
python3 -B specified_endpoint_fixture.py | cmp - specified-endpoint-replay.json
python3 -B strict_ternary_fixtures.py | cmp - strict-ternary-fixtures-replay.json
python3 -B small_reserve_paths.py | cmp - small-reserve-paths-replay.json
python3 -B small_alphabet_stencils.py | cmp - small-alphabet-stencils-replay.json
python3 -B binary_ballast_extension.py | cmp - binary-ballast-extension-replay.json
shasum -a 256 -c SHA256SUMS
```

The 14×14 fixture has one source and two explicit endpoints at 41,400 products and a 13-move limit: the first passes by an exact ternary route, the second is excluded by the parity-path theorem. The verifier directly checks each of the 7,529,536 Brent coefficients of all three endpoints and 2,925 local coefficients along the positive path. It uses no numerical tests. The 13×13 ternary/binary ballast verifies 4,826,809 coefficients per field with 32,941 products, and the small padding and hidden-reserve certificates test the literal ternary positive witnesses. The underlying integer certificate files referenced by the proof are in the sibling `monotone-reach-review` package. Prepared locally for coordinated proof review only.
