# E09–E10: deterministic five-coordinate LITA restriction transfer over ℚ

No publication. This is exact tensor rank (upper bounds), not border rank or commutative scalar multiplication. Nothing here proves optimality or a new exponent.

## Checked constructions

| Format | LITA square then ordinary cropping (upper bound) | Existing first-two-cut theorem then plain cropping | Scoped prior closure (strict / permissive) | Five transported cuts | After 3 + 2 + 2 final eliminations |
|---|---:|---:|---:|---:|---:|
| ⟨29,34,34⟩ | 16,766 | 16,493 | 16,425 / 16,286 | 16,092 | **16,085** |
| ⟨31,36,36⟩ | 19,648 | 19,359 | 19,340 / 19,207 | 18,935 | **18,928** |
| ⟨33,38,38⟩ | 22,842 | 22,537 | 22,537 / 22,537 | 22,090 | **22,083** |

The first two columns are formula-derived upper bounds, not asserted to be tight counts for a particular choice of a zero-setting restriction. The original LITA square formula is the pinned `khoruzhii/lita` revision `1486ce42b393f689f509ecd79717f8bc98a9d57b`. The original FMM project's `primary.md` already establishes the parametric counts R(2d)−7d and R(2d)−16d−1 for one and two deletions. Its finite existing 5-cut recipes cover d=13,14,15,16. Those four recipes contain the final reduction patterns already; the new part is identifying and verifying a deterministic transport to d=17,18,19. No full-size rank search is being counted as an independent discovery of seven identities.

Closure: minimum obtained by fixed-point axis block splits, coordinate cropping and tensor/Kronecker products, with every intermediate dimension bounded by 44. It uses the dated primary source snapshots from `.local/ref/renew`, the 55 original exact FMM schemes, the LITA square and two-cut formulas, and field-admissible published bounds. The strict run restricts indexed leaves to characteristic-zero noncommutative records, including integer and dyadic leaves where admissible; the permissive run additionally admits some field-unclassified names (to give the comparator the benefit of the doubt), and neither admits the explicitly commutative cited formulas or border-rank rows. No exact matching format was found in the direct Perminov, Lille, Digest or Solven/Q inputs. Results are scoped to this source set and operations; no global record claim. See `compare_transport_closure.py`, `preceding-closure-44-{strict,permissive}.json`. The indexed public primary sources include [Perminov](https://github.com/dronperminov/FastMatrixMultiplication), [Lille](https://fmm.univ-lille.fr/), [MatMulCatalog](https://github.com/solven-eu/matmulcatalog), and [Hopcroft–Kerr, 1971](https://epubs.siam.org/doi/10.1137/0120004). The Hopcroft–Kerr ceiling formula has also been checked in the primary publisher's abstract. Commutative-only ranks that look much smaller are not eligible as multiplication-tensor decompositions.

| Format | All coefficient equations | Violations | Noncommutative block trials | SHA-256 (uncompressed factors) |
|---|---:|---:|---:|---|
| 29,34,34 | 1,123,858,576 | 0 | 3 | `5ae3a40fdfb9428d472cb7d50191284d3ebf9f12f272235c5eba08d10ef16657` |
| 31,36,36 | 1,614,110,976 | 0 | 3 | `6e8d9d5c6b56d066ad71cc770cbdc0a01e33443746f6b58c3f1ffeb5d6a36f2e` |
| 33,38,38 | 2,270,713,104 | 0 | 3 | `f9304d0dce95ecdc19cc6cdcf21a79ac6093151c5df2072125b3e1329d09bf7f` |

## Mechanism and reproduction

1. `five_cut_transport.py` assigns every term of the pinned square generator an invariant family, vertex tuple (fixed or anonymous), and slot. The five known pivot sets are each unions of fourteen tags; the tags recover the existing sets exactly and supply new pivots in arbitrary d.
2. `five_cut_relation_probe.py` extracts orbit supports from the existing 25×30×30 recipe. This gives fixed supports of 341 and 326 orbit groups for two relations, not coefficients for a new dimension.
3. `python3 -B orbit_dependency_transport.py 17` (also 18 and 19) computes the five exact restrictions; then it solves for the two dependencies on the paired-coordinate orbit rows. It normalizes the pair gauge using exact raw signs. It uses primes, CRT and rational reconstruction to discover coefficients, and checks each recovered exact pair tensor identity in the full coordinate space before canceling its prescribed terms. In between, it replays the original two exact local merges.
4. `.recipe.json` beside each generated `.txt.gz` is a full rational replay certificate with source indices. `five-cut-d*-verification.json` come from the original independent `verify.cpp`, compiled here as `verify_original`, rather than the solve. The original source scheme is read-only.

A stable observed rank polynomial involving m=d−6 is not yet a theorem for every m. The symbolic restriction/certification work is separate from these finite verified files.

## Fourth size and stronger independent closure

Branch D extended the characteristic-zero reference closure to intermediate dimension cap 64 and checked that Orly's winning leaves are rational. With the previous exact FMM schemes and formulas included, the cap-64 reference ranks for the four formats are 16,286, 19,207, 22,537, and 25,977, respectively. The 35×40×40 reference from only external sources is 26,103. The tested fourth format has LITA square rank 26,364, existing two-cut bound 26,043, symbolic five-cut bound 25,573, and exactly verified final **25,566**. Its checked equation count is 3,136,000,000 with no violations and 3 noncommutative block trials. Uncompressed SHA-256: `d8e5a0cb286132ee9b0e962c04f3e22afb1ae0d40a5086fb776f201fab272e80`. Savings against the independently audited cap-64 FMM-inclusive closure are **201, 279, 454, 411** respectively. The cap-44 outputs in the preceding table remain preserved verbatim as experiments with more conservative source labels. `E11-symbolic-five-cut-proof.md` supplies the exact parametric proof for the five-cut stage.
