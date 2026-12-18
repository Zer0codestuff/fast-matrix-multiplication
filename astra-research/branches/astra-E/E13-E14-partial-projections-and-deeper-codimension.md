# E13–E14: invariant partial oblique projections extend the rational families

Assume the even pinned LITA square identity. Put `n=2d`, `m=d−6`, and `R(n)=(n³+9n²+17n+12)/3`. The formulas here are exact rational tensor-rank upper bounds, valid for each integer d≥13, and do not count as additional E12 eliminations unless separately shown compatible.

## Sixth, seventh and eighth cuts

| Step from E11 | Tensor shape | New terms removed | Resulting uniform upper bound |
|---|---|---:|---:|
| Sixth on role 2 B_L, full invariant fill | ⟨2d−5,2d−1,2d⟩ | 15+2m | R(2d)−41d−14 |
| Sixth on role 2 A2, just restrict and prune | ⟨2d−5,2d−1,2d⟩ | 19+5m | R(2d)−44d |
| Sixth on role 2 A2, partial invariant fill | ⟨2d−5,2d−1,2d⟩ | 31+5m | **R(2d)−44d−12** |
| Sixth on role 0 A0, partial invariant fill | ⟨2d−6,2d,2d⟩ | 46+4m | **R(2d)−43d−33** |
| From role 0 A0, seventh on role 0 A1 | ⟨2d−7,2d,2d⟩ | 58+3m | R(2d)−46d−73 |
| Then eighth on role 0 B1 | ⟨2d−8,2d,2d⟩ | 63+3m | R(2d)−49d−118 |

A partial fill constrains only selected coordinates in the free deleted row/column and sets all other coordinates of that row/column to zero. This preserves the tensor exactly by the same contraction argument as the original oblique fill. Crucially, a partial fill can use a fixed subset of columns even when there are not enough eligible unary pivot orbits for a full `S_m`-equivariant fill. For the strongest cuts above the pivot block is 12×12, acts only on fixed coordinates, and its rational inverse has no denominator zero in the domain. The full-transform case instead uses the usual 14×14 and 2×2 blocks. All stated killed orbits have zero or one ordinary label, so summing their multiplicities is exact. The sixth A0, sixth A2, seventh, eighth certificates check 5,992, 5,376, 6,360, 5,940 coefficient equalities respectively in Q(m).

Numerical rank scouted modulo a prime only proposes candidates. A rank claim above is accepted solely after proving all selected vanishing coordinates symbolically over Q(m). Candidate tags and column subsets are in `six-cut-partial-scout-d9.json`; `partial-chain-d9-from0-stage{7,8}.json` cover the deeper candidates. Symbolic checker `six_cut_partial_symbolic.py` handles either sixth branch, and `partial_chain_symbolic.py` checks the multi-cut sequence. Exact certificates are `six-cut-partial-symbolic-certified-{0-00,2-02}-col.json` and `partial-chain-{7,8}-choice0-certificate.json`.

## Scope and finite witnesses

Use `six-cut-closure-64.json`, `partial-chain-closure-64.json`, and `parametric-family-range-cap64.json` for comparisons. They are scoped to the prior public and local Q/Z sources and the bounded cap64 crop/split/product closure; they do not prove global records. The 7- and 8-cut bounds do **not** beat this comparison at d=17–20; keep them separate from the verified sixth-cut improvements.

* A0, d=19: **32×38×38 in 21,992**. Exact original verifier: 2,135,179,264 coefficient equations, 0 violations, 3 noncommutative block trials. Uncompressed SHA-256 `d64d07ceb4a004a3df79b40b62ab88fbef7d54e91cc5fcc10f7ddb1ad2fec18a`. The cap64 Q/Z prior is 22,118; including E12 it is 22,083, so the improvements are 126 and 91 respectively. Replay and factors local only.
* A2 has symbolic rank 21,994 at d=19 and 25,472 at d=20, versus the previous capped closures 22,066 and 25,577; including E12 22,066 and 25,566. E12 and C17 compatibility is separately analyzed by branch D, not assumed in these basic certificates.
* A2, d=20: **35×39×40 in 25,472** (cyclic file orientation 35×40×39). Exact check: 2,981,160,000 coefficients, zero violations, 3 noncommutative block trials. Uncompressed SHA-256 `cf77e575ca28ff44b3965473526ff36873faf80369eecc3fbe22eb26b75a732e`.
* Cap64 scoped range d=13..32: E12 improves 12 target formats, A0 improves 6, A2 improves 11, and the 7-cut family improves 3 (d=22,23,25 by 48,3,17). The 8-cut family does not beat this particular comparison anywhere in the range. The E12 and E13 families can update the closure themselves and thereby change subsequent reference values; these counts refer to the same pre-E12/E13 comparator.

Six additional mixed-axis chains were scouted numerically and compared before committing to a symbolic proof. Their candidate formulas did not beat cap64 Q/Z with the previous E12–E14 families included for any d in 13..32. They are retained as unproved candidates in `mixed-chain-candidates-cap64.json`; no rank or improvement claim is made for those extrapolations.
