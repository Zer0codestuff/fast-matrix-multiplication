# Tensor-power activation and catalyst size

The first checkpoint's [overview](OVERVIEW.md) gives the underlying fixed-resource classification. Under saturation of two outside variable modes, arbitrary direct sums of rectangular matrix products convert by a border restriction if and only if a single integer matrix matches the two ordered widths and outer multiplicities. Every permitted conversion then has an exact coordinate map. See [the full proof](FULL-TRANSPORT.md).

Here are the additional results:

| Result | Exact scope |
|---|---|
| [Small self-activation example](TENSOR-PARITY.md) | Three ordinary 7×7 calls cannot produce the six independent width-(2,2,3,3,5,6) products, each with seven rows. The tensor-square conversion works in nine 49×49 calls. At this saturated budget, conversion works at every even power and no odd power. |
| [Any power period](TENSOR-PERIOD.md) | An explicit pair whose saturated conversion works exactly at the multiples of any prescribed m≥2. |
| [Any power threshold](TENSOR-THRESHOLD.md) | An explicit pair whose saturated conversion works exactly for all p≥m, for any prescribed m≥2. |
| [Two-generator activation profiles](TENSOR-SEMIGROUP.md) | For any coprime d,e≥2, an explicit pair works exactly at exponents dx+ey (x,y≥0). For generators 3 and 5, precisely 1,2,4,7 fail. |
| [Minimum catalyst size](CATALYST-ORDER.md) | For every m≥2 there is a pair whose first activation power is m and whose smallest direct sum of ordinary matrix-product tensors that can act as a catalyst also has exactly m summands, even for border competitors. |
| [Arbitrary tensor catalysts](CATALYST-COMMUTANT.md) | For exact conversion, the catalyst’s semisimple commutant quotient must have at least m simple factors. Both outside dimensions have a sharp residue-orbit lower bound in the full-orbit case. The border proof for arbitrary catalysts assumes the catalyst commutant has no radical. |

Positive constructions use ordinary products and impose no approximation. The proofs work in every characteristic. The tensor-factor catalyst is not a free auxiliary call. These results do not lower scalar tensor rank, measure speed, establish a new exponent, or assert priority over the literature.

Run all exact replays from this directory:

    python3 -B run_latest.py
    shasum -a 256 -c LATEST.sha256

The scripts require only the standard library. The earlier overview and its manifest remain a reproducible snapshot.
