# C1207 — characteristic-free completion of the width-three physical rank-two mask

This supersedes only C1200's characteristic-zero scope. **For every field K, the geometric border rank over its algebraic closure of 2×2 times 2×3 with `Y_11+Y_22=0` is 9.** Same for every equivalent rank-two long-input hyperplane. This is not an ordinary nine-product claim and is separate from known full width-three border 10 and rank-one corner bounds.

The 9-term upper already replays over the integers: delete the rank-two term in the BCLR 10-product full-width tape after imposing its coefficient zero, then use an integral physical change to send the relation to `Y_11+Y_22=0`. All other coefficients have the required Laurent cancellation, so reduction in every characteristic is direct. Lower still uses the projectively proper degree-(1,1) and joint degree-(1,1,1) incidence of C1200, hence ordinary Borel fixed point over any algebraic closure. Borel invariance necessarily implies invariance under the differential of each physical raising root even in characteristic two or three; the computation uses only this necessary condition, not a reconstruction of a root subgroup from its differential. The torus decomposition uses characters of the algebraic torus over the closure, not the finite set of rational points of a finite-field torus; distinct integer weights do not merge modulo p.

## Rational pivot exception certificate

`verify_C1205_trace_mask_characteristic_exception_primes.py` SHA 01b9586b… redoes the compatible-envelope proof with exact rational row operations on each **total weight** block, **without** the optional mod-1009 rejection used in C1200. Track the numerator and denominator of every nonzero rational pivot in the quotient/envelope generation, weight-block constraint ranks, and final footprint ranks. The script records **16,732** such pivots; every numerator and denominator has absolute value ≤3, and the complete exceptional set is `{2,3}`. Its final exact output `C-FMM-1205-WIDTH3-TRACE-MASK-BAD-PRIMES-EXACT.json` SHA 60d4fb9a… rejects all candidates. Thus for any other characteristic every chosen pivot remains a unit. The same row operations can be repeated after reduction: earlier zero entries remain zero, selected nonzero pivots remain nonzero, quotient frames and allowed inverse-image dimensions specialize, and all final ranks and dimension contradictions hold. Memoized duplicate row-space keys in the rational computation may merge after reduction, which does not invalidate retaining them as duplicate independently valid envelopes. No classification of arbitrary solutions by just testing a few finite fields is made.

## Direct modular proofs for 2 and 3

Use `verify_C1201_trace_mask_weight_block_acceleration.py --p 2` and `--p 3` (script SHA 9644d415…, imports C1200 standalone bd53fb03…). All quotient and footprint ranks are now taken exactly in the indicated characteristic. The necessary group-theoretic argument is still over the algebraic closure; canonical *envelopes* are defined over the prime field and their dimensions over the closure are the same. In particular no restriction of an actual chosen pair subspace to the prime field has been assumed. The relaxed envelopes and exact refinements are:

| Characteristic | AB×AC×BC relaxed allocations | Final enlarged triples needing exact footprints | Survivors |
|---|---:|---:|---:|
| 2 | 13×74×271 | 25 | 0 |
| 3 | 8×20×104 | 13 | 0 |

Authoritative local outputs: `C-FMM-1201-TRACE-MASK-BORDER8-CHAR2.json` SHA 55d4861c… and `C-FMM-1201-TRACE-MASK-BORDER8-CHAR3.json` SHA 3be34194…. Independent mod-5 and mod-7 sanity checks have the char0 12 refinements. A rank-one-mask negative control retains 947 relaxed tuples under the same pair-stage test (as it must not exclude known border eight); it is not part of the proof for rank two. No unsupported novelty, exact-rank, or outward disclosure inference is made.
