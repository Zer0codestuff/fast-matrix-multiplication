# Exponential additive copy gap for exact shared-leg separation

Separating many matrix-product sectors that share one input bank can require exponentially more **source copies** over the integers or F₂ than over Q, even with arbitrary two-sided linear maps in each sector. For M sectors write q=2^(M−1). At the half-residue widths n=cq+q/2, rational coefficients attain the exact copy count 2n−c, while integer or F₂ coefficients need at least √(q/18)−1 additional copies. For 32 sectors the exact displayed inequality implies at least 10,923 extra copies. This exponential statement is additive in M; it is not an exponential multiplicative ratio.

- [Exact gap and proof](GAP.md): rank puncturing controls all binary weight excesses; Fourier Parseval then forces extra copies.
- [Exact copy bound and equality](CARRIER.md): an all-field lower bound, weighted subset-dictionary rigidity when the real bound is attained, and a complete rounded-bound criterion over F₂ and Z.

The results are for the stated **exact shared-first-leg wrapper**, not for unrestricted ordinary square multiplication, Laurent/border algorithms, or a global exponent. The proofs compare the known binary distance bound, existing two-query dictionaries and primary shared-leg degeneration constructions in the relevant sections.

## Replay

```sh
set -o pipefail
shasum -a 256 -c SHA256SUMS
python3 -B verify_carrier.py | cmp - carrier-replay.json
python3 -B verify_gap.py | cmp - gap-replay.json
```

Both Python programs are standalone and use only the standard library. The native and rational fixtures are checked coefficientwise; the general lower bounds are proved in the accompanying notes.
