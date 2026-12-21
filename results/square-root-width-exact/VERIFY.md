# Scope and reproducibility

The proof in README.md is asymptotic. The small executable fixtures
check its exact identities and arithmetic implementation, not a giant
endpoint circuit at the asymptotically chosen size.

Replay, no dependencies beyond Python 3:

```sh
set -o pipefail
shasum -a 256 -c SHA256SUMS
python3 -B verify.py | cmp - VERIFIED.json
python3 -B verify_exact_tape.py | cmp - EXACT-TAPE-VERIFIED.json
```

* verify.py checks 53,673 exact localized-weight coefficients, including
  very large signed origins, short and long reader windows and retained
  coordinates near periodic boundaries. It also verifies 23,605 ordered
  source coefficient pairs in 307 integral split charts, including
  genuinely nonzero permissible mixed blocks; 720 full two-coin
  macroblock trajectories; exact Taylor coefficients through fifth
  order; and 47 prime-power root identities.
* verify_exact_tape.py builds two genuinely different integer-cleared
  root charts for a polynomial seed with an explicit higher-degree
  leakage term. Separately apply the evaluated factor matrices along
  the two tensor axes and check 1,824 such coordinates against direct
  products. Check all 4,096 Brent coefficients of the square side
  four fixture after each chart and again after the integer Bezout
  combination; this deliberately tests the compilation, not a rank
  record for side four.

Independent read-only review prior to pinning: One reviewer checked local
guard/normalization, order and fixed-prefix mixed-triangle use against
the primary Appendix E. A second reviewer checked the pathwise gain table,
off-state recurrence, rare-event measure, and bundle/tiling budget
and reproduced the first replay. A third reviewer checked
the seed budget, common initial root lengths and nonaligned report
handling at group boundaries, degree composition, one-time extraction
and prime-power native descent, then checked the arithmetic-work
upgrade and coefficient bit-size route. The small sharpened log-budget
variant retains the same ledger with explicit constant slack.
