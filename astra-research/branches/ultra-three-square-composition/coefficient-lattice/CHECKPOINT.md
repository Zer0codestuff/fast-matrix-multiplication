# Coefficient arithmetic checkpoint

Three exact results are kept separate from historical record claims.

1. `COEFFICIENT-LATTICE-DESCENT.md`: fixed-algebra all-ring descent from finitely many prime-local number-field charts; local-global equality for asymptotic split rank over Z versus mixed-characteristic valuation subrings of Qbar. The Laurent version uses central polynomial extraction; the exact square version retains O(r^L) arithmetic after a one-time primitive-scalar output correction. The flat coefficient-variety criterion and the fixed integer order argument were independently proof-checked. The two Strassen fixtures establish the distinction from a finite-free model of the original nonmonic coefficient relation; they are not improved Strassen ranks.
2. `PRIMITIVE-NONMONIC-QUOTIENT.md`: remove the power of any primitive polynomial by an exact integer-linear left inverse on bounded coefficients. The replay verifies 64 polynomial Brent identities in a deliberately nonmonic chart, 45 left inverses, and 18 noncommuting ring cases.
3. `ramified/RIGID-VERTICAL-CHARTS.md`: six pinned native 4x4/47 points and one smooth 4x4/48 chart are genuinely vertical characteristic-2 completed Brent schemes. The standalone row-based checker replays 28,672 Brent positions and full tangent/carry witnesses. This excludes every integral lift of those reductions under arbitrary ramification; it does not exclude other reductions or poles. A separate exact quadratic-ramified scout rules out fixed-direction one-ghost second-order jets on 846 native pairs and 38,916 cross-native pair cases. These are restrictions on source families, not ordinary-rank lower bounds.

The local Laurent crop subfolder is a negative benchmark for the two specified source tapes. It does not improve the earlier native Laurent rank-20 3x3 bound. The older 2.75518 monic/P4 guarantee belongs to its explicit profile framework; it is not a global division-free bound.

Replay from this directory:

    python3 -B replay.py | cmp - replay.json
    python3 -B replay_fixed.py | cmp - replay-fixed.json
    python3 -B primitive_quotient.py | cmp - primitive-quotient.json
    python3 -B ramified/verify_vertical.py | cmp - ramified/verify-vertical.log
    shasum -a 256 -c SHA256SUMS

`ramified/verify_vertical.py` uses only files in this folder tree. The Ramified exploratory scripts and Laurent crop readers also use known local pinned sources in sibling branches. The package is private and was not published or pushed.
