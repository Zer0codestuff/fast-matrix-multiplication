# Coefficient growth in 313-product 7×7 by 7×9 multiplication

This branch studies the growth weights in the normwise roundoff model of
[Ballard et al.](https://doi.org/10.1137/15M1032168). The main finding is the
[finite-memory obstruction and proof](FINITE-MEMORY.md). No multiplication
count, asymptotic time exponent, or measured runtime/accuracy improvement is
claimed. Checks use ordinary matrix multiplication only.

**Direct Wells comparison.** Every per-node positive diagonal scaling and coordinate relabeling of the original Wells 313 factors has coefficient-growth base at least 7871.81653. The following explicit ternary controller is more than 12.446 times lower in this asymptotic error-bound coefficient, not in measured error. See [the matched global comparison and independent replay](WELLS-COMPARISON.md).

**Fixed rank-313 witness.** A ternary factor change followed by a fixed
63-state row/column permutation rule gives a coefficient-growth base between
631.34157 and 632.43251. The exact unrestricted optimum for these factors is
39761/63 ≈ 631.12698; no finite rule attains it. The verified upper bound is
less than 0.21% above that limit, and well below the stationary factor 1585.
The matched rank-314 reference gives a smaller stationary-schedule-adjusted
bound on this measure, despite one extra product.

| quantity | ternary 313 | ternary 314 control |
|---|---:|---:|
| Original one-level stationary factor | 2151 | 4697 |
| Best one-level factor among initial search runs | 1441 | 1399 |
| Stationary factor of the specific mean-optimized base | 1585 | 1585 |
| Mean-optimized fixed base: direct additions, no reuse | 4435 | 4301 |
| Ideal unrestricted exponent base, fixed mean-optimized factors | 39761/63 | 37269/63 |
| Certified lower on explicit controller (outward rounded) | 631.34157 | 591.81454 |
| Certified upper on explicit controller (outward rounded) | 632.43251 | 592.72506 |
| Separate two-level-only peak, optimizing outer/inner independently | 940537 | 858297 |

Do not square an asymptotic bound to predict a two-level peak. The all-depth
inequality has a finite prefactor, and the two-level-only rule is different.

## Portable two-file certificate

Copy `ternary313-controller.json.gz` and `verify_bundle.py` anywhere and run:

    python3 -B verify_bundle.py

No original repository, build, packages, or network is required. The bundle
contains all three factor arrays, sparse controller shifts and the exact
all-depth upper bound. The checker independently verifies the full tensor and
the componentwise transfer inequalities. Uncompressed bundle SHA-256:
`2e1f59e57d326035db68907d44bfc081f4f1048dc13ee9c8f768a46eb0f80e9f`.

## Inputs and exact checks

replay.py reads the pre-existing owner-pinned A255 ternary factors (digest
checked), or independently expands signed gates of the A257 comparison DAG
for the 314 control. The evaluation uses all 194,481 tensor coefficients in
the 49×63×63 trace convention, arbitrary integer arithmetic, and rejects
even one mismatch. The search applies physical unimodular shears or bilinear
pair flips with a common factor. Reflection swaps the two equal sides and
transposes all three matrices; output and input coordinate convention are
unchanged. Each final certificate records all moves and both factor digests.
The rules reported here all retain coefficients −1,0,+1.

## The finite controller

Use the cyclic output-index group G=Z₉ × Z₇ (stored order: output column
then output row). In state s, apply the translated factor rule; the product r
is computed recursively in state s+h_r. Every output permutation is induced
by an ordinary permutation of the left-input rows and right-input columns.
There are 63 states, but only one shift h_r to store per product. The digit
transfer is M_x[s,s+h_r] += c(x+s,r). Its column sums are translates of
Σ_r c(g−h_r,r). phase.py checks all 63 exact transfer matrices against the
closed form, every row/column sum, and the actual peak at depth two.

envelope.py enumerates all output triples up to a common translation and
certifies 1ᵀ M_a M_b M_c ≤ λ 1ᵀ M_b M_c componentwise. Peeling off the
first matrix of any longer product proves the all-depth exponential upper
bound λ (finite constant for the remaining two factors). For 313 the exact
λ is 253432147/400726. For 314 it is 206775691/348856. Repeating a
specified two-digit word gives a lower bound, certified with a positive vector
and exact componentwise ratios. Every finite state is reachable from state 0,
so a lower rate attained elsewhere also bounds the maximum at this root.
moments.py independently checks the synchronized second-moment quotient,
its first two powers against direct output words, and its strict separation
from the forbidden rational eigenvalue in FINITE-MEMORY.md.

Replay (Python standard library, no compilation/network/writes needed):

    python3 -B replay.py --verify meanreflect313.json
    python3 -B replay.py --verify meanreflect314.json
    python3 -B phase.py --verify phase313.json
    python3 -B phase.py --verify phase314.json
    python3 -B envelope.py --verify envelope313.json
    python3 -B envelope.py --verify envelope314.json
    python3 -B moments.py --verify moment313.json
    python3 -B moments.py --verify moment314.json
    python3 -B mix.py --verify nested313.json
    python3 -B mix.py --verify nested314.json

To rerun the exploratory searches, compile campaign.cpp, phase.cpp and mix.cpp
as C++17 programs of the same stems in this folder. The JSON witnesses, not
compiler-specific PRNG/shuffle order, are the portable reproducibility target.
To review only the arithmetic claim, no matrix search or software is necessary.

## What happened in binary32

At two recursive levels the product shape is 49×49 by 49×81. float32.cpp
runs two small exact-integer sanity matrices and 48 other fixed-seed cases
(12 each: uniform signed, broad magnitude range, alternating near-one, and
sparse with a small background). Inputs are binary32-exact integers; the
reference computes all dot products exactly in signed 64-bit integers.
The two fast variants use identical pairwise summation trees and the same
base factors. The direct comparator uses ordinary sequential binary32 dot
products; FMA is disabled throughout. The outcome is maximum absolute error
across the entire output, not speed or a componentwise guarantee.

| fixed kernel | phase wins vs stationary | losses | median paired error ratio | direct beats both phase and stationary |
|---|---:|---:|---:|---:|
| 313 | 37/48 | 11/48 | 0.8221 | 48/48 |
| 314 | 42/48 | 6/48 | 0.7521 | 48/48 |

The two small-integer sanity cases per kernel are exact and excluded from
the comparison. This is a finite benchmark with controls, not evidence that
the permutation rule always helps; in particular, it lost on some of the
tested inputs and did not outperform classical summation here.
Reproduce on an IEEE binary32 C++17 implementation:

    c++ -O3 -std=c++17 -ffp-contract=off -fno-fast-math float32.cpp -o float32
    python3 -B trials.py --verify trials313.json
    python3 -B trials.py --verify trials314.json

A bounded equal-factor flip annealing follow-up found no decrease in 313 total
mass and decreased the control mass by 8 on its tested seed. It was not used
to alter the committed matched finite-controller comparison above. See
basin.py, basin313.json and basin314.json.
