# Tighter signed-roundoff certificates for seven-product Strassen

**Certified base for the unchanged two-state mask-19 kernel: below 7.463644.**

This campaign sharpens the proof in
[ultra4-switched-roundoff](../ultra4-switched-roundoff) without adding
arithmetic. The usual fully switched unsigned coefficient measure retains
base eight. The quantities below are bases in fully rounded max-norm
**forward-error bounds**, not lower bounds on actual error, runtime results,
or new multiplication counts.

## Controller and changes tested

All kernels have seven products per node. In mask 19 the state is a bit;
flip it after zero-based product 0, 1 or 4, using the factor ordering
in the checked Strassen tensor. A state of one applies the right-input
and output column swap; state zero applies the ordinary algorithm.
This is the same two-orientation class analyzed in the preceding branch,
with a different balanced choice of products. For these fixed factors
the unsigned transfer has column sum eight at every digit and gives
12·8^(L−1) at depth L, just as in mask 13.

A larger finite search permits two more optional permutations inside a
fixed periodic macro: an inner-index swap, and simultaneous row/column
swaps. They are selected by the previous rank-product index, with
no added signed arithmetic. Both preserve the unsigned heavy/light
pattern. The zero-extra policies are the unchanged two-state kernels
above; they do not carry a period/reset bit during calculation. Only
the analysis groups several levels. Every tested orientation is an
exact matrix multiplication tensor, checked coefficient by coefficient.

## Verified controls and bounds

| Signed Gram certificate | Switch mask | Proof-group depth | Per-original-level upper |
|---|---:|---:|---:|
| Uniform triangle proof from prior branch | 13 | 6 | <7.748129 |
| Numerical diagonal candidate, exact PSD check | 13 | 3 | <7.658216 |
| Extra branch-specific permutations in first interior level | 13 | 3 | <7.629536 |
| Same branch permutations + independent rank-path weights | 13 | 3 | <7.602204 |
| Optimized diagonal with no extra permutations | 13 | 4 | <7.578197 |
| Optimized diagonal with one extra-pair layer | 13 | 4 | <7.566884 |
| Optimized diagonal with no extra permutations | 19 | 4 | <7.506884 |
| Optimized diagonal and independent rank-path weights, no extra permutations | 19 | 4 | <7.480823 |
| Optimized diagonal with no extra permutations | 19 | 5 | <7.463644 |

The column-sum trace and roundoff constants are carried in each individual
witness. A finite exact sweep of all 16,384 choices for the two optional
bits per rank path at depth two did not beat the existing equal-weight
triangle certificate for mask 13 at that depth: 1,024 policies tied, of
which 64 retain the optional rank-pair symmetry. The exact census replays
with `c++ -O3 -std=c++17 synth.cpp -o synth` and `./synth 2 sweep`. This scout says nothing
about PSD optimization or longer switch patterns. The narrower low-depth
walks with altered permutations were exploratory, not exhaustive.

## Numerical discovery, exact proof

A floating log-determinant standard interior-point search proposes each
diagonal majorizer. An optional balancing stage tunes each macro path’s
analysis weights with an approximate semidefinite dual gradient. These
numerical results are not trusted as certificates; only the fixed rational
weights and diagonals are saved and replayed.

For the small blocks, verification builds the rational signed Gram G
and clears denominators. Fraction-free elimination certifies every
principal pivot of D−G is positive. For larger blocks a different,
faster, exact-integer checker uses a residual proof:

1. Let M=D−G. Python computes floor(2^44 M) exactly, entry by entry;
   thus each true entry lies in a rigorously known dyadic interval.
2. C++ computes a floating Cholesky candidate for the dyadic midpoint
   matrix minus δI with δ=2^-18. It rounds the entries of this lower
   factor to signed integers Q scaled by 2^30. That factor is only a
   proposal and no claim depends on numerical Cholesky reliability.
3. The checker recomputes Q Qᵀ with signed 128-bit integer accumulation.
   For each entry it bounds its difference from M−δI by using
   the exact floor and one extra dyadic unit. The accumulated maximum
   row bound must be strictly below δ. Hence E=M−δI−Q Qᵀ/2^60
   has ||E||₂≤||E||∞<δ, by symmetry. Then M is positive definite.
   The numerical floor, factor and dimension bounds in the code keep
   every product and row accumulation well inside the integer range.

Both methods agree on the unweighted four-level mask-19 certificate.
The strongest four-level weighted certificate passed all 128 exact residual checks.
Its trace caps are 78296117/25000 and 6263611/2000, and the two
perturbation constants squared are 1178597099/276250000 and
400000000000/93758013063 (<(21/10)^2). The five-level witness passed 256 exact residual checks and gives
trace caps 2316049133/100000 and 2316118983/100000. Its squared encoder
perturbation constants are 25155/3076 and 1000000000/122282121.
The smaller four-level squared constants make its explicit binary16
higher-order bound in the next paragraph a useful, independent trade-off.

The resulting
convex proof plugs into the established state-dependent diagonal tensor
weights, with output and input roundoff controlled over the actual
unmodified operation paths. Lowering a diagonal trace does not secretly
assume that finite-precision operations make the same rounding choices.

At binary16 unit roundoff or finer (conditional no underflow/overflow),
the rigorous bound including higher orders in the rounding parameter has
effective exponential base <7.52. Indeed, the four-level growth base is
<7.481, and putting ε≤1/2048 and K_U,K_V<21/10 into the previous
formula is bounded above by

    7.481 (1+ε)^2 [1+(21/10)((1+ε)^4−1)] < 7.52.

This follows by replacing the actual exponent 1/2 of the bracket by 1
and then checking the right endpoint with rational arithmetic. The
calculation does not imply practical deep binary16 multiplication.

## A lower certificate for the exact optimization class, not for true error

For mask 19 and groups of four, the side-by-side diagonal Gram framework
using all possible positive path weights has base strictly greater than
**7.437360** if one bounds the trace transfers by worst single-word column
sums. This is **not** a lower bound on observable roundoff, nor on
different proof techniques or deeper groups.

To see it, fix one exact output word and one terminal state. Choose
rational dual vectors X_i (left) and Y_j (right), each of norm ≤1
as checked by an integer sum of squares. Their ordinary correlation
matrices are PSD with diagonal ≤1. For a trace certificate D_U of the
left Gram at any positive per-path weights a_r,

    tr D_U ≥ Σ_r a_r ||Σ_i u_{ri} X_i||₂²,

and similarly on the right with reciprocal a_r. Add both start states
into the chosen terminal column. Cauchy–Schwarz bounds the square root
of the product of those two summed traces from below by the sum of
||Σ_i u_{ri}X_i||₂ · ||Σ_j v_{rj}Y_j||₂ across the nonzero paths.
The exact rational certificate rounds each square root downward using
integer square root. Positive path weights have disappeared; hence
the lower remains valid even when they are chosen arbitrarily.
The stored certificate uses the fixed output word 0011 and terminal
state 0. No floating calculation is required to verify its dual bound.

## Reproduce

    python3 -B optimize.py 4 19 --verify
    python3 -B dual.py sdp_4_19_0_0_0-balanced40.json.gz 4 19 --all --verify

For the optional fixed-point residual verifier:

    c++ -O3 -std=c++17 residual_pd.cpp -o residual_pd
    python3 -B optimize.py 4 19 --fast --verify
    python3 -B optimize.py 4 19 --balance=40 --fast --verify
    python3 -B optimize.py 5 19 --fast --verify

The certificate input data are the fixed output-word/rank-path factor
rules, not an external optimizer or a black-box claim about roundoff.
