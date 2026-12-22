# Correct-rounding transfer to dense thin and other integral compilers

Local corollary; no new exact-rank or exponent claim. Builds on audited actual scalar anti-midpoint/certification and positive absolute-path arguments. Ordinary-floating main plus rare exact fallback is a different target from exact fixed-point products with extended integer words.

## Transfer lemma

For a fixed family of selected dot products of width w, suppose integral bilinear circuits are given at both widths w and 2w, with arithmetic counts S_w,S_2w, paired ranks r_w,r_2w, and all input/output sizes and absolute subpath norms polynomial in a dimension parameter N. Coefficients and exact reference intermediate magnitudes on bounded inputs are polynomial in N, and circuits use one paired layer with fixed integer linear maps (any fixed data-independent coefficient preprocessing may be precompiled). Then for p≥C log N:
1. Coarsen stored inputs to a common dyadic half-grid G. Choose O(log N) guard bits b above every exact integral coarse wire magnitude. All pregates at width w are exact at p, all products exact because both pregates fit half the mantissa, all decoder wires exact on G² as in b51c99fa….
2. One balanced width-2w ordinary p-bit call computes both omitted terms T(X_L,Y_H)+T(X,Y_L) with absolute error N^O(1)u^(3/2). Its own input sizes O(N^C u^1/4) suffice by homogeneous path bounds. Add an exact central TwoSum of coarse and cross result.
3. Certify the rounding cell, else exact dot fallback. Same bounded-variation independent stored input smoothing law and scalar quantitative anti-midpoint bound per requested dot (mask geometry irrelevant to this probability). With p threshold enlarged the expected exceptional exact work and product count are o(E). Thus always correctly rounded on bounded stored dyadic input, O(S_w+S_2w+input_size+E) expected ordinary-float/bit work, r_w+r_2w+o(E) expected paired count. Main operations are all p-bit ordinary no-FMA; no bit count for every p-float arithmetic word beyond stated model. p-dependent split/scale, exponent access and verification branches are deliberately outside the fixed-architecture numerical lower. Width not an exact-rank claim because rounded target is approximate computation plus certification, not a shorter rank decomposition.

This is conditional on polynomial subpath bounds, not implied by an O(S) arithmetic count alone. Integral coefficients, **not merely a formula over Q with non-dyadic scalars** are needed for the half-grid exactness as stated. For circuits computing an integral multiple, a separately justified exact round/division can sometimes recover the coarse tape; no blanket claim here.

## Dense thin concrete family

Use [Uznański pinned strict-gap integral construction](https://raw.githubusercontent.com/izulin/thinmatmul/e922bf6c181bb0025560e58036aafc817cf1a327/main.tex), th:scalar/th:rank with sides N^a,N^b and β<ab/(a+b), all a,b,β fixed. Width 2w for w≤N^β stays strictly below the threshold (its extra bit is absorbed by the fixed gap). This is the **same Uzn fixed-gap compiler** whose polynomial all-wire/subpath norm was audited in a4efaba2…; constants depend on the fixed aspect/gap, not N. Write E=ceil(N^a)ceil(N^b). Arithmetic S=O(E) and paired ranks each E+o(E). The input size (N^a+N^b)w=O(E) since β<min(a,b). The transfer therefore gives:
```
  Always correctly rounded dense thin stored-input products;
  expected O(E) work and 2E+o(E) actual paired products;
  ordinary p-bit no-FMA main, p≥C_{a,b,β} log N;
  bounded independent uniform or polynomial-smoothed stored data.
```
In particular square outside dimensions, dense N×N^β×N for every fixed β<1/2, not just the extremely thin affine private-gate subfamily. Bounds target the selected/dense thin outputs, not the unrestricted square N×N×N exponent.

## Prior and fair comparator

Ziv-style verification and Kulisch-style integer fallback are standard, and [the same Uznański source's exact fixed-point Word RAM appendix](https://raw.githubusercontent.com/izulin/thinmatmul/e922bf6c181bb0025560e58036aafc817cf1a327/main.tex) already gives one exact modular pass when common-scale words fit the appropriate limb model. Classical [Demmel–Dumitriu–Holtz–Kleinberg](https://arxiv.org/abs/math/0603207) establishes normwise stability of broad fast matrix multiplication families; this stronger numerical correctness is on random-smoothed stored data with a verification/fallback architecture, not a new unconditional stability assertion. The specific distinction is use of only conventional p-rounded floating arithmetic in the main passes, guaranteed correct rounding by exceptional fallback, and sharp expected arithmetic scaling. Same initial-generation caveats as the exact compiler. No claim to outperform extended-integer implementations or any fixed hardware benchmark.
