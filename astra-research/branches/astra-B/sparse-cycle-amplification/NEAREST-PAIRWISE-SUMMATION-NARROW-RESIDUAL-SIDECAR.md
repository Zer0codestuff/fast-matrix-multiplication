# A one-pass residual sidecar makes a regular pairwise tree optimally rounded

On a binary averaging tree with a common leaf grid and its scale doubling at each unnormalized addition level, every gate can remain **a nearest rounding of its own actual inputs**, while every subtree's output is a closest floating-point value to the exact sum of its original stored leaves. It takes one bottom-up signed residual sidecar with O(log m) bits at an m-leaf subtree, and **O(w) total auxiliary bit operations**, not O(w log w), over a w-leaf tree. It needs no high-precision floating addition, extra paired products, or top-down lookahead. For a prescribed final ties-even result, only if the exact target is at a midpoint and the chosen output is odd, fix the final neighbor by one integer-ulp adjustment. The adjusted last result is truly ties-even; the main arithmetic tape itself otherwise never chooses a non-nearest outcome. This strengthens the low-word prepass in df5668fa… for faithful nearest with either tie, and for final exact ties-even with one final possible correction.

The statement is for **consecutively doubled regular grids** (equivalently equal grids in all normalized binary averages). In real hardware one must either know the binade schedule is safe, or guard it and fallback on crossings. It is not generic correctly rounded summation with arbitrarily spread exponents. The only required local digit access during the main pass is the gate's midpoint flag and the signed choice if it is a midpoint.

## 1. Exact invariant and midpoint rule

Let v have m leaves, raw integer input counters K_i, and let Q_v be its stored **normalized average** counter (the same integer also denotes the unnormalized subtree sum in its m-times-larger grid). Store the exact integer sidecar

    R_v = Σ_{i∈v} K_i − m Q_v.

The inductive invariant |R_v|≤m/2 says that Q_v is a closest integer to the exact subtree mean. Leaves have Q_i=K_i and R_i=0. At an internal node of m=2s leaves let a,b be the two stored child counters and c=R_left+R_right. Its own exact target average is
 
    (a+b)/2 + c/(2s),          |c/(2s)| ≤ 1/2.
 
If a+b is even, keep (a+b)/2, the unique nearest integer to the incoming stored average. This integer remains a nearest to the exact target (at a true target midpoint either closest value is allowed here). If a+b is odd, the incoming stored average is a midpoint and the exact target is between that midpoint's two neighbors. Choose upper if c>0 and lower if c<0; if c=0 choose any desired tie parity. Both branches use only a nearest operation on the actual inputs, and give nearest to the exact target. Update the sidecar by
 
    R_v = c + s·(a+b−2Q_v).

The parenthesized term is exactly 0 on a nontie, and ±1 at a tie with sign recorded by its rounding choice. It never requires recomputing a wide integer a+b when the real gate exposes its midpoint flag. The construction is inductive even when two simultaneous true child midpoints pull the parent exact target to a boundary. This is why the intermediate contract is closest-neighbor, rather than a false promise that each intermediate result is ties-even for its unrounded subtree.

At the root, if 2|R_v|=m and Q_v is odd, set Q_v to Q_v+sgn R_v, the even of the two closest outputs; otherwise leave it. This optional final adjustment can be non-nearest to the *already-rounded child average*, but is exactly correct for the requested unrounded stored-leaf sum. It is a single explicit adjustment and is not included in the guarantee about internal nearest gates. For an unconditional constraint forbidding even that final correction, the earlier df5668fa… top-down plan does realize root ties-even with all gates nearest; this note supplies a distinct one-pass tradeoff.

## 2. Linear total residual-bit cost

At size m=2^k, a signed residual has k+O(1) bits because |R_v|≤m/2, and c satisfies the same bound. The update uses one signed integer addition and addition/subtraction of a one-hot s=2^(k−1), plus a sign and equality decision, all O(k+1) Boolean work under a straightforward bit implementation. This is a true auxiliary width bound; the p-bit nearest addition proceeds just as before except its controlled tie. There are w/2^k gates at size 2^k, so total auxiliary work and total sidecar storage when storing **every** node are

    O(Σ_{k≥1} (w/2^k)(k+1)) = O(w).

The claimed accounting excludes original p-bit additions, arbitrary-exponent alignment, reading an inaccessible hardware rounding flag, and the optional final p-word adjustment. A feasible control interface is the raw child least bit at their common grid (one XOR detects the parent midpoint), and the parent choice gives the one-bit signed displacement; no p-bit-wide raw product or sum is needed for the residual sidecar itself. Ripple bit-depth is O(log² w) for the auxiliary chain of levels; a word-RAM whose word holds log w sidecar bits gives O(log w) word-depth. This is not a hardware latency or throughput comparison.

Ordinary exact summation is long-established, e.g. [Rump–Ogita–Oishi, Part II](https://doi.org/10.1137/07068816X) or [Demmel–Hida](https://doi.org/10.1137/S1064827502407627). Here the noteworthy constrained accounting is that the original nearest-only tree suffices for a closest result, and its own half-step choices carry a residual of total O(w) bits through one bottom-up pass. This does not replace general compensated summation or a superaccumulator on arbitrary formats.

## 3. Application to the hard iid matrix dots and regular pure upper trees

On ecb11c9d…'s positive iid dense input family the independently rounded product mantissas exactly route to H+X+Y; all normalized averages stay in the same binade, so the sidecar can run from leaves to root. It yields error ≤1/2 ulp relative to the exact mean of those stored counts, and ≤5/8 ulp relative to the true stored-operand matrix dot since the omitted mean of XY/H is ≤1/8 ulp on every sample. This is **pathwise**, replacing the simultaneous two fixed-mode lower of Ω(log w) root ulps on the same input by a constant, without random ties or exact full-precision summation. A coherent constant-ulp bias across a matrix remains possible; do not infer a √n operator scale on that skewed operand family from a pointwise bound.

In the regular pure-tree upper problem of ff4b0fe8… one can run the sidecar above the checked b-block level. The ordinary rounded lower blocks still contribute o(1) in scalar root ulps; upper nearest correctly rounds their stored sum, yielding the terminal uniform rounding limit and leading MSE 1/12 on the positive uniform homogeneous inputs, as in the one-group interpretation of df5668fa…. The existence of a single root ulp grid with a good margin is essential. The sidecar bound does not require each lower partial average already have correct absolute rounding relative to the original unfolded affine product.

## 4. Replay

Run python3 verify_nearest_pairwise_summation_narrow_residual_sidecar.py. It exhaustively checks the half-step and residual identities for all four-leaf signed input vectors in a small range, and on larger random trees verifies every gate, subtree closest-rounding property, integer residual range and final ties-even correction. It includes a concrete necessity example for the optional root parity adjustment and contrasts exact sidecar outputs with the ordinary ties-even tree. This is literal integer binary-grid arithmetic, not a proof by floating-point simulation.
