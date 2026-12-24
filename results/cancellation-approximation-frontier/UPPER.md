# Near-quadratic rational approximation with constant workspace when cancellation is bounded

For arbitrary dense real matrices A of shape m×k and B of shape k×l with AB≠0, define the cancellation ratio

    K(A,B)=||A||_F ||B||_F / ||AB||_F.

It is always at least one. Let K>=1 be a known bound on this ratio, let 0<ε<1, N=max(2,m,k,l), I=mk+kl, and D=ml. There is a randomized, seedwise fixed straight-line rational scalar script such that for every pair with cancellation ratio at most K, with probability greater than 0.99 its result has relative Frobenius error at most ε. Its costs are

    arithmetic: O((I+D) log²(NK/ε));
    writable storage: O(1) real scalar words;
    raw input reads: 2I;
    final output writes: D, write-once, never read.

All inputs remain immutable. Only addition, subtraction, multiplication and rational division are used. No comparisons, floor operations, exponentiation of input-dependent values, bit extraction instructions, or data-dependent address operations occur. Constants and loop lengths are fixed by the dimensions and K,ε; the finite seed supplies rational constants. The analysis uses a real-word model with arbitrarily large exact scalars and arbitrarily high intermediate accuracy, NOT a bounded-bit machine or actual floating-point hardware. In particular the packed digits are not stored in an ordinary machine word. The degree of the rational circuit can be very large.

For polynomial K and inverse-polynomial ε, this achieves input/output-size exponent even with constant writable workspace. It does not work uniformly over cancellation ratios of arbitrary size with dimension-only resource bounds. That distinction matters: an exact matrix multiplication lower bound for formal circuits, or even an output-relative all-input rational approximation lower bound, is not a barrier to this promised-input algorithm.

## 1. Soft integer recovery without a floor gate

All logarithms used to choose circuit lengths can be evaluated outside the input-dependent circuit. For an integer power of two H=2^b, suppose 0<=x<H and its distance to every integer is at least g, 0<g<=1/4. We need a rational value within δ of floor(x), where 0<δ<=1. Let

    R(t)=2t/(1+t²).

For 0<|t|<1, if z=|t| and q=(1-z)/(1+z), then the corresponding q after one application of R is q². The sign never changes. With s=ceil(1/(2z)), Bernoulli's inequality gives (1+2z)^s>=2, and q<=1/(1+2z). Consequently after j iterations the soft bit (1+R^j(t))/2 differs from the true sign bit by at most 2^(-floor(2^j/s)). This also holds at z=1 by exact saturation. It is an elementary integer-certified bound, without a numerical exponential approximation.

Recover binary bits from most significant to least. Let θ=min(g,δ)/(8H). Start with residual r=x. At bit weight 2^a, use t=(r-2^a)/(4H), substitute j iterations of R in the sign bit, and subtract 2^a times the soft bit from r. Use a single fixed j satisfying

    2^j >= ceil(4H/g) (1+ceil(log₂(1/θ))).

At each step the true residual (after subtracting exact earlier bits) lies in [0,H) and the true threshold distance is at least g. Each previous soft bit error at most θ contributes at most its weight times θ. Their total is less than Hθ<=g/8, so the current t lies in [-1,1], has the correct sign, and |t|>=g/(8H). The displayed j and the q-squaring certificate imply the next bit error is at most θ. Induction proves that the weighted sum of all output soft bits differs from floor(x) by at most Hθ<=δ. In actual execution floor(x) is never evaluated. The gate count is

    O(b (b+log(1/g)+log(2+log(1/δ)+b))).

This is why the extremely small δ below still costs only logarithmically many iterates in the required digit count. Outside the margin promise the circuit is still rational; its returned approximation need not be correct.

## 2. Two passes produce one packed fractional scalar

Choose, in the first input pass, independent rational random coefficients for each entry of each input, uniform on {j/M₀: -M₀<=j<=M₀}, M₀=4096. Let s_A and s_B be their scalar products with A and B. These are seedwise linear functions. Set γ=1/(1024N). For any nonzero input A the largest absolute entry is at least ||A||_F/N. Condition on all coefficients except one at such an entry. Bad coefficients satisfying |s_A|<γ||A||_F lie in an interval of length at most 2γN=1/512. The finite equally spaced grid has at most M₀/512+1 such coefficients. Its probability is less than 1/512. Also |s_A|<=N||A||_F deterministically by Cauchy. The same holds for B. On the good scale event the normalized inputs A/s_A,B/s_B have absolute entries <=1024N. The signs of the scales are immaterial. A zero denominator on a bad seed counts as failure. The promise AB≠0 ensures both original norms are positive.

Take a positive power-of-two step h with

    ε/(128 K N²) < h <= ε/(64 K N²).

Choose an integer power of two L>=16 with L/2 >= 1024N/h+2, and L within a factor two of this requirement. Its log length b=log₂ L is O(log(NK/ε)). Choose one independent uniform shift U_A and U_B per bank, each from {j/J:0<=j<J}, J=ceil(4096N²). The ideal shifted integer quantizer is

    z_A = floor(A_entry/(s_A h) + L/2 + U_A) - L/2,

and similarly for B. The floor argument lies in [0,L), and the signed integer z lies in [-L/2,L/2). Its difference from A_entry/(s_A h) has magnitude at most one. Set g=1/(1024N²). Conditional on the scales, for any one input entry the shift positions violating the distance-g promise occupy a circular interval of length at most 2g in [0,1). The discrete grid fraction is at most 2g+2/J. A union bound across I<=2N² entries gives total failure probability at most 2N²(2g+2/J) <=5/1024. This uses only independent shifts between the scale computation and quantization; a single shift per bank is sufficient. Adding the two scale failures gives probability of ALL required margins and scale bounds greater than 0.99.

In the second pass use the rational soft floor of Section 1 on each argument, with error

    δ_in = β^(-D-6)/(16kL),

where β is chosen below. Write the approximate signed integers as z̃_A,z̃_B, within δ_in of the ideal signed integers on the good event.

Index i=0,...,m-1, j=0,...,l-1 and contraction coordinate v=0,...,k-1. Choose integer power-of-two T>=k L² within a factor two of this value and radix β=8T. Compute

    P_v = sum_i z̃_A[i,v] β^(-i-1),
    Q_v = sum_j z̃_B[v,j] β^(-mj).
    V = sum_v P_v Q_v.

For ideal integer quantization, V would be the fractional radix evaluation whose digit at position i+1+mj is C_q[i,j]=(Z_A Z_B)[i,j]. No off-diagonal terms or unused positions occur. Packing takes O(I) arithmetic beyond quantization and k scalar products; it does not use a polynomial convolution containing n³ extraneous coefficients. Add the fixed offset T sum_{r=1}^D β^-r and the final sentinel (1/8)β^-D. Call the resulting approximate scalar Ṽ₀. Its ideal value is

    V₀ = sum_{r=1}^D d_r β^-r + (1/8)β^-D,
    d_r=C_q[i,j]+T,    3T/4 <= d_r <= 5T/4.

The bounds use |z|<=L/2. All shifted digits are nonnegative integers below β.

The errors of a P_v are at most δ_in/(β-1); those of Q_v at most 2δ_in. The ideal magnitudes are at most L/[2(β-1)] and L respectively. Thus their product error is at most 3L δ_in/(β-1). Summing k products, the initial packed error is at most 3kL δ_in/(β-1) <= β^(-D-6)/4. All constants, including very small rational powers of β, are fixed by the parameters. They can also be generated by repeated squaring, without dependence on data magnitudes.

## 3. Recover all D digits with bounded error and constant scalar storage

Starting with Ṽ₀, for r=1,...,D multiply the current residual by β, use the soft floor of Section 1 with H=β, g_decode=1/16 and δ_out=β^(-D-6), subtract this returned digit, and continue. Immediately emit (returned digit−T) s_A s_B h² in the corresponding output coordinate.

In the ideal scalar, the fractional part before removing each digit is at least 3/32 if another digit remains, and equals 1/8 at the final digit. It is at most 1/4: bound the geometric tail using d_s<=5T/4, β=8T, and the sentinel, or simply bound recursively from the terminal fraction. Therefore each ideal argument is inside [0,β), at distance at least 3/32 from every integer, with plenty of room below β. If e_{r-1} is the error of the current packed residual, the pre-floor argument error is at most β e_{r-1}. In particular the floor digit remains d_r on the good event whenever this error is below 1/32.

Inductively e_r <= β^(r-D-6): the initial error is at most β^(-D-6)/4, and each successful digit introduces at most δ_out after subtraction. The exact recurrence bound is

    e_r <= β^r e_0 + δ_out (β^r-1)/(β-1)
        <= β^(r-D-6).

Thus every pre-floor error is at most β^-6<1/32. All actual arguments satisfy the soft floor promise using g_decode, and every emitted signed digit is within δ_out of the true quantized-product digit. Crucially this is an error bound through the FULL digit stream, not just for the most significant digit.

The output order is column-major. Rows of a read-only B and columns of a read-only A can be read in any preassigned physical layout, with word rather than line traffic charged. Store s_A,s_B,U_A,U_B, the two current packed scalars, the total packed residual, and a constant number of soft-floor registers. The exponent positions, radix powers and all addresses are input-independent. A nonuniform fixed straight-line script needs no variable-size table of constants in its writable arena; alternatively the powers are generated by multiplication starting from each appropriate fixed power. The random coefficients of the first pass are part of the fixed seed script, not a stored mutable array. Input-generated data are never materialized in a matrix other than the final outputs. Quantization can be done at the entry's second read, then discarded. This proves the claimed writable storage and exact raw-input/output transfer counts.

## 4. Relative error and complexity

Let A_q=s_A h Z_A and B_q=s_B h Z_B be the ideal dequantized inputs. On the good event,

    ||A_q-A||_F <= |s_A| h sqrt(mk) <= N² h ||A||_F,
    ||B_q-B||_F <= N² h ||B||_F.

Put t=N²h<=ε/(64K). Submultiplicativity of Frobenius norm and expansion of the product give

    ||A_q B_q-AB||_F <= (2t+t²) ||A||_F ||B||_F
                     <= ε ||AB||_F / 8.

The digit extraction contributes at most

    sqrt(D) δ_out |s_A s_B| h²
    <= N³ δ_out h² K ||AB||_F
    <= ε ||AB||_F / 8,

using sqrt(D)<=N, δ_out<=1, h<=ε/(64KN²), K>=1 and ε<1. Hence the final total error is strictly smaller than ε||AB||_F.

Both log L and log β are O(log(NK/ε)). The two rational soft-floor parameters obey log(1/g)=O(log N) and log(2+log(1/δ_in))=O(log N+log log β+log log(kL+2)); similarly δ_out. The Section 1 bound gives at most O(log²(NK/ε)) arithmetic gates per raw input or decoded output. Adding packing, fixed-constant preparation (if charged) and first-pass linear sums proves the total. The number of input or output words alone is a lower bound in any model that reads and writes them; this construction is essentially optimal in that count, on the stated promise. The lower bound on compulsory reads is not asserted for degenerate singleton promise classes.

The fixed parameter K is essential. For example very nearly canceling inputs may have K much bigger than any function of N. In that case the requested quantization step could require arbitrarily many bits. The proof does not give a dimension-only worst-case resource bound for uniform relative output accuracy.

## 5. Prior and scope

Radix evaluation of integer coefficients is classical Kronecker substitution. Exact integer matrix multiplication by modular arithmetic, and [analysis of floating-point matrix multiplication computed via integer arithmetic](https://doi.org/10.1137/25M1768539), are distinct finite-bit algorithms. The new assertion here is the fixed rational gate schedule with no floor/comparisons, input/output-size work in the bounded-cancellation model, and constant writable real-word storage, including the precision ledger across D sequential digit removals. The scalar soft-sign identity is elementary. We do not claim new Kronecker substitution or a machine-level improvement.

The latest primary [Uffenheimer–Weinstein](https://arxiv.org/abs/2602.04386v1) give output-relative mean squared approximation with n²(r+log n) work and error factor 1-r/n, which needs r linear in n for a fixed improvement below one. They do not use unbounded-precision radix scalar packing. [Dumitriu et al., revised Dec 21](https://arxiv.org/abs/2610.13905v2) study arbitrary-precision approximate bilinear algorithms and stable exactification, not this cancellation promise or nonlinear rational digit recovery. [Pass's polynomial packings](https://arxiv.org/abs/2610.28627) give a constructive exact bound 9/4 in scalar arithmetic. That is not contradicted by the present approximation. A 2025–26 arXiv and GitHub gate found no equal-scope fixed rational approximate algorithm with the same constant-space and bounded-cancellation guarantee. The real-word assumptions must not be dropped: the packed fractional scalar needs on the order of D log β bits even to distinguish adjacent possible sequences, and exact rational soft-sign circuits can generate much larger integers. No hardware throughput, energy, or bit-complexity claim is made.

Run bash replay.sh. The upper-bound verifier checks the rational q-squaring sign identity, finite-grid margins, literal signed fractional packing, exact interval propagation through every quantizer, packed product and sequential decoded digit, and the conservative error parameters. The exact interval simulation uses the algebraic sign-iteration certificate rather than materializing exponentially large numerators. It certifies the actual rational gate ranges on these fixtures, not a floating-point emulation or benchmark.
