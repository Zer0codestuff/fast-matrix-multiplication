# Alternating coefficient lengths in the Pass packing

The equal-length reset in Pass's constructive matrix multiplication proof is not needed. Keeping the two lengths separate gives an exact optimal scheduling rate for these length updates and cancels the first-order finite-parameter error in the rank exponent. It also yields one uniform, division-free algorithm over any associative unital ring, with an explicit bound on the cost above n^(9/4). This is a quantitative improvement inside the construction. It does not change the matrix multiplication exponent or certify a small square-rank record.

## 1. A quadratic form controls every orientation schedule

Write b=1/c, a=1+2/c, for an integer c>=2. Ignore ceilings for the moment. Updating the second or first length applies respectively

    T_B(x,y)=(x,bx+ay),     T_A(x,y)=(ax+by,y).

Let s=(b+sqrt(b^2+4a))/2, so s^2=a+bs. Then 1<s<a. On the positive quadrant put q(x,y)=x^2+4xy+y^2. Direct multiplication gives

    q(T_B(x,y))-s^2 q(x,y)=(a^2-s^2)(x/s-y)^2.       (1)

To check (1), use a/s=s-b and (a-1)/b=2. The identity with x and y exchanged handles T_A. The same q works for every c, even if c and the orientation depend on the preceding lengths. For constant c, every schedule of j steps grows q^(1/2) by at least s^j. Alternating starts from the positive model ray (s,1): T_B sends it to s(1,s) and T_A returns to s^2(s,1). Comparison to a constant multiple of this ray, using nonnegative matrix entries, bounds alternating growth above by a constant times s^j for any positive initial lengths.

The actual second-length update is y+=ceil((x+2y-1)/c), and the first-length update is its reflection. For the lower bound subtract 1/3 from both lengths before using (1). Each shift is then at least the homogeneous update and q is increasing on the positive quadrant. This lower bound also applies to any larger allowed adjoining shift. For the fixed-c upper bound add C=ceil(c/3) to both lengths. The ceiling costs at most 1, which is at most 3C/c, so the shifted lengths are bounded above by the homogeneous updates. Starting at (1,1), after k alternating two-step rounds their sum is O(c lambda^k), where lambda=s^2 and the implied constant is uniform in c. Thus lambda is the exact optimal exponential length growth per pair of orientations in this update model, even with history-dependent schedules and arbitrary padding.

The finite-c saving is an exact algebraic cancellation. Put u=a^(1/4). The polynomial f(z)=z^2-bz-a satisfies

    f(u^3)=-(u^3/2)(u-1)^3(u+1),
    s-u^3 = u^3 (u-1)^3 (u+1) / [2(s+u^3-b)].

In particular log(lambda)-(3/2)log(a) is positive and Theta(c^-3), or more precisely 1/(8c^3)+O(c^-4). The fixed-c limiting rank exponent in this model is therefore (3/2)*log(lambda)/log(a)=9/4+Theta(c^-2). The equal-length reset in [Pass v2, §§1.1 and 4.2](https://arxiv.org/html/2610.28627v2) instead uses (3/2)*log(1+3/(c-1))/log(a)=9/4+Theta(c^-1). The lower bound (1) concerns the length growth of this fixed-count update model, not arbitrary polynomial packings or scalar rank.

## 2. Carrying the unequal lengths through the actual tape

Use the notation Q_(x,y) of [Pass v2, Lemma 4.1](https://arxiv.org/html/2610.28627v2). Its x/y symmetry is just a permutation of coefficient coordinates. The local pack and this permutation allow either update for arbitrary current x,y. In particular there is no need to enlarge the shorter length at the end of a round. At the end, the same lemma gives exact effort (x+y-1)^(6d), not a bound that requires x=y.

Set W= floor((c+2)^(2d)/(d+1)), U=c^(2d), R=floor(W/U)^2. For the parameters selected below W>2U. One uses the same two half-round matrix and list padding operations as Pass's §4.2: a batch of W^3 products of matrix side W^2 R n becomes at most 64 W^3 products of matrix side W^2 n. The proof of this count only uses matrix shapes and the fixed integers W,U; it is independent of the shift chosen for each of the two coefficient lengths. After k rounds start at v=W^2 R^k, retain one actual square product in the initial packet, and finish the W^3*64^k final products at matrix side W^2. For the moment use elementary matrix multiplication there. The scalar rank r before exactification satisfies, with absolute constants,

    log R = 4d log(a) - 2 log(d+1) + O(1),
    log r <= 9/4 log v + O(d log c) + O(k*(d/c^3 + log(d+1))).    (2)

The first identity uses W/U>2, so both rounding factors change its logarithm by O(1). The second uses r <= W^9 * 64^k * (x+y-1)^(6d), the length upper bound in §1, and 6 log(lambda)-9 log(a)=O(c^-3). It holds for the finite scheme, not only its limit in k.

## 3. Uniform integer coefficients and exactification

Here is a bound that keeps all non-scalar work visible. Fix one coefficient algebra for the whole raw base scheme. Let M bound the largest interpolation bank, terminal included, so
log M=O(d log c+k/c+log c). Pick distinct primes p,q>M with p,q=O(M) by Bertrand's postulate. Over Lambda=Z[z]/Phi_(pq)(z), powers 1,z,...,z^(M-1) have pairwise unit differences. Indeed the difference, after a root-of-unity factor, is 1-z^t with t relatively prime to pq. Phi_(pq)(1)=1, so the quotient (Phi_(pq)(X)-1)/(X-1) supplies the inverse up to sign. The prime search and monic polynomial construction take polynomial time in M by direct tests and polynomial divisions. The resulting finite-free ring has a power basis containing 1.

Use those powers for all independent-left interpolation banks and all terminal interpolation. For the moving interpolation points use alpha_i+epsilon beta_j, with alpha_i and beta_j each taken from the unit-separated bank. Interpolate the right-input polynomial at the fixed beta_j in a new variable v, then substitute v=(xi-alpha_i)/epsilon. This gives the intended values at the moving points without introducing any parameter-dependent denominator except powers of epsilon. Thus the rational argument proves the same ordered identities over Lambda. The primal, dual, and role permutations themselves need only signed shifts. This is a choice of coefficient ring within ordinary matrix multiplication.

In one half-round the absolute Laurent degrees of individual raw factor entries are bounded by O(dW). The elementary primal and dual each have degree at most 1 in either direction, with 2d such factors in the same-left stage. The separator uses rescaling by W and interpolates degree <=2W-2; the three roles only multiply this bound by a constant. No larger degree is needed for padding. Suppose a composed list has factors supported in [-D,D], and its source calculations are to be replaced by a new packing. Substitute epsilon^(3D+1) in the new pack. Its error, divisible by that power before the outer factors, stays divisible by epsilon. The new individual factor range is bounded by D+(3D+1)O(dW). Consequently the final range [-D,D] has log(D+1)=O(k*d log c). The terminal evaluation adds no epsilon degree.

The raw tape may be generated densely in time exp(O(k*d log c)). Each half-round has dimensions at most exp(O(d log c + kd/c)); only O(kd) rounds and tensor-direction stages are expanded. Expanded Laurent ranges and algebra dimensions are exp(O(k*d log c)). Integer coefficient bit lengths stay within that same bound. For details, the cyclotomic coefficients are bounded in absolute value by 2^deg(Phi), from the product over unit roots. Elementary interpolation uses polynomially many products and sums in M and algebra dimension. Implementing multiplication by the fixed basis table adds at most its bit size plus a logarithmic summand count to the sum of operand bit sizes. Composing the staged linear maps sums these height bounds and logarithms of matrix dimensions; it does not require repeated squaring of prior stages. Powers of the formal parameter only permute Laurent indices.

For input dimension n choose h=ceil(log_v n) and pad to v^h. Multiply each of the three raw factor banks by epsilon^D, now polynomial, and run h levels of the base algorithm over

    S tensor_Z Lambda[epsilon]/(epsilon^(3hD+1)),

where S is the input ring. Take the coefficient of epsilon^(3hD), then the coordinate of 1 in Lambda. Each coefficient of the fully decoded unshifted tensor is a polynomial whose constant coefficient is the ordered matrix multiplication tensor. Tensor recursion preserves this fact; the shift accounts for exactly 3hD. The role permutations were applied to integer coefficient arrays before interpreting any noncommutative input. Expanding the factors now uses one left-input entry followed by one right-input entry. No division in S is needed. Multiplying coefficients in the finite free algebra is an integral table applied to ordered products in S.

With dense linear maps and elementary coefficient-ring convolution, the ring-operation and integral split scalar-product counts are at most

    r^h * exp(O(k*d log c + log(h+1))).                          (3)

For the arithmetic count, a dense base call uses O(rv^2) linear coefficients and r child products. At depth i use this count on blocks of side v^(h-i-1). Summing yields at most O(h v^2 r^h) coefficient-ring operations using r>=v^2, which follows from a flattening over the fraction field (or can be enforced by adding zero slots). Each coefficient-ring operation and multiplication by a tape constant costs polynomial in hD, degree(Phi), and the coefficient bit-size bound. Integer scalar operations may be expanded as binary doubling and addition. The integral split rank bound follows by directly expanding the linear coefficient maps of each ordered scalar product. This expansion is not necessary to evaluate the circuit.

## 4. Quantitative consequences

Write X=log n and choose c to order X^(1/8)/(log X)^(3/8). Set d=k=c^3 ceil(log_2(c+1)). Integer bit lengths and integer powers suffice to make these choices without real comparisons. Then

    log v = Theta(c^5 (log c)^2),
    log r <= (9/4 + O(c^-2)) log v,
    log(D+1) = O(c^6 (log c)^3).

Padding costs at most a further log v in log n. Equations (2)-(3) give a uniform arithmetic algorithm and an integral tensor rank bound

    n^(9/4) * exp(O((log n)^(3/4) (log log n)^(3/4))).           (4)

The base tape itself is computed in n^o(1) time; it is not held as unbounded advice. Equivalently, for tolerance eta one can obtain an exact integral base of side exp(O(eta^-4 log^3(1/eta))) below exponent 9/4+eta. This follows by choosing c=Theta(eta^-1/2) with a sufficiently large constant and h=O(c^3 log c) with enough constant slack to absorb coefficient extraction. The statement does not bound the smallest possible base of arbitrary algorithms.

### Self-improving boundary ranks

There is a second reduction. Suppose an already proved uniform integral split bound is

    R_Z(m) <= m^(9/4) exp(O((log(m+2))^theta)),

with polynomial-time generation of its coefficient tape and polynomial bound on the coefficient bit sizes, for a fixed theta in (1/2,1). Take B=ceil(W^(4/3)) as an outer exact scheme, and run the k-round approximation on its child squares of side v0=W^2 R^k. The target side is now v=B v0. The outer tape gives r_B independent child calls. Pad the list to at least W^3 and to batches of W^3. Their count is at most twice max(r_B,W^3); since B^(9/4)>=W^3, its logarithm is at most (9/4)log B+O((d log c)^theta). Run the central pack on every batch. At the very bottom use the known exact integral tape at W^2, not elementary products, together with the polynomial effort bound for Q_(x,y). Its logarithmic charge above (9/4)log(W^2) is O((d log c)^theta). These are ordinary separable pre/post packings: each outer product sees only linear encodings of X and Y, all packed copies are independent at that level, and the outer decoders restore one matrix product. Exact integer boundary tapes do not increase the Laurent range. Their full tables, including constant bit sizes, cost exp(O(d log c)) up to factors already paid in the raw tape bound. Thus (2) sharpens to

    log r <= 9/4 log v + O((d log c)^theta)
                                  + O(k*(d/c^3+log(d+1))).    (5)

This removes the original O(d log c) rank overhead, though not the generation cost. Choose d=c^3 ceil(log_2(c+1)), k=ceil(c^(3theta) ceil(log_2(c+1))^2). The assumption theta>1/2 makes log v=Theta(kd/c). Then (5) still gives log r <=(9/4+O(c^-2)) log v, while log(D+1)=O(c^(3+3theta) (log c)^4). Taking c to order X^(1/(5+3theta)) bounds the new logarithmic overhead by

    O(X^((3+3theta)/(5+3theta)) * (log X)^4).

For rational theta the rescheduling uses integer roots. The (3/4)-bound (4) starts the iteration with any slightly larger exponent. Every fixed number of repeats is a uniform algorithm, and the logarithms can be absorbed into an arbitrarily small increase at each repeat. The resulting family gives an overhead exp(O_epsilon((log n)^(theta_*+epsilon))) for any epsilon>0, where theta_*=(sqrt(10)-1)/3=0.720759... is the positive fixed point. The claim is for fixed epsilon, not the unqualified endpoint theta_*.

The same bound gives an exact integral base of size exp(O_delta(eta^-(2+sqrt(10)/2+delta))) for every fixed delta>0 and sufficiently small eta. Choose log(size) so that the logarithmic overhead divided by log(size) is below eta. This is an explicit existence and generation bound, not the optimum seed size.

## Replay and prior scope

    shasum -a 256 -c SHA256SUMS
    python3 -B verify.py | cmp - verified.json

The replay checks the growth identity in exact polynomial arithmetic, enumerates rounded schedules, certifies rational bounds on the cubic defect, checks the bootstrapping map's fixed-point bracket, and replays the underlying unequal-length full/middle primal and dual coefficients. The large-n circuit claim uses the proof above and Pass's published pack, not a dense replay at the astronomical prescribed sizes.

A direct quantitative comparator is [A singly exponential construction of matrix multiplication algorithms with exponent approaching 9/4, Theorems 5.2 and 5.8](https://github.com/SECQUOIA/finite-extraction-matrix-multiplication/blob/main/manuscript-shifted-chains/README.md). Its shifted-chain construction over Q gives a logarithmic exact seed size O(eta^(-11/2) log^3(1/eta)) and a uniform exponent slack O((log log n)^(6/11) (log n)^(-2/11)). The bounds here improve those asymptotic powers and use integral maps. This is a comparison to that particular prior construction, not a claim of best bounds across every approach. Neither estimate describes a practical crossover.

Closest primary sources are [Pass v2](https://arxiv.org/html/2610.28627v2) for the combinatorial pack, [Bini 1980](https://doi.org/10.1007/BF02575865) for approximate-to-exact amplification, and [Navot's all-rings development](https://github.com/selanavot/omega_le_nine_quarters_all_rings) for the already known all-rings exponent. Pass explicitly resets the two polynomial lengths to a common value in each round. This checkpoint concerns the quantitative bound and the exact scheduling limitation of this specific update family. No scalar rank record at a small size, stronger exponent, or practical speedup is claimed.
