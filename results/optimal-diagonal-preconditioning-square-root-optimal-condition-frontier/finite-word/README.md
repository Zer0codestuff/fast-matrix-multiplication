# Ordinary finite-word implementation of square-root optimal diagonal preconditioning

December 27, 2026. Companion to the [outer scaling theorem](../real-arithmetic/README.md). Its real-arithmetic condition exponent 1/2 resolves the explicit question in [Jambulapati et al. arXiv:2310.18265, §1.3 and conditional Theorem 16](https://arxiv.org/pdf/2310.18265). Here we prove that the square-root dependence survives ordinary binary precision. No extra exact-real oracle, exact square roots or transcendental arithmetic is required. The underlying curvature, log-box and probabilistic arguments are unchanged.

**Theorem.** For a real symmetric positive definite sparse rational matrix K, or a complex Hermitian positive definite sparse Gaussian-rational matrix K, let every given numerator and positive denominator have at most B input bits. Write m=nnz(K), n its dimension, and kappa_* the optimal spectral condition under positive diagonal congruence. Given rational eps in (0,1/2] and 0<delta<1, an algorithm without knowing kappa_* outputs a positive rational diagonal D with cond_2(D K D)<=(1+eps)kappa_* with probability >=1-delta. Its expected bit work, and its bit work with probability >=1-delta, is

    Õ(m [ B + sqrt(kappa_*) poly(eps^-1, log(2n kappa_*/(eps delta))) ]).   (T)

Here Õ also allows logarithmic factors in B, kappa_*, 1/delta and polynomial factors in 1/eps (from the number of guesses etc.). Include the literal input length of eps,delta in initial parsing. More conservatively, schoolbook integer arithmetic alone gives m sqrt(kappa_*) poly(B, eps^-1, log(2n kappa_*/(eps delta))) bit work. We give explicit per-guess precision/degrees below. The mantissa width of normalized matrix and vector states has no dependence on the original condition of K, only on the current optimum-condition guess. Output scales retain the original input scale in their ordinary rational representation.

This is a numerical bit-model strengthening, not a practical hardware speedup or a change to the ordinary MM exponent. The direct prior 2310.18265 gives an unconditional real-arithmetic outer-scaling algorithm at exponent 3/2 and reaches 1/2 only conditionally. The 2025--26 prior gate and logarithmic convexity credit are in the base proof. Our finite implementation uses standard integer arithmetic (addition, exact multiplication/division and integer square root by Newton, at soft-linear cost in operand length), and explicitly bounds all nonconstant-degree recurrent state errors. We do not claim a new wide-exponent compact arithmetic theorem, arbitrary real input oracle, inner scaling, nonsymmetric scaling, or mixed packing/covering SDP solver.

## 1. Safe normalized input and physical certificate at *every* guess

Take a dyadic tau with eps/200 <= tau <= eps/100. Guess k=(1+tau)^j as in the main theorem. Its exact rational numerator/denominator have O((j+1) log(2/tau)) bits, which is poly(1/eps, log(2k)) until and beyond the first good guess. All numerical tolerances in the main proof may use this tau; choose the integer logarithmic budgets by doubling, as there.

For the proof only let J=diag(K_ii^(-1/2)), H=J K J, so H is unit-diagonal. On this normalized matrix |H_ij|<=1 by the principal two-square PSD property, and lambda_min(H)>=1/kappa_* by §1 of the base proof. Choose a positive dyadic u0<=tau/(10^5 n k) within factor two of this bound. For each nonzero input entry compute a dyadic estimate of H_ij with absolute modulus error <=u0, approximating the two diagonal inverse square roots relatively and using multiplication; for a complex entry approximate real and imaginary parts one more bit accurately. Preserve Hermitian symmetry literally and set the diagonal equal to one, not merely approximately one. The resulting H0 has common dyadic denominator. This costs soft-O(m(B+log(2nk/tau))) bit operations by binary rescaling, rational division and integer square root to the requested relative precision, since input magnitudes and their reciprocals have binary exponents O(B). For an explicit construction, isolate each positive diagonal scale between consecutive powers of two by inspecting numerator/denominator leading bits, divide the bounded normalized rational to relative precision O(u0), and compute its positive square root by rounded integer square root of the appropriately shifted numerator; reciprocation on the bounded interval costs the same order. No numerical work depends on a large original condition here. Compute a positive dyadic approximation J0 to J with relative errors <=tau/10^4 by the same method for the eventual output.

Since ||H0-H||<=n u0 (row and column sums), define

    Hhat = H0+2n u0 I,    G = Hhat/(1+2n u0).
    H <= Hhat <= H+gamma I,    gamma=3n u0 <= tau/(10^4 k).             (1)

Thus Hhat and G are SPD on *every* guess, even when the smallest eigenvalue of H is much below working precision. G is exactly unit-diagonal and has an explicit common rational denominator of polylogarithmic length at this guess. This safety addition is essential: rounding an arbitrarily ill-conditioned SPD matrix is not assumed to preserve positivity.

For k>= (1+tau/10)kappa_*, we have gamma*kappa_*<=tau/10^4 and hence Hhat<= (1+tau/10^4)H. The optimal diagonal-scaled condition for G is at most (1+tau/10^4)kappa_*<=k. Run the base log-box/shift algorithm on G. Its good-guess induction applies. There is no need to know whether the current guess is good.

At any accepted guess the finite realization of the final spectral test below implies, with its designated high confidence, cond_2(E G E)<=(1+12tau)k for the actual positive diagonal E. For M=E H E and Mhat=E Hhat E,

    M <= Mhat <= M+gamma E^2,
    lambda_max(M)>=max_i E_ii^2,
    lambda_min(M)>=lambda_min(Mhat)-gamma lambda_max(M)
                 >= lambda_max(M)[1/((1+12tau)k)-gamma].

Consequently cond_2(M)<=(1+13tau)k. The actual output D=E J0 is another congruence by diagonal ratios within 1±tau/10^4, so cond_2(D K D)<=(1+14tau)k. This conclusion needs no correct optimization trace and no good-guess assumption. The first guess at least (1+tau/10)kappa_* is <=(1+2tau)kappa_*, making even an accepted earlier guess accurate to the requested 1+eps factor. A good guess completes and accepts as demonstrated below. Thus merely perturbing the input and solving a better-conditioned surrogate has not hidden an invalid physical output.

## 2. Actual finite log variables, exact low-degree powers and matrix products

Store x within the base box [-R,R]^n on a common dyadic grid of spacing w, a power of two, with w<=alpha*tau/64; R is an integer and alpha is the exact rational step from the main theorem. Round each affine update to nearest with ties to even, remaining in the box. Since ||grad F_t||_1<=4 everywhere (difference of two probability diagonals times two), the exact objective increases by at most 4w after rounding. The base strict decrease alpha*tau/8 becomes at least alpha*tau/16. Double the cap (6) if desired. The descent is of the true analytic function evaluated at the actual stored x, not an ideal unrounded iteration traced afterward.

For the physical E approximating diag(exp(x_i)), evaluate the finite Taylor polynomial in exact rational arithmetic (integer factorial denominators) at each dyadic x_i, then round the output to sufficient relative precision, for a relative error <=zeta where zeta=eta/(256p), eta=tau/(8R). Degree O(R+log(2/zeta)) suffices by the same factorial remainder bound. All operand bit lengths are therefore poly(eps^-1, log(2nk)), since this degree and the x precision are such. Values e^{±R} are polynomial in k, so a common absolute dyadic grid can achieve the relative tolerance, with bit width O(R+log(2/zeta)). The actual E is positive. Its physical matrix B=E(G+tI)E has a common rational denominator and numerators of polylogarithmic bit length at this guess, and expected condition <=5k on the good-guess induction.

Use the same fresh sign-vector top spectral estimate as base §3. Every necessary top-power vector is computed EXACTLY as a rational vector with a common denominator: B is a fixed rational matrix of common denominator, and the number of powers in that estimate is poly(eps^-1, log(2n/delta_call)), not sqrt(k). In a multiplication the denominator is multiplied by the single matrix denominator and numerators are summed as integers. Thus exact heights grow at most linearly in the number of powers times (input normalized height+log n). The Rayleigh quotient and its comparison are exact rationals. Take ell as the maximum of these quotients and max_i B_ii; b=ell/(1-tau). The claimed probabilistic top-scale guarantee is unchanged, and deterministically lambda_max(B)<=n b for every seed, by its trace bound. For all forward gradient samples use the same exact common-denominator powers B^(p/2)g and exact rational squared row masses. This avoids any exponentially expensive high-degree exact recurrence. Their lengths still have only polylogarithmic height in the normalized parameters.

All rounded vector multiplications below use the explicit sparse B with common denominator, or multiply B and apply a scalar rational linear combination. The input state has a common dyadic denominator, so integer accumulation, scalar rational work, and the requested nearest rounding can be carried out exactly with bit cost soft-O(m P) per action, where P is the polynomial/polylogarithmic word bound below. No n-sized common product of independent denominators is formed at an iteration.

## 3. Stable normalized Chebyshev inverse and actual inverse-power samples

Use normalized X=B/b and a'=1/(100k), c=(1+a')/(1-a'), d=2/(1-a'), Z=cI-dX. On good gradients spectrum(X) subset [a',1] and ||Z||<=1. Let xi=eta/(512p). Choose m0 a power of two with m0>=100 sqrt(k) ceil(log_2(4/xi)), taking the first satisfying the squared rational comparison. This degree is O(sqrt(k)log(2/xi)) and T_{m0}(c)>=1/xi by the elementary Chebyshev hyperbolic formula. We do not compute that possibly huge number exactly. The scaled inverse polynomial P=a'Q_{m0}(X) is positive on the promised interval and has eigenvalues satisfying

    lambda_i(P)/(a'/lambda_i(X)) in [1-xi,1+xi].
    ||P||<=1+xi, sigma_min(P)>=(1-xi)a'.                              (2)

The scaling is immaterial to a normalized diagonal gradient. For a literal vector g we compute P g by a normalized, rounded recurrence. Write C_i=T_i(c) and r_i=C_i/C_{i+1}; r_0=1/c and r_i=1/(2c-r_{i-1}) for i>=1, a contraction (more precisely a nonexpansive map) on [0,1]. The exact normalized sequence is

    y_0=0, y_1=(a'd/c)g,
    y_{i+1}=2r_i Z y_i - r_i r_{i-1} y_{i-1} +2 a'd r_i g.             (3)

Indeed multiply by C_{i+1} and recover the base divided-difference recurrence. Equivalently y_i=a'X^(-1)(I-T_i(Z)/C_i)g for analysis; no X inverse is used by the routine. Thus each exact y_i has norm <=2||g|| on the good interval. Compute the r scalars by rounded recurrence on a fixed dyadic grid u, clipping to [0,1]. Their absolute errors are <=(i+1)u, by nonexpansiveness. Compute each vector update from its actual rounded scalars and vectors by exact rational arithmetic followed by grid rounding coordinatewise. Abort the guess if any intermediate vector norm exceeds 20 sqrt(n), checked by squared norms. The cap bounds word length even on wrong guesses, since lambda_max(X)<=n on every actual top seed; c,d are bounded absolute constants. The next pre-cap operation uses bounded previous states and hence lies in polynomial magnitude range before rounding.

Here is a full recurrence stability ledger. For exact r, multiplying the error equation by C_{i+1} gives

    C_{i+1} e_{i+1} = 2Z C_i e_i - C_{i-1} e_{i-1}
                           + C_{i+1} f_i,

where f_i is the actual local defect from scalar coefficient and final vector rounding. On capped states of norm <=20 sqrt(n), and inputs g of norm <=4 sqrt(n), take ||f_i|| <= C (i+1)u sqrt(n) by (3), the scalar ratio error and triangle inequality (c,d bounded, ||Z||<=1 on the good event). Include the initial rounded y_1 error in the first forcing term. Since C_i>0 is increasing, the exact forced Chebyshev second-kind solution and ||U_l(Z)||<=l+1 give

    ||e_i|| <= sum_{h<=i} (i+1-h)||f_{h-1}||
            <= 10^4 (m0+1)^3 sqrt(n) u                                (4)

for i<=m0, with 10^4 a conservative choice. In detail the factor C_h/C_i in each term is at most one, and for real spectral t in [-1,1], U_l(cos theta)=sin((l+1)theta)/sin(theta) has magnitude <=l+1 by a geometric sum, including endpoints. An induction up to the first possible cap proves the bound and prevents any good-input abort when its right side <sqrt(n): its true y_i norm<=8sqrt(n). Thus the cap does not invalidate the successful gradient proof.

Starting from a sign vector norm sqrt(n), apply this routine r_p=p/2 times, carrying its actual dyadic output as the next input. By (2) and (4) the old error is amplified by at most 1+xi per application; (1+xi)^p<=2. The total endpoint error is bounded by

    Eerr <= 2p *10^4 (m0+1)^3 sqrt(n) u.

This also ensures every actual input to an application has norm <=4sqrt(n). The true sample uses P^(p/2)g; its covariance P^p has least eigenvalue >=(a')^p/4 and op norm <=2. The algorithm uses its rounded sample instead. Choose theta=eta/256 and the common dyadic u sufficiently small that

    u <= theta (a')^p / (10^8 n p (m0+1)^3).                           (5)

Then the squared magnitude of each individual coordinate of the computed sample differs from that of the true sample by at most theta (a')^p/100, by | |v|^2-|w|^2 | <= |v-w|(|v|+|w|) and the uniform norm bounds. This is at most theta/10 times the exact coordinate covariance mass. Every individual group average and its median is perturbed by this same absolute amount. Fresh sign-probe median-of-means thus gives simultaneous relative 1±2theta mass estimates, with the original specified failure probability, now for REAL computed vectors rather than ideal random inverse powers. In addition the polynomial covariance P^p is Loewner-close within 1±2p xi to the scaled inverse-power covariance; scaling cancels exactly in normalization. A normalized diagonal l1 sandwich as in base §3 plus the exp-coordinate debit proves ||g_hat-grad F_t(x)||_1<=eta with these smaller numerical tolerances. Gradient normalizations and the greedy step's dot product use exact rationals from the finite sample masses. Invalid zero totals abort.

Equation (5) requires only O(p log(100k)+log(2np m0/(theta))) bits of absolute precision, not a polynomial power of k many bits. The high-degree recurrence has O(m0) operations on such words. All sample-vector squares, averages and medians have common or short rational denominators; normalization is by one scalar per whole forward or inverse bank. The dyadic x rounding prevents denominators from accumulating through optimizer iterations. Repeated inverse action therefore retains the square-root arithmetic exponent in actual words.

## 4. Finite condition certificate, including bad candidates

Use the base final actual B on the zero-shift stage, recomputing top b exactly by the low-degree sign-power method. Define A0=b/((1+10tau)k) and Z'=(b+A0-2B)/(b-A0). Choose l a power of two at least 100 sqrt(k/tau) ceil(log_2(8n)), using a squared rational comparison. Then T_l(1+2tau A0/(b-A0))>=4 sqrt(n) by the same bound as base §4. Apply the first-kind recurrence T_i(Z')g to each fresh Rademacher g, with exact Z' rational matvec and coordinatewise grid rounding u_c at each step. Reject as soon as any rounded state has norm >2sqrt(n); if no cap is triggered, accept this probe. With lambda_max(B)<=n b deterministically, ||Z'||<=O(n/tau) even on bad top estimates (the denominator 1-A0/b >=10tau/(1+10tau)). Thus every actual operation before the cap uses polynomially bounded states.

If the actual spectrum is within [A0,b], then ||Z'||<=1 and all true iterates have norm <=sqrt(n). The forced recurrence bound used in §3 gives error <=(l+1)^2 sqrt(n) u_c, including the first rounded state. Choose u_c<=1/[100 n(l+1)^2]. No good probe rejects.

If lambda_min(B)<=(1-tau)A0, let v be a unit eigenvector with corresponding z>=1+2tau A0/(b-A0)>1. Condition on the issued probe g with |v*g|>=1/sqrt(2), which has probability >=1/12. If no cap triggers, the error projected along v is a scalar forced recurrence; each local forcing magnitude <=sqrt(n) u_c by exact arithmetic followed by rounding. For z>=1 and q>=0 the hyperbolic formula gives |U_q(z)|<=2(q+1) T_q(z)<=2(q+1)T_l(z) for q<=l, including z=1 by continuity. Hence the final projected error is bounded by 2(l+1)^2 sqrt(n) u_c T_l(z) <=T_l(z)/50. The computed projection has magnitude >=(1/sqrt(2)-1/50)T_l(z)>2sqrt(n), forcing a rejection after all. This is the required *soundness*, not an operator-norm stability assertion outside [-1,1]. Independent probes give the claimed confidence. On a correct top scale, acceptance therefore gives the same (1+12tau)k condition guard as (7) of the base theorem. By §1 it certifies the original physical rational input.

This finite test involves O(sqrt(k/tau)log(2n)) short-word actions per probe. It does not evaluate exponential Chebyshev growth using enormous exact numerators; cap and scalar projection argument avoid that blowup.

## 5. Bit/work and probability ledger

All integer scales R, p, m0, l, number of top powers, sample counts, stage and iteration caps are computed using doubling and rational arithmetic of poly(eps^-1, log(2nk/delta_call)) bit length, except the literal loop count m0,l which may be of square-root size. Their binary representations are logarithmic. The Taylor approximant degree and low-degree exact-power height are polynomial in these logarithmic parameters. Grids w,u,u_c chosen dyadic at most their bounds need only poly(eps^-1, log(2nk/delta_call)) bits. The height of an explicit normalized B, b from the exact short-power Rayleigh quotients, and every scalar ratio and rounded state has this same order. If a rounded long recurrence is about to leave its cap, the first over-cap result still has magnitude polynomial in n,k,1/tau (deterministic b and the exact fixed matrix give the stated operator bounds). Abort immediately, never allow an ill-conditioned guessed recurrence to create unbounded word sizes. The exact numerical operations for original-input normalization have bit cost soft-O(m(B+polylogarithmic terms)) per guess, and the event-driven loops use only normalized heights. Sparse matrix-vector exact rational accumulation with a common denominator, followed by binary division to the specified grid, costs soft-O(m) times these word widths. Thus the capped per-guess bit cost is soft-O(m[B+sqrt(k)poly(eps^-1,log(2nk/delta_call))]).

On a good guess all gradient updates follow the same monotone proof, with half the old descent per nonterminal rounded step. Stage caps doubled suffice; all evaluated physical matrices remain within condition <=5k; all recurrence and numerical guards pass. The final physical matrix is within (1+4tau)k, so the spectral test must accept on a correct top scale. At bad guesses our certified acceptance condition from §1/4 still holds with its designated probability. The base fresh conditional union bound applies with the first good guess at most (1+2tau)kappa_*, and each subsequent good guess independent conditional success at least 15/16. Geometric sums of capped per-guess costs retain the target bit bound (T), including original b-bit input normalization over all guesses and output scales. Almost-sure termination and the failure debit are exactly as in the base argument. All requested arithmetic is an actual finite rational computation with random fair bits.

The accompanying exact fixture checks genuine dyadic rounding, normalized recurrence states, covariance and error guard, out-of-band rejecting finite recurrence, true input safety/calibrated certificate and physical rounded output, not floating numerical evidence. It is not a hardware benchmark.
