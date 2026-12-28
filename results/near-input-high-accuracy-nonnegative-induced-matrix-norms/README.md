# Near-input high-accuracy induced norms of arbitrary nonnegative matrices

**Claim.** Given a real entrywise nonnegative m-by-n matrix A with s explicitly listed nonzero entries, exponents 1 ≤ p ≤ q ≤ infinity, and 0 < epsilon < 1/2, one can compute a nonnegative vector v with ||v||_q=1 and ||Av||_p ≥ (1-epsilon)||A||_{q->p} in expected (s+m+n) polylog((m+n)/epsilon) arithmetic time, independently of the entry spread, the exponents and the condition number. The algorithm is Las Vegas in the exact-real scalar arithmetic model with logarithm/exponential/positive real powers, using a randomized nearly-linear SDD solver. All returned solutions are subject to literal residual tests. No fixed-word floating-point, bit complexity, or measured hardware claim. Empty rows/columns can be removed, so the bound is input-sparsity times polylogarithms apart from reading/writing the requested ambient vector. The whole high-accuracy tractable exponent range is covered, including p=q, not only exponents bounded away from equality.

**Direct prior-art gate (28 December 2026).** Objois–Vladu, STACS 2026, [2503.19553](https://arxiv.org/abs/2503.19553), obtain soft-O(s/(q epsilon)) for the same nonnegative tractable q->p range. Pirazzini–Spielman, 6 November 2026, Theorem 1 and Table 1, [2611.09601v1](https://arxiv.org/html/2611.09601v1), obtain soft-O(s^(3/2) log(1/epsilon)) high-accuracy time, using power-cone barriers and Laplacian Schur complements; their author convention reverses the letters p,q. They explicitly describe this as the fastest sparse high-accuracy result, and credit the older general convex formulation and nonlinear power iteration. Their Theorem 2 supplies the randomized SDD solver primitive below, so we claim no discovery of the Laplacian solver or its application to this problem in general. Liu–Sidford–Tu [2610.22302v1](https://arxiv.org/html/2610.22302v1), Section 3, have a recent dimension-independent infinity-centrality path for quadratic symmetric M-matrix scaling: their exact Newton gradient remainder is the logarithmic barrier remainder because their non-barrier gradient is linear. That argument does not bound the nonlinear edge remainder in the present induced-norm problem. The key distinction here is the homogeneous objective raised to degree one, a mixed entropy barrier, and a convex *error transformation* proving monotone logarithmic Newton convergence without any bound on the ratio of the Laplacian edge weights to the barrier stiffness. Current direct arXiv, author publication list, and GitHub searches found no equal-scope high-accuracy near-input algorithm; this is a mathematical priority comparison, not a guarantee of exhaustive priority. The sparsity-power improvement is from 3/2 to 1 (up to polylogarithms), not just an alternative high-accuracy interior-point formulation.

Earlier high-accuracy convergence in a restricted regime is also important: Gautier, Hein and Tudisco, [2002.02447v1, Theorem 4.2 and Corollary 4.1](https://arxiv.org/html/2002.02447v1), published as [The Global Convergence of the Nonlinear Power Method for Mixed-Subordinate Matrix Norms, J. Sci. Comput. (2021)](https://doi.org/10.1007/s10915-021-01524-w), give geometric convergence when the Birkhoff contraction is strictly less than one (including many unequal-exponent instances). Their estimate depends on that contraction and irreducibility; it can deteriorate as p and q approach equality or as the matrix support/entry ratios change. The uniform near-input high-accuracy bound over the entire stated range, without such a contraction assumption, is the claim here.

## 1. Homogeneous reduction and a literal sparse Newton system

All-zero A and the endpoints p=1 or q=infinity are elementary: respectively return any unit coordinate; use ||A^T 1||_{q'} and its Holder maximizer; or return the all-ones vector for q=infinity. Hence assume A has a positive entry and 1<p≤q<infinity. Divide A by the sum of its entries, not by an unknown norm. Write N=m+n, alpha=1/q, beta=1-1/p, tau=alpha+beta in (0,1], and define on x=(u,v)>0
    G(x)=sum_e a_e exp(tau d_e^T log x),    f(x)=G(x)^(1/tau),
where e is a nonzero matrix position, a_e its normalized entry, and the probability vector d_e has coordinates alpha/tau at its input label and beta/tau at its output label. Both coefficients are positive. Thus G(x)=sum_{ij} a_ij u_j^alpha v_i^beta. Put K=(alpha/tau)^alpha(beta/tau)^beta. Holder duality and optimizing the two masses on the single simplex show
    max_{sum x=1} G(x)=K ||A||_{q->p}.
Indeed for group masses U,V with U+V=1, normalize each group separately; the scalar maximum of U^alpha V^beta is K. Given any positive simplex point x, the actual input (u/U)^alpha attains at least G(x)/K in the normalized matrix. It suffices to approximate the maximum f_* of f to relative epsilon, since tau≤1. We know 1/N≤f_*≤1: the uniform point gives 1/N exactly, and f(x)≤max_i x_i≤sum x by the normalized positive coefficients. f is monotone and homogeneous of degree one.

Here and below z=log x. Define w_e=a_e exp(tau d_e^T z)/G, m=sum_e w_e d_e, C=sum_e w_e d_e d_e^T, so sum m_i=1. The letter m in these formulas is a probability vector, not the row count. The genuine gradient in *original x* coordinates satisfies
    x_i g_i = f m_i,     g=grad_x f.
Differentiating this identity in z gives
    X Hess_x(f) X = f[(1-tau)m m^T + tau C - diag(m)],    X=diag(x).       (1)
The negative is a Laplacian because it is symmetric, has nonpositive offdiagonal entries and zero row sums. In particular f is concave on the positive orthant, extends continuously and concavely to its closure. The literal Laplacian is the sum of a graph having one edge per nonzero e of weight f tau w_e d_{ei}d_{ej}, and f(1-tau)(diag(m)-mm^T). The latter is exactly the star Schur complement of a single added vertex with weights f(1-tau)m_i to physical vertex i. Omit the star when tau=1. Edges of zero weight are omitted. No dense matrix is formed.

Set a=1/N. For mu>0 and any real lambda, the unique minimizer of
    -f(x)+mu R(x)+lambda sum_i x_i,    R(x)=sum_i x_i(log x_i-1)-a sum_i log x_i       (2)
over the positive orthant exists: the entropy term dominates the homogeneous linear growth at infinity, the logarithms repel the boundary on bounded sublevel sets, and strict convexity follows from (1) and the strictly convex R. Let z(mu,lambda) be its actual log coordinates. Its root system is
    F_i(z)=lambda+mu z_i-mu a exp(-z_i)-g_i(exp z)=0.                  (3)
Its Jacobian J in z is not generally symmetric. But D=XJ is precisely
    D= -X Hess_x(f) X + mu diag(x+a1).                               (4)
It is SPD SDD, with D1=mu(x+a1). Its sparse star extension is SPD as well and uses O(s+N) explicit edges. Solving J h=b reduces to the SDD system D h=Xb, adding a zero right-hand side at the star center. The physical restriction of the extended energy error is bounded by the extension energy error, by the defining minimum-energy property of a Schur complement. This works even if the star has arbitrarily small positive total weight.

Since J has nonpositive offdiagonal entries and J1≥mu1, its inverse is nonnegative, with ||J^-1||_infinity≤1/mu (the elementary minimum-coordinate proof of the M-matrix maximum principle). Also D^-1≥0 and D^-1(x+a1)=1/mu 1. We shall use these exact identities, not an estimate of a usual condition number.

## 2. A dimension-independent local monotone Newton theorem in log coordinates

This is the principal nonlinear step. For each nonzero g_i, write
    g_i(exp z)=exp(H_i(z)-z_i),
    H_i(z)=log(1/tau)+(1/tau-1)log G(exp z)
                  +log sum_e a_e tau d_ei exp(tau d_e^T z).
This follows from the actual gradient formula above. H_i is convex, satisfies H_i(z+t1)=H_i(z)+t, and has gradient P_i=(1-tau)m+tau m^(i), where m^(i) is the mean of d_e under w_e reweighted by d_ei. P_i is a probability vector. For an identically zero g_i omit this term. Hence every F_i in (3) is concave as a function of z (negative exponentials of convex functions, and a linear term). J has the literal action
    (J h)_i=mu h_i+b_i h_i+g_i sum_j P_ij(h_i-h_j),   b_i=mu a exp(-z_i).     (5)
Here b_i is an edge to a dummy coordinate h_0=0. All edge coefficients are nonnegative.

Let a subsolution mean F(z)≤0 entrywise. It is below the actual root z* of (3) coordinatewise. Otherwise take an index of positive maximum of z-z*: the other coordinates are bounded by z* plus the same common shift, and g_i is nondecreasing in all coordinates other than i and invariant under a common shift. Thus g_i(z)≤g_i(z*) there while mu z_i-b_i strictly increases, a contradiction. This also proves the corresponding reversed comparison for a supersolution. Newton with h=-J^-1F at a subsolution has h≥0. Concavity gives F(z+h)≤F(z)+Jh=0 exactly. Thus 0≤h≤d=z*-z.

For E=||d||_infinity≤1/100, we prove the much stronger bound
    ||z*-(z+h)||_infinity≤8 E^2.                                     (6)
The important issue is that the sizes of the edge coefficients in (5) need not be small relative to mu, so an ordinary residual estimate by mu times E² would be false.

Put W_i=sum_j P_ij(d_j-d_i)^2. Along z+t d for 0≤t≤1, each monomial probability distribution (including the reweighted one) changes by a factor at most exp(tau E)≤exp(E). The second derivative of H_i along d is
    (1-tau)tau Var_w(d_e^T d)+tau² Var_{w reweighted}(d_e^T d).
For either variance use the second moment around d_i and Jensen with the probability vector d_e. Consequently this second derivative is at most exp(E) W_i, while the squared first derivative of H_i-z_i along d is at most exp(E) W_i (by Jensen with the tilted probability vector P_i). If v=H_i(z+d)-H_i(z)-d_i, then |v|≤E, 0≤v-sum_j P_ij(d_j-d_i)≤exp(E) W_i/2, and v²≤exp(E) W_i. The scalar exponential Taylor remainder yields
    0≤g_i(z+d)-g_i(z)-g_i(z)sum_j P_ij(d_j-d_i)
       ≤ (exp(E)+exp(2E))g_i W_i/2.
The barrier exponential remainder is at most b_i d_i²/2, since d_i≥0. In particular the *genuine* vector R=Jd+F(z), using F(z+d)=0, satisfies
    0≤R_i≤2 [ g_i W_i+b_i d_i² ].                                  (7)
All statements with g_i=0 hold with that summand absent.

Now define a scalar convex function on [0,E],
    phi(t)=(exp(8t)-1)/(8 exp(8E)).
It has phi(0)=0, exp(-8E)≤phi'≤1, phi(t)≤t phi'(t), and for all t,v in that interval,
    phi(v)≥phi(t)+phi'(t)(v-t)+4 exp(-8E) phi'(t)(v-t)^2.
Apply this coordinatewise in (5), including the dummy coordinate d_0=0. The coefficient 4 exp(-8E)>2 for E≤1/100. It follows using (7) that
    J phi(d) ≤ diag(phi'(d))(Jd-R) = diag(phi'(d))(-F(z)) ≤ -F(z).
Multiply by the actual nonnegative inverse J^-1: h≥phi(d)≥exp(-8E)d. This proves (6). In particular no graph diameter, smallest edge weight, eigenvalue gap, or condition number appears; the nonlinear edge remainder is paid by the curvature of phi in the *same* edge directions, before applying the inverse. The argument also covers disconnected support and tiny tau; it is not the usual energy-norm self-concordant Newton estimate.

## 3. Normalized path and its dimension-independent speed

Let x_mu be the unique minimizer of -f+mu R on sum x=1, with multiplier lambda_mu from (3). It exists in the interior, and depends smoothly on mu, by the positive definite Hessian and constrained implicit function theorem. Euler's identity gives
    lambda_mu=f(x_mu)-mu sum x_i log x_i + mu,
    mu≤lambda_mu≤1+mu(log N+1).                                    (8)
Since every g_i≥0 and x_i≤1, (3) implies
    x_i≥mu a/lambda_mu ≥ 1/[N(1/mu+log N+1)].

Fix rho=epsilon/16, mu_min=epsilon/[100 N(1+log(16N/epsilon))], mu_0=10^6, and
    L=10+log(N(1/mu_min+log N+1)).
Along the whole normalized path |z_i|≤L-10. Put a dot on derivatives in log mu. From differentiating (3), multiplying by X, and the physical normalization derivative x^T dot z=0,
    D dot z = -mu (x*z-a1) - x dot lambda,              x*z coordinatewise.
Thus
    dot lambda = -mu x^T D^-1(x*z-a1)/(x^T D^-1 x).
The identity D1=mu(x+a1), positivity, and Cauchy-Schwarz in the D metric give
    x^T D^-1 x≥(sum x)^2/(1^T D1)=1/(2mu),
    0≤D^-1 x≤1/mu 1,      D^-1(x+a1)=1/mu 1.
The contribution from x*z in the ratio has absolute size at most L. The contribution from a1 has size at most 2 (numerator≤1/mu). The vector equation then shows
    |dot lambda|≤mu(L+2),    ||dot z||_infinity≤2L+2.                 (9)
The use of f of degree one is vital: the normalization constraint is retained, and no small denominator involving tau or a norm gap is lost.

At fixed mu the unconstrained root derivative with respect to lambda is
    dz/dlambda=-D^-1 x,    ||dz/dlambda||_infinity≤1/mu.
If S=sum x then
    -d log S/dlambda = x^T D^-1 x/S ∈ [ S/(mu(S+1)), 1/mu ].         (10)
The lower bound again is Cauchy-Schwarz and the exact D1 identity, now without imposing normalization. In any interval within .01 mu of lambda_mu, every S is between exp(-.01) and exp(.01), so the lower bound is >1/(3mu). This is a genuine scalar normalization method with no additional constraints in the Newton solve.

## 4. Constructive warm subsolutions, certified approximate solves, and normalization

We specify the full continuation to avoid assuming an oracle for either the root or its multiplier. All numerical constants below are deliberately loose. Write eta=min(10^-8,epsilon/1000). Each stage will retain a genuine subsolution at a trial multiplier lambda_hat, with
    |lambda_hat-lambda_mu|≤3mu eta,    ||z_hat-z_mu||_infinity≤4eta.

**Root subroutine.** Given any actual subsolution within .01 in log infinity norm of the requested root, find a subsolution within eta using O(log(1/eta)) approximate SDD solves. Every trial below is within .01 mu of lambda_mu, and the initial and all intermediate subsolutions stay within .02 of the normalized root. Throughout a log infinity neighborhood of radius one of them, min x_i≥exp(-L), sum x≤4, so g_i≤4 exp(L). The bound
    P=100(mu_0+1)exp(2L)
dominates ||J||_infinity, ||F||_infinity in these neighborhoods, by (3), (5), (8) and the multiplier proximity. In particular P has logarithm O(L), regardless of the spread of input entries or exponents.

Let h be the exact Newton solution and obtain an approximate h' with the actual residual check
    ||J h'+F(z)||_infinity≤mu delta,  delta=mu eta/(100P).
Then ||h'-h||_infinity≤delta. The exact point z+h is a subsolution. The approximate point has F_i≤P delta, so subtract the common shift eta/16 from z+h'. Common downward shifts by c decrease F_i by at least mu c, since g_i is unchanged. The new point is a true subsolution. Its root error is at most 8E²+eta/8, in particular ≤E/8+eta/8 while E≤.01. This stays below .01 and meets eta after O(log(1/eta)) steps with a predetermined iteration bound.

To obtain the checked residual using Theorem 2 of Pirazzini–Spielman (or standard SDD solvers), observe D≽mu/N I and ||X F||_2≤4 sqrt(N) P. A relative energy error xi produces coordinate error at most 4 N^(3/2)P xi/mu on the physical block, by energy restriction for the star and the SPD lower bound. Choose xi≤mu² delta/(100 N² P²). This suffices for the stated actual residual test by ||J||_infinity≤P. The logarithm of its inverse is O(L+log(1/eta)). The standard randomized SDD solver succeeds with constant probability at this tolerance; on failure of the actual residual check rerun with fresh randomness. Hence every accepted step is valid, and the expected work is nearly-linear per checked solve. F and J h' are actual sparse evaluations (1), (3), (4) or (5), without computing all entries of P_ij or an inverse. No assumption of exact dense Newton elimination is made.

**Multiplier routine.** Given a bracket for lambda_mu with every trial within .01 mu of it and a means of supplying a .01-close true subsolution for each trial, bisect the bracket. Use the root subroutine for each midpoint, giving z with root error≤eta below the root. The true mass S is in [S_hat,exp(eta)S_hat], S_hat=sum exp(z). If S_hat>1, the midpoint is below lambda_mu; if exp(eta)S_hat<1, it is above. Otherwise |log S|≤eta and (10) certifies |lambda_hat-lambda_mu|≤3mu eta. The retained z is within 4eta of z_mu by the lambda Lipschitz bound in (10). If the bracket first becomes of width≤mu eta, stop at its midpoint after one root-subroutine call; the same guarantees hold. These are sound decisions even when a mass test is exactly tied. The brackets below have width at most .001 mu, so O(log(1/eta)) evaluations suffice.

**Initialization.** At mu_0, let z_0=-log N 1 and lambda_0=mu_0(log N+1). At this actual uniform point f=1/N and g_i=m_i≤1, and F_i=-g_i. Thus z_0 is a subsolution for lambda_0 and a supersolution for lambda_0+1. These give a genuine multiplier bracket by comparison of root masses. For any trial in it use z_0-[(lambda-lambda_0)/mu_0]1 as a true subsolution, by common-shift monotonicity of F. The root is within 2/mu_0 of z_0 and this seed is within 3/mu_0 of the root: the original uniform residual magnitude is at most 1 throughout the bracket, and a common shift by 1/mu_0 produces enclosing sub/supersolutions. Hence the multiplier routine applies.

**Continuation.** Set t=1/[10^6(L+1)]. Repeatedly reduce mu by the factor 1-t (last step truncated at mu_min). From (9), the normalized log root changes by at most 2t(2L+2) and the true multiplier by at most 2t mu(L+2). The retained lambda_hat from the preceding stage is within 3mu eta. Hence the bracket lambda_hat ±10^-4 mu_new contains the new true multiplier. Every trial is within 2*10^-4 mu_new of that true multiplier. At each trial start with the actual previous z_hat minus the common constant .001, using the *same* old subsolution for all trials. To check that this seed is a true subsolution, evaluate (3) using the old mu and old multiplier, then change parameters and shift. The possible positive increase before the shift is at most
    10^-4 mu_new+(mu-mu_new)(|z_hat_i|+a exp(-z_hat_i))
    ≤mu_new[10^-4+2t(L+a exp(-z_hat_i))].
The downward shift pays at least .001 mu_new(1+a exp(-z_hat_i)), dominating this bound. This proof uses the previously retained actual subsolution, not just coordinatewise proximity of an arbitrary point. The distance of the seed to the new trial root is bounded by 4eta+2t(2L+2)+2*10^-4+.001<.01 by (9) and the lambda Lipschitz estimate. The multiplier routine therefore applies at each stage. The maintained bounds are proven inductively, including the final truncated step.

The number of stages is O(L log(mu_0/mu_min))=O(L²). Each performs O(log(1/eta)) root calls, each with O(log(1/eta)) checked linear solves. Each solve is on O(s+N) physical/auxiliary sparsity, and uses only inverse-polynomial-in-N/epsilon energy tolerance; the extra logarithmic factors of the SDD primitive are harmless. This proves the claimed total expected near-input polylogarithmic complexity. Only positive powers, log, exp and arithmetic are needed in scalar evaluations; the exponents are unrestricted real inputs in this model. In particular the implementation does not expand any monomial into degree 1/tau. All checks use the actual value of f, actual probabilities, and actual matrix-vector products. Bit rounding near arbitrary real-power evaluations is not established here.

## 5. Accuracy, actual unit input, and scopes

For an optimal simplex vector x*, possibly on its boundary, let w=(1-rho)x*+rho 1/N. By concavity f(w)≥(1-rho)f_*; each w_i≥rho/N. On the simplex R(x)≥-log N-1 for all positive x (the logarithmic barrier is nonnegative), whereas R(w)≤log(N/rho)-1. Optimality of x_mu at mu=mu_min gives
    f(x_mu)≥(1-rho) f_* - mu_min(2log N+log(1/rho)).
Since f_*≥1/N, the loss is less than epsilon f_*/8 with the prescribed constants. The final retained log point is within 4eta of log x_mu; normalizing its positive exponentials to mass one scales them by a factor in [exp(-4eta),exp(4eta)]. Thus the normalized point dominates exp(-8eta)x_mu coordinatewise. Homogeneity and monotonicity give at most an additional factor exp(-8eta), so f≥(1-epsilon)f_* (indeed better). G=f^tau inherits this relative guarantee because 0<tau≤1. Use the actual positive input-group coordinates normalized to mass one, raised to alpha, to output a q-unit vector. Its actual p-image norm is at least G/K and thus within relative epsilon of the required induced norm, by Section 1. Restore the initial scalar normalization if reporting the norm. This is not a relaxation value without an attainable primal vector.

The proof applies to arbitrary positive-weight sums of homogeneous geometric means of common degree tau≤1, with sparse probability exponents and the analogous literal rank-one edge/star representation for each probability exponent; we only claim the matrix norm theorem and its two-coordinate sparsity in the main result. The ordinary p=q=2 case already admits high-accuracy near-linear spectral methods (including Perron/M-matrix algorithms); the novelty is the complete nonlinear range, obtaining logarithmic accuracy dependence **without** an input-power separation, conditioning dependence, or sparsity exponent 3/2. For signed input outside the nonnegative setting the tractability premise fails; no claim there. No claim of an ordinary matrix multiplication exponent or practical hardware speed.

## Verification

A separate exact rational/interval fixture checks the actual sparse monomial derivatives, star Schur complement, actual common-multiplier subsolutions and transformed Newton comparison, physical continuation/normalization identities, and scalar constants. Finite exact checks support but do not replace the universal proof. See the immutable replay manifest.
