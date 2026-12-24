# Complete eventual matrix stabilization of arbitrary direct sums of graph tensors

24 December 2026. All fields, any fixed original order k>=2, arbitrary finite weighted graph components, arbitrary integer wire dimensions and arbitrary finite direct sums. The exact geometric conclusions import the named Nov/Dec 2026 spectral, variance, rectangular multiplication and heavy-edge theorems below; the arithmetic classification additionally imports the Dec 11 Schanuel result. These are asymptotic rank results, not a new scalar matrix multiplication exponent, finite rank bound, hardware measurement, or an unrestricted arbitrary-coefficient-tensor classification.

## 0. Main theorem

Write T as a direct sum of m>=1 nonzero ordinary graph tensors T_i on the same k labeled legs, with independent integer wire dimensions q_{i,e}>=1. Let w_{i,e}=log_2 q_{i,e}, including zero weights. For cuts S of the old vertex set define

    c_i(S)=sum_{e crossed by S} w_{i,e},   c(S)=(c_i(S))_i,
    r_i(S)=2^{c_i(S)},                   M=max_S sum_i r_i(S).

If some edge has positive weight in at least one summand, this maximum is the largest bipartite flattening rank of T: every nontrivial cut of the direct sum is block diagonal, and M>m. Trivial cuts in this formula contribute m, not the actual trivial-cut rank one; they are strictly nonmaximal in this case. If all edges have weight zero, T is the m-symbol diagonal and all ranks below equal q m immediately. Ignore old vertices isolated in every summand for cut-profile calculations (they remain legitimate old tensor legs, and can carry block labels).

Call a three-way partition P,F,C of the active old vertices **critical** if P,C are nonempty and c(P)=c(C), with both attaining M. The middle F may be empty (the two-block case). Set

    a_i = w_i(P,C),  h_i = w_i(P,F)=w_i(F,C),
    pi_i = r_i(P)/M = 2^{a_i+h_i}/M,
    b = log_2 q,
    L_PFC(t) = log_2 sum_i pi_i 2^{h_i t/2 - a_i t^2/4}.

The displayed equality of the two h_i follows from the equal component cut profiles, not an assumption of equal total ranks alone.

For EVERY sufficiently large integer q, the exact external-product rank is

    log_2 Rtilde(T external E_q)
       = b + log_2 M + max_{critical P,F,C, 0<=t<=1}
                            [ L_PFC(t) - b t^2/4 ].                  (1)

Here E_q is a rank-q matrix on TWO NEW legs. With T_i all graph tensors, no unknown higher-order graph support function enters (1). We give a finite effective lower bound on b sufficient for exactness in Section 3 (depending only on the finitely many old cut profiles and weights).

Consequences:

* Exact finite stabilization to q M occurs if and only if there are no two strictly nested maximizing cuts on the active old vertices with IDENTICAL component rank vectors (r_i)_i. If such a pair exists, Rtilde(T external E_q)>q M for EVERY q>=1, not merely sufficiently large q.
* Put H_* = max_critical sum_i pi_i h_i. If H_*>0,

      log_2[Rtilde(T external E_q)/(q M)]
                  = H_*^2/(4 log_2 q)+O((log q)^(-2)).               (2)

  This identifies the exact leading coefficient, not only the known general O(1/log q) rate. If H_*=0, (1) is exact saturation with zero error.
* Conditional on Schanuel, after an effectively identifiable eventual winning critical profile, there is a complete arithmetic dichotomy. A stabilizer has eventual integer rank qM. A nonstabilizer with a heterogeneous winning multiset of pairs (A_i,H_i)=(2^{a_i},2^{h_i}) has transcendental rank for EVERY sufficiently large q. In the homogeneous case all pairs equal (A,H), H>1, and rank is algebraic iff q A is an integer power of the primitive integer base of H; otherwise transcendental. The possible large-q algebraic exceptions are thus one explicit geometric sequence of integers (possibly empty).

For m=1, the dominant-edge result is already available in work of Winters and Grenfell. The new result here is the nonlinear positive spectral sum across arbitrary MANY different graph components, exact simultaneous collapse to a common three-block profile at high q, the full individual direct-sum cut criterion and the arithmetic consequences. General arbitrary-coefficient tensors are addressed by the critical-core localization in [HYPERGRAPH.md](HYPERGRAPH.md) §5 and [GROUPED-HYPERGRAPH.md](GROUPED-HYPERGRAPH.md) §2, not by (1).

## 1. Spectral normalization and near-anchor projection

We use standard Strassen duality and the compatible CAT(0) spectral space theorem (OpenAI Nov 24; Zhou 2611.38525v3 Thm 3.15). At any spectral point for k+2 sites normalize their full shared-label price to one. Let anchors A,B be the two new matrix sites, D=d(A,B)<=1, delta=1-D. For each old vertex x_j write P_i(x)=sum_e w_{i,e} d(x_u,x_v). For the old site set let s_old be its shared-label price, 0<=s_old<=1. If positive, compatible price normalization and additivity on the OLD subsystem give exactly

    H_T(x)=s_old log_2 sum_i 2^{P_i(x)/s_old}.

This is NOT ordinary additivity on padded k+2 legs, which would generally be false. Coincident old sites are first grouped; direct sums still commute with such grouping up to mutual restriction (only matching block labels survive). If s_old=0 all old sites coincide, H_T(x)=0. The function s log sum exp(P/s) is nondecreasing in positive s (entropy derivative); thus in all cases

    H_T(x) <= F(P(x)),   F(v)=log_2 sum_i 2^{v_i}.
    J_b(x)= b D + F(P(x)).                                           (3)

The actual external tensor has price bD+H_T(x), and its maximum is at least b+log_2 M by the ordinary flattening separating the anchors and an old maximizing cut. Consequently the surrogate maximum J_b is also >=b+log_2 M. It is attained: the finite list of two-leg prices comes from a compact spectrum. All prices and weights in the proof refer to the full shared normalization.

We require the new endpoint-sensitive estimate from the endpoint-sensitive geometric argument. It follows directly from Dec22, *A three-group formula for the universal asymptotic rank exponent of tensors*, https://hexagonmath.org/pdf/2612.05934v1, Thm 2.2:
for each old x there exists y on AB at fraction t with

    d(x,y)^2 <=4(1-D^2)t(1-t) <=8 delta t(1-t).                      (4)

For completeness, write positive masses p_A,p_B,p_x summing to one, c=p_A+p_B, t=p_B/c. CAT(0) weighted squared-distance convexity and the two-point weighted-square minimum give
V(p)=min_z sum p_j d(x_j,z)^2 >= (p_A p_B/c)D^2+c p_x d(x,y)^2.
Divide by 4p_A p_B p_x. The first term D^2/(4cp_x) is >=D^2, the second is d(x,y)^2/(4ct(1-t)). The theorem says the infimum of the quotient is <= the squared triple shared price <=1. Approximate the infimum, then pass to a subsequence on the compact segment AB; no locally compact spectral space or attained positive-simplex optimizer is assumed. The resulting limit proves (4), including zero radii, coincident sites, and delta=0.

Project all ACTIVE vertices this way. Sort their t_j. Let S_u be the subset with t_j<u for 0<u<1, and z=integral_0^1 c(S_u) du, a convex combination of finitely many cut profiles. Graph prices on the segment satisfy P_i(y)=D z_i exactly, by summing the elementary threshold identity for distances on a line. Define W0=max_i sum_e w_{i,e}>0, all c_i in [0,W0]. From (4), max displacement <=sqrt(2delta), and edgewise distance transport in both directions yields

    ||P(x)-z||_infty <=W0 delta+2 W0 sqrt(2delta) <=4 W0 sqrt(delta).

By convexity F(z)<=max F(c)=log M. Also F is 1-Lipschitz in the infinity norm. At a maximizer of J_b, F(P)>=log M and P_i<=W0, hence

    0<=delta <= (W0+log m-log M)/b <= C0/b,
    F(z)>=log M-4 W0 sqrt(delta),                                 (5)

where take C0=max(1,W0+log m-log M).

## 2. Strict convexity gives a uniform finite weighted cut gap

This is the central new transfer: despite arbitrary weighted direct sums and the unknown full graph support at large order, the tangent graph has a uniformly separated cut optimum as b grows.

Let the finite set of DISTINCT cut profile vectors be C0_set, and its maximum subset Cmax={c:F(c)=log M}. Write g=log M-max_{c not in Cmax}F(c)>0 (the trivial zero vector is nonmaximal). For the softmax lambda_i(v)=2^{v_i}/sum_j2^{v_j}, the Hessian of F is (ln 2)(diag lambda-lambda lambda^T). On the box [0,W0]^m, each lambda_i>=2^{-W0}/m. For v with mean subtracted, v^T Hess F v >=kappa ||v||_2^2 with kappa=(ln 2) 2^{-2W0}/m. More generally the same lower bound holds with the norm of the orthogonal projection Pi_0 onto the zero-sum subspace. This follows by the variance formula sum_{i<j}lambda_i lambda_j(v_i-v_j)^2 and sum_{i<j}(v_i-v_j)^2=m||Pi_0 v||^2.

If there is more than one maximum profile, D_*^2=min_{c,d distinct in Cmax}||Pi_0(c-d)||^2>0: a constant-vector difference between equal F values must be zero. Put gamma=min(g/2,kappa D_*^2/8), or gamma=g/2 when the maximum profile is unique. For any convex combination z=sum_v alpha_v v, let ell be the largest mass on a single maximizing profile (zero if absent). We claim

    F(z)<=log M-gamma(1-ell).                                    (6)

Indeed Jensen loss is at least (kappa/2) sum_{v<z'} alpha_v alpha_z' ||Pi_0(v-z')||^2 by strong convexity on the box (subtract its quadratic on the zero-sum subspace). Let u be total maximum mass. Nonmaximal profiles give gap >=g(1-u). Pairwise products among max profiles sum to at least u(u-ell)/2, since sum alpha_v^2<=ell u. If u>=1/2 these contribute at least kappa D_*^2(u-ell)/8. If u<1/2 the nonmax gap already >=(g/2)(1-ell). This also handles a unique maximizing vector. Thus (6) holds without an assumption about the threshold chain.

It follows from (5),(6) that for some c* in Cmax,

    ||P(x)-c*||_infty <=4 W0 sqrt(delta)(1+W0/gamma),               (7)

since ||z-c*||_infty<=W0(1-ell), including ell=0. The following number is strictly positive:

    eta=min_{c in Cmax, v in C0_set, v!=c} lambda(c) dot (c-v)>0.

To see strictness, the tangent inequality F(v)>=F(c)+lambda(c)dot(v-c) is strict unless v-c is constant. Since F(v)<=F(c), it gives a strictly negative dot product for any nonconstant difference. A nonzero constant difference has strictly smaller F and the same conclusion. Thus all weighted old-graph maximizing cuts at lambda(c) have EXACTLY profile c. By the softmax Lipschitz bound ||lambda(P)-lambda(c)||_1<=2 ln2 ||P-c||_infty, variation by <=eta/(4W0) in (7) preserves a weighted gap at least eta/2 to every other profile; identical profiles stay tied for ALL lambda.

Explicitly, it suffices to take

    b >= C0 [ (16 W0^2/eta)(1+W0/gamma) ]^2 .                      (8)

Then (7) gives <=eta/(4W0) as stated. All constants are finite and determined by the old integer wire dimensions. (The deliberately large constants are not claimed optimal.) In particular the weighted tangent graph at every maximizing x has a gap uniform in q. The argument does not assume convexity of the set of actual spectral points.

## 3. Heavy-edge exactness and proof of (1)

At a J_b-maximizing spectral point, the gradient of (3) in the edge lengths is the nonnegative weight matrix

    W'_e=sum_i lambda_i(P(x)) w_{i,e}   on old edges,
    W'_{A,B}=b, and zero on all other edges incident to A,B.

It supports the actual spectrum: convexity gives J_b(x')>=J_b(x)+linear gradient dot (edgeprice(x')-edgeprice(x)); the maximality of x forces the last dot product <=0. Thus the price of this *single weighted graph* at x is its exact optimum.

The maximum old cut of W' has a gap >=eta/2 to all distinct-profile cuts, by Section 2. Every maximizing full cut separates A,B for b>W0, and a cut not separating them loses at least b-W0. Let beta be total full weight minus maximum cut weight; 0<=beta<=W0. If beta=0 the graph is bipartite and its graph-rank price is the cut by enumeration. Otherwise let g' be the cut gap capped at beta. With b>=W0+eta/2, g'>=min(beta,eta/2), so beta^2/g'<=max(W0,2W0^2/eta).

Invoke the strongest contemporary **actual geometric exactness and rigidity**, not just a conjectural L3 equality: Mack Grenfell, *When three blocks determine the asymptotic rank of a graph tensor*, https://hexagonmath.org/pdf/2612.03430v2 (Dec 24), Thm 1.1 condition (1.2) with 2^13 beta, and Section 1.2 inequalities (1.9). Whenever total weight W>=beta^2/g'+8192 beta, the CAT(0) relaxation equals the true graph optimum and every maximizing distance table on positive-degree vertices is its two fixed max-cut shores plus one free set (possibly empty), with the latter a single site and weights to either shore equal. This applies to our W' with

    b >= 2 W0 + eta + max(W0,2 W0^2/eta) + 8192 W0,                (9)

a safe sufficient condition. We use the theorem with its full normalized mass tests; actual CAT(0) spectral points obey these tests. This in turn imports the November exact rectangular and spectral geometry results.

If beta=0, take an optimal flattening for the tangent graph. The tangent inequality makes it a J_b-maximizer as well; its old profile is maximizing c* and J_b=b+log M. If beta>0, the actual J_b-maximizing x has the rigid table from Grenfell. Its external A,B ends are in fixed opposite shores, not free: each has only one incident edge of positive weight b, so cannot have half incident weight on each shore or be independently flipped freely in a maximum cut. Old vertices in the free set F give the middle block, all at the same site, and other active old vertices form P,C. Both old endpoint cuts (F all on either shore) are maximal for the weighted tangent; they have identical profile c* by (8). Thus P,F,C is critical. Positivity of every lambda_i ensures that the union of active old vertices equals the positive-degree old vertices of W'. The positions of old common-isolated vertices can be ignored in J_b.

Grenfell's metric has D=1-t^2/4 and the sum of the two third-site distances 1+t/2 (his parameter is t/2). Its t is H/(M_weight-H) where H is one-half the weighted free degree, <=beta<=W0, M_weight>=b, so 0<=t<=1 by (9). For critical a_i,h_i the graph scores are

    P_i=a_i(1-t^2/4)+h_i(1+t/2).

Insert this and D into (3), giving the RHS of (1). If F is empty, the value is just b+log M. This proves an upper for actual rank without asserting that J_b equals actual price at arbitrary points.

For the converse every critical partition with F nonempty can be realized by grouping the old factors into P,F,C and the two new E_q legs into P,C. Original isolated vertices can be put in any nonempty group. Because every group has an old vertex, the original direct sum remains a direct sum on the three positions after grouping: block-label equality restricts the grouped local spaces to matching labels. Internal graph edges give nonzero local vectors and can be removed separately per block by local maps. We obtain the direct sum of ordinary triangles with three wire log widths (b+a_i,h_i,h_i). The common contact spectral point with

    theta_a=1-t^2/4,        theta_b+theta_c=1+t/2

exists for every 0<t<=1 by the exact rectangular exponent of Vassilevska Williams (late Nov 2026 primary, https://people.csail.mit.edu/virgi/rectangularmultopt.pdf): the support U(a,h,h)=a+h+h^2/(4a) for a>=h>0 is differentiable at a=1,h=t, and every maximizing spectral point has these indicated derivatives. At t=1 use a limit from below. At t=0 use the cut limiting contact or directly the flattening. The SAME spectral point evaluates every summand; Strassen additivity now applies on all three grouped positions. Grouping and local projections cannot increase rank. Therefore every candidate in (1) is a genuine lower. If F empty take q M directly. This proves (1) with (8),(9) sufficient. No assumption of exact L3 for arbitrary graphs away from the heavy-edge regime was used.

## 4. Nonstabilization criterion and sharp leading coefficient

If a strictly nested pair of maximal old cuts P subset Q has identical profile, set F=Q minus P, C=complement Q. P,F,C are nonempty active groups and critical because r_i(C)=r_i(Q). Conversely a critical partition with nonempty middle gives these nested cuts. Such a partition HAS some h_i>0. If all h_i=0, F has no graph edge to either shore in any component. Since F is nonempty in the active set, some component has an internal positive edge in F. Extend cut P by a subset splitting it. All old crossing edges keep their status, each component cut rank stays at least the old r_i, and that component increases strictly. This contradicts M. Thus H_*>0 exactly when the criterion has an obstruction.

In this case for every q>=1, not necessarily satisfying (8),(9), the contact lower in Section 3 for the offending partition has value b+log M at t=0 and derivative sum_i pi_i h_i/2>0 there. Some sufficiently small positive t gives strict >b+log M for every finite b. If no such nested pair, all critical groups have empty middle, so (1) gives eventual equality. This proves the claimed iff, including monotonic persistence of equality beyond cutoff.

For any critical partition write H=sum pi_i h_i and hmax=max h_i. L(t)=H t/2+O(t^2) uniformly on a small interval (finite set of profiles). Since L(t)<=hmax t/2, any maximum of L(t)-b t^2/4 on [0,1] with value >=0 lies at t<=2 hmax/b. For large b the interior optimum when H>0 therefore has t=O(1/b). Completing the square in the linear and -bt^2/4 terms gives an upper H^2/(4b)+O(b^-2); testing t=H/b gives the matching lower. Empty middle gives identically zero at t=0. Maximize over finitely many partitions to prove (2).

## 5. Complete eventual arithmetic dichotomy (additional Schanuel input)

Use NATURAL logs only in this section: b=ln q, a_i=ln A_i, h_i=ln H_i, where A_i,H_i integers as defined in Section 0. Critical partitions define analytic functions near zero
L(t)=ln sum_i pi_i exp(h_i t/2-a_i t^2/4), and envelope f_b(t)=L(t)-b t^2/4. The value in (1) in natural logs is b+ln M+max f_b. All coefficients pi_i are rational.

If nonstabilizing, some critical Hbar=sum pi_i h_i>0 and its positive value wins over any identically zero profile for large b. For a profile with Hbar>0, f_b is strictly concave on [0,1] once b/2>max |L''|, and the unique maximizer lies in (0,1) for large b. The analytic implicit function theorem at (t,x)=(0,0) of
    t=2 x L'(t),  x=1/b,
defines t(x) with derivative Hbar>0 at zero. Its envelope g(x)=L(t(x))-t(x)^2/(4x) is analytic at zero (t(0)=0), with positive first-order coefficient. There are finitely many critical profiles, so eventually one winning germ dominates every other nonidentical germ by its first distinct Taylor coefficient.

Two positive-envelope germs agree iff their L(t) are identical near zero: view as functions of b, and differentiate the attained value to obtain d/db max f_b = -t_b^2/4. Both t_b>0 force equal t_b if the envelopes agree. The map t(x) has derivative Hbar>0 at zero, so it ranges over an open interval and the L functions agree there. Conversely identical L gives identical envelope. Exponentiating L, equality of these finite sums is precisely equality of the weighted multisets of pairs (A_i,H_i) after consolidating equal pairs: exp of distinct quadratic-linear exponent polynomials h_i t/2-a_i t^2/4 is linearly independent. Entire analytic continuation followed by t→+infinity proves this last assertion by ordering first by least a_i and among these largest h_i, dividing by the dominant exponential, and inducting.

Thus the eventually winning positive L profile is unique up to identical consolidated weighted multiset. The use of *germ equality*, not approximate comparison of close finite values, is essential. Under Schanuel, prime logarithms are algebraically independent, by applying it to their rationally independent tuple with algebraic exponentials. Taylor coefficients of L, of implicit t(x), and of g(x) are rational polynomials in the finitely many prime logs of the old graphs, obtained recursively from power series (pi_i rational and L(0)=0). Distinct germs can therefore be compared by enumerating their coefficients until the polynomial difference is symbolically nonzero, then certifying the sign by interval approximation. Test identical multisets first, so this always terminates. This computes the eventual winning multiset. If one also wants an explicit large-q threshold for which the analytic dominance persists, use Macintyre–Wilkie decidability of real exp conditional on Schanuel: the fixed finitely many envelope comparisons for all b>=B are first-order with rational-definable constants, and eventual dominance guarantees a search over integers B halts. None of this is needed for the nonarithmetic criterion (1).

We now show that an algebraic maximum for sufficiently large q of a winning positive profile forces t rational, and then forces homogeneous pairs.

At optimum let u_i=b+a_i=ln(q A_i)>0, ell_i=h_i t/2-u_i t^2/4, y_i=exp(ell_i)>0 and lambda_i=pi_i y_i (unnormalized). The rank divided by qM is sum lambda_i. Write U=sum lambda_i u_i, H=sum lambda_i h_i. Stationarity gives t=H/U with U>0, H>0.

If sum lambda_i is algebraic, apply Schanuel exactly as in the independently audited positive-exponential-max theorem ([arithmetic and topology result, SEMIALGEBRAIC.md Sections 1–2](https://github.com/Zer0codestuff/fast-matrix-multiplication/blob/1fb948a84be61a187c3d2e57a0670d195f3325aa/results/asymptotic-rank-arithmetic-topology/SEMIALGEBRAIC.md)). A direct verification here: let X be the tuple of logs of all distinct primes in q,A_i,H_i. Choose a basis of the ell_i modulo the Q-span of X from the ell_i themselves. Let its size be r. All ell_i are algebraic over Q(X,y_i), since t=H/U is a rational function of these parameters. Each y_i is a positive rational monomial in the primes and the r basis exponentials. Schanuel on the combined Q-independent arguments makes the chosen basis exponentials algebraically independent over the algebraic numbers (also jointly with X). If r>0, the positive sum sum pi_i y_i is a Laurent polynomial after clearing rational exponents, with some nonconstant monomial and nonzero positive coefficient; distinct monomials cannot cancel, so it cannot be algebraic. Thus r=0, all ell_i rational linear combinations of X, all lambda_i algebraic.

Consequently
    sum_i lambda_i ell_i = t H/2 - t^2 U/4 = H^2/(4U)
is a LINEAR form in the prime logs with algebraic coefficients. Algebraic independence of X converts H(X)^2=4 U(X) J(X) to a polynomial identity, where H,U,J are algebraic linear forms and U is not zero. Polynomial unique factorization gives U divides H, so t=H/U is an algebraic constant. The rational-linear log combinations ell_i now imply EACH prime exponent e_p(H_i)t/2-e_p(q A_i)t^2/4 is rational (compare algebraic coefficients using algebraic independence). If t not rational, choose any nonzero e_p(q A_i); its condition gives a rational relation t^2=v t+w, since the quadratic coefficient is nonzero and t irrational. Comparing the irrational part in all prime equations gives 2 e_p(H_i)=v e_p(q A_i) for every i,p. Then h_i=v u_i/2 for all i and stationarity gives t=v/2 rational, a contradiction. Thus t is rational.

For all sufficiently large q the positive stationary t is small (indeed t<=max h_i/b). For distinct fixed pairs (A_i,H_i), the exponent difference vectors of radicals
    R_i=A_i^{-t^2/4} H_i^{t/2}
are nonzero and every coordinate has absolute value <1/2. To see the nonzero assertion: if H_i differ, some distinct integer prime exponents differ by >=1 and the t/2 term dominates the quadratic difference for small t; if H_i equal but A_i differ, the quadratic term is nonzero. Let N clear the rational exponents of R_i, Kc=Q(zeta_N), E=Kc(p^{1/N}:p divides some A_i H_i). This is finite Galois over Kc, with radical character transformations in roots of unity. Two R_i have the same character iff their ratio lies in Kc. A positive real rational radical in an abelian cyclotomic field has degree <=2: if its minimal exponent denominator is d, its dth power is rational, and its absolute field norm makes d divide its degree, so degree exactly d. The real subfield Q(radical) is Galois (abelian), and all roots of x^d-radical^d must be real, forcing d<=2. Hence exponent coordinates of such a radical are half-integers. Our small nonzero differences cannot qualify. Distinct fixed pairs have DISTINCT characters and are linearly independent over Kc by character averaging. This uses no unproved assertion about a full radical monomial basis.

The stationary equation sum lambda_i(h_i-t u_i)=0 has algebraic coefficients and prime logs, so separates over each prime under Schanuel. With t rational, factor the common q^{-t^2/4} out of lambda_i=pi_i q^{-t^2/4}R_i. Each resulting prime equation is a rational linear combination of distinct radical characters R_i. Consolidate equal (A_i,H_i); their weights are positive and their coefficient in this prime equation identical apart from those weights. Character independence forces every individual coefficient zero:

    e_p(H_i)=t e_p(q A_i),    or equivalently h_i=t(b+a_i) for ALL i.

For large q, comparing any two such equations gives h_i-h_j=t(a_i-a_j). As t→0 and old data fixed, all h_i must be equal, then since t>0 all a_i equal. If the eventual winning profile is heterogeneous, this is impossible for every sufficiently large q, so every such rank is transcendental conditional on Schanuel.

In the homogeneous case write A_i=A, H_i=H>1. The maximum is explicit, t=ln H/ln(q A), and the previous necessity and direct sufficiency give algebraicity iff t is rational. Write H=s^v0 with primitive integer s>1 (gcd of its positive prime exponents one). Rational commensurability of logs of positive integers is by unique factorization precisely q A=s^v for an integer v>=1. The allowable integer q are then s^v/A for A dividing s^v, a single eventual geometric sequence or the empty set; otherwise rank is transcendental. Tied eventual winning profiles have identical multisets, so homogeneous classification is well-defined. Stabilizing families have eventual rank qM, an integer, without Schanuel. This completes the arithmetic assertion.

## 6. Prior gate, scope, and exact replay

* Yilin Liu, *A uniform exponent bound for asymptotic tensor rank*, https://hexagonmath.org/pdf/2611.00972v1 Thm 5.1 proves the limit of external matrix stabilization. Tejasvi Singh Tomar, *Euclidean prices for tensors and graphs*, v8 https://hexagonmath.org/pdf/2612.00226v8 §7.7 Prop 7.11 and Remark 7.12 give a sharp general O((log M)^2/log q) log-error rate up to order-dependent constants, not the individual direct-sum exact formula or criterion. The proof of (4) is given in §1; [HYPERGRAPH.md](HYPERGRAPH.md) §5 extends the antichain sufficiency criterion to arbitrary coefficient direct sums.
* Grenfell Dec24 v2, Theorem 1.1 and §1.2 (direct primary cited in §3), is the essential SINGLE weighted-graph dominant-edge exactness comparator and dependency; we explicitly do not reprove or claim novelty for m=1. Wang–Cao–Li–Gao, [arXiv:2611.37796v1](https://arxiv.org/html/2611.37796v1), Theorem 34 and Corollary 35, already give the exact eventual three-block value, leading correction, and zero-correction stabilization for a single graph. Josh Winters, [Hexagon:2612.03636v1](https://hexagonmath.org/2612.03636v1), Dec 17, also gives exact eventual values for dominant edges and bipartite heavy-edge sets. Zhou 2611.38525v3 develops graph/hypergraph support and spectral definitions. General graph support at unbounded order away from heavy-edge regime remains open.
* Dec22 Ganz, *A finite test for universal inequalities of asymptotic tensor rank*, https://hexagonmath.org/pdf/2612.05887v1, concerns universal polynomial inequalities, not exact individual spectral maxima, stabilization, or their arithmetic. Dec22 three-group formula https://hexagonmath.org/pdf/2612.05934v1 gives exact **arbitrary-format universal rank exponents** and supplies our variance input; it is not a classification of a fixed direct sum's stabilized rank.
* All 2026 sources are named recent, possibly unrefereed dependencies. Schanuel input separately from the geometry: OpenAI Dec11 https://github.com/openai/math/tree/main/preprints/Schanuels-conjecture-December-11-2026; independent formal verification status https://math.mit.edu/~drew/schanuel/. The arithmetic section does not claim a new proof of Schanuel or real exp decidability. Other conclusions do not use Schanuel. No numerical estimate of absolute running time.
* Fresh arXiv, Hexagon and GitHub searches Dec24 for matrix stabilization, exact finite stabilization, maximal rank-profile cuts, direct sums and heavy-edge graph exponents located the above primary comparators; no same-scope direct-sum stabilization law found.

The exact verifier controls the nested equal-profile/critical partition equivalence for graph direct sums (including isolated vertices), rational Jensen and contact identities, and rational leading-constant and candidate arithmetic fixture calculations. These finite checks supplement, not replace, the mathematical proof.
