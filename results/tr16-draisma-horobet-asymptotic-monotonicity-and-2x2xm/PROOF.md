# Monotone decrease of the average number of critical rank-one approximations

Problem: OpenProblemsInNLA TR-16, Conjecture 1.3 of Draisma and Horobet [DH].
Companion program: `verify.py` (Python standard library only).

## 1. Results

Let p >= 3, n_1,...,n_{p-1} >= 2, and let G be an n_1 x ... x n_p tensor with independent N(0,1) entries.
N(G) is the number of critical points of Z -> ||G-Z||^2 on the manifold of nonzero real rank-one tensors.
Put

    a(n_1,...,n_{p-1},m) = E N(G) with n_p = m,      d = sum_{i<p} (n_i - 1).

Conjecture 1.3 of [DH] states a(n_1,...,n_{p-1},m) <= a(n_1,...,n_{p-1},m-1) whenever m-1 > d.

**Notation.** The tangent directions at a point of the product of the first p-1 projective spaces form
R^d = R^{n_1-1} + ... + R^{n_{p-1}-1}. An index pair {a,b} is a *cross pair* if a and b lie in different blocks.
D_A is the number of cross pairs. A_0 is the random symmetric d x d matrix that vanishes inside the
blocks and has independent N(0,1) entries at the cross pairs. GOE_k is the Gaussian law on Sym_k with independent
entries, variance 2 on the diagonal and 1 off it. Finally

    c' = 2^{-d/2} prod_{i<p} sqrt(pi)/Gamma(n_i/2).

**Theorem A (all formats).** Let H ~ GOE_d, lambda ~ N(0,2) and A_0 be independent, and K = H - lambda I + A_0.
There are constants C, C_2 depending on n_1,...,n_{p-1} with

    a(n_1,...,n_{p-1},m) = L + C/m + C_2/m^2 + O(m^{-3}),        L = c' E|det K|,                       (1.1)

    C = (c'/16) int_{RP^{d-1}} d xi  E[ (xi^T A_0 xi)^4 (det K|_{xi^perp})^2 delta(K xi) ]  >  0.        (1.2)

Hence a(...,m-1) - a(...,m) = C/m^2 + O(m^{-3}). For every format there is an m_0 such that the inequality of
Conjecture 1.3 holds strictly for all m >= m_0.

In (1.2) delta(K xi) is the density at 0 of the vector K xi in R^d. The formula is explicit. For 2 x 2 x m,

    C(2,2) = (1/64) int_0^{pi/2} [ 9 sin^4 a / nu^{5/2} + (135/4) sin^6 a / nu^{7/2} ] da = 0.134933829...,
    nu = 2 - (3/4) sin^2 a.

**Theorem B (2 x 2 x m, every m).** a(2,2,m) < a(2,2,m-1) for every integer m >= 4. So Conjecture 1.3 holds, with
strict inequality, for the whole family 2 x 2 x m.

Theorem B is computer assisted. Its analytic reduction is proved in Sections 5 to 7. The final inequality is
established by outward-rounded interval arithmetic in `verify.py`. Theorem A does not depend on numerical computation.

**What was known.** [DH] proved a determinant formula for a(...), tabulated floating-point values and stated the
conjecture. According to the TR-16 record supplied with this task, the only previous result on the conjecture was
strict monotonicity of a(2,2,m) for m >= 3*10^103 + 3 (Carptopus, 2026-11-28). I did not check that record independently.

**What remains open.** For formats other than 2 x 2 x m, Theorem A gives no explicit m_0, so the finite range
d+1 < m < m_0 is not covered. Conjecture 1.3 is therefore *not* fully resolved here. Monte Carlo runs for (2,2), (2,3),
(3,3), (2,2,2), (2,2,2,2) and (2,...,2) with eight 2's showed no violation, but this is evidence and not proof.

## 2. Reduction to a quadratic form

Let N = prod_{i<p} n_i and view G as an N x m matrix. Let X^ = prod_{i<p} RP^{n_i-1}. A point is written
x = x_1 (x) ... (x) x_{p-1}, a unit vector of R^N defined up to sign.

**Lemma 2.1.** Suppose m >= d+1. Almost surely N(G) is the number of critical points on X^ of
h_W(x) = x^T W x / 2, where W = G G^T ~ Wishart_N(m).

*Proof.* A rank-one tensor is Z = x v^T with v nonzero. The tangent space at Z is spanned by x R^m and by the u v^T
with u tangent to the cone over X^ at x, u perpendicular to x. Orthogonality of G - x v^T to x R^m gives v = G^T x.
Orthogonality to u v^T gives u^T G v = u^T W x = 0, because u^T x = 0. This is the critical equation of h_W, and v is
nonzero if and only if x^T W x > 0. The set of G with G^T x = 0 for some x in X^ has codimension at least m - d > 0. QED

**Local data at x.** Choose an orthonormal basis e_a (1 <= a <= d) of the tangent space, each e_a obtained from x by
replacing one factor x_i by a unit vector orthogonal to it. For a cross pair {a,b} let e_ab be obtained by replacing both
factors. The vectors x, e_a, e_ab are orthonormal in R^N. We use the product of round metrics on X^ (volume
vol(X^) = prod_{i<p} pi^{n_i/2}/Gamma(n_i/2)). For a symmetric N x N matrix H and h_H(x) = x^T H x/2 the gradient and
covariant Hessian are

    g_a = e_a^T H x,       K_ab = e_a^T H e_b - lambda delta_ab + A_ab,   lambda = x^T H x,              (2.1)

with A_ab = e_ab^T H x for cross pairs and A_ab = 0 otherwise.

**Lemma 2.2 (Schur form of the determinant formula).** Let M = m-1 >= d. With independent W' ~ Wishart_d(M),
U ~ chi^2_{M-d+1} and A_0,

    a(n_1,...,n_{p-1},m) = 2^{-d} [prod_{i<p} sqrt(pi)/Gamma(n_i/2)] [Gamma((M-d+1)/2)/Gamma((M+1)/2)]
                           E| det( W' - U I + sqrt(U) A_0 ) |.                                           (2.2)

*Proof.* By the Kac-Rice formula (coarea formula on the incidence manifold {(x,G): g=0}; see [AT, AW]),
a = int_{X^} dx E[ |det K| delta(g) ]. The rows r = G^T x, b_a = G^T e_a, c_ab = G^T e_ab are independent standard
Gaussian vectors in R^m, g_a = b_a . r, and K = (b_a . b_b) - |r|^2 I + (c_ab . r). Given r, the density of g at 0 is
(2 pi |r|^2)^{-d/2}. Given also g = 0, the vectors b_a are standard Gaussian in the (m-1)-dimensional space r^perp,
and c_ab . r = |r| A_ab with A_ab standard. Finally |r|^2 ~ chi^2_m, and weighting by (|r|^2)^{-d/2} turns this law into
2^{-d/2} Gamma((m-d)/2)/Gamma(m/2) times chi^2_{m-d}. Collect constants. QED

For 2 x 2 x m, with M = m-1 >= 2 and sigma_x the 2 x 2 exchange matrix,

    a_M := a(2,2,M+1) = (pi/(2(M-1))) E| det( W' - U I + sqrt(U) z sigma_x ) |,
    W' ~ Wishart_2(M), U ~ chi^2_{M-1}, z ~ N(0,1).                                                      (2.3)

## 3. The expansion in 1/m

For H in Sym_N let N(H) be the number of nondegenerate critical points of h_H on X^. These are isolated real solutions of a
polynomial system of fixed degrees, so N(H) <= N_max. For almost every H all critical points are nondegenerate (Sard, applied to
the projection of the incidence manifold {(x,H): g=0} to Sym_N). Moreover

    N(aH + bI) = N(H) for a != 0, b real.                                                               (3.1)

Let m be large, eta = m^{-1/2} and H = (W - mI)/sqrt(m). Let rho_eta be the density of H, and
rho = const * exp(-tr H^2/4) the GOE_N density. By (3.1), a(...,m) = int N(H) rho_eta(H) dH. Write d for the matrix of operators
d_ij = ((1+delta_ij)/2) d/dH_ij, so that tr(Theta d) is the derivative in direction Theta, and p_k(d) = tr(d^k).

**Lemma 3.1.** There are polynomials q_j on Sym_N, q_0 = 1, q_j(-H) = (-1)^j q_j(H), with
int | rho_eta - rho sum_{j<6} eta^j q_j | dH = O(eta^6). Moreover

    q_2 rho = [ 2 p_4(d) + (8/9) p_3(d)^2 ] rho.                                                         (3.2)

*Proof.* On I + eta H > 0 the density is c(m) det(I+eta H)^{(m-N-1)/2} exp(-tr H/(2 eta)). Its logarithm, apart from ln c(m), is

    -tr H^2/4 - ((N+1)/2) eta tr H + ((N+1)/4) eta^2 tr H^2 + sum_{k>=3} (-1)^{k+1} (eta^{k-2} - (N+1) eta^k) tr H^k/(2k),

and the coefficient of eta^j has the parity of j. On the ball |H| <= eta^{-1/8} expand the exponential to order eta^6 with
an error bounded by eta^6 times a polynomial times rho. The complement has probability O(eta^r) for every r under both laws
(Chernoff bounds). The normalising constant is then determined, to the same order, by total mass 1. For (3.2), with Theta
imaginary,

    E exp(tr Theta H) = exp(-tr Theta/eta) det(I - 2 eta Theta)^{-m/2}
                      = exp( p_2(Theta) + (4/3) eta p_3(Theta) + 2 eta^2 p_4(Theta) + O(eta^3) ).

The coefficient of eta^2 is e^{p_2}(2 p_4 + (8/9) p_3^2), which is the transform of the right side of (3.2) because that operator is
even. The L^1 expansion can be transformed term by term. QED

Since N(-H) = N(H), odd terms integrate to zero. This proves (1.1) with

    L = int N rho dH,    C = int N(H) [ 2 p_4(d) + (8/9) p_3(d)^2 ] rho dH.                              (3.3)

Kac-Rice at GOE_N gives L: in (2.1) the variables g_a, lambda, e_a^T H e_b, A_ab are independent, with g ~ N(0,I_d),
lambda ~ N(0,2), (e_a^T H e_b) ~ GOE_d. Therefore L = vol(X^) (2 pi)^{-d/2} E|det K| = c' E|det K|.
Also 1/(m-1) - 1/m = 1/m^2 + O(m^{-3}), so a(...,m-1) - a(...,m) = C/m^2 + O(m^{-3}).

## 4. Proof that C > 0

### Step 1. The derivative of N is carried by folds

For x in X^ and a unit xi in R^d let u = sum xi_a e_a, let gamma be the geodesic with gamma(0)=x, gamma'(0)=u, and
alpha(x,xi,H) = (d/dt)^3 h_H(gamma(t)) at t=0.

**Lemma 4.1.** For every Schwartz function phi: Sym_N -> Sym_N,

    int N(H) sum_{ij} d_ij phi_ij(H) dH
      = 2 int_{X^} dx int_{RP^{d-1}} d xi int delta(g) delta(K xi) (det K')^2 alpha  u^T phi(H) x  dH,    (4.1)

where K' = K restricted to xi^perp. The inner measure is Lebesgue measure in the remaining coordinates: put g=0 and K = 0 + K' in the
splitting R xi + xi^perp, and integrate over K' and all other independent coordinates of H.

*Proof.* Let psi be smooth, odd and nondecreasing, psi=0 on [-delta,delta], psi = sign for |s| >= 2 delta. Put
N_psi(H) = sum over critical points of sgn(det K) psi(det K). Only critical points with |det K| > delta contribute. They are finite in
number and move smoothly by the implicit function theorem, so N_psi is a bounded smooth function, and N_psi -> N almost
everywhere and boundedly. Under H -> H + eps Theta a critical point moves with velocity -K^{-1} beta,
beta_a = e_a^T Theta x. Hence the derivative of N_psi in direction Theta is

    sum_crit sgn(det K) psi'(det K) [ d_Theta det K - (nabla det K) . K^{-1} beta ].

Integrate by parts in H, take Theta = phi(H), and use the coarea formula int dH sum_crit F = int dx int delta(g)|det K| F dH:

    int N_psi sum d_ij phi_ij dH
      = - int dx int delta(g) psi'(det K) [ det K d_phi det K - (nabla det K) . adj(K) beta ] dH.

As delta -> 0 the first term tends to 0, because psi'(s)s is bounded and supported in delta <= |s| <= 2 delta. For the second
let k_i, v_i be the eigenpairs of K and pi_i = prod_{j != i} k_j. Then

    (nabla det K) . adj(K) beta = sum_{i,l} pi_i pi_l (nabla_{v_l} K)(v_i,v_i) beta(v_l).

For i != l we have pi_i pi_l = det K prod_{j != i,l} k_j, and these terms tend to 0 for the same reason. For i = l use the d-to-one
parametrisation K = k xi xi^T + K', with dK = |det(K' - k)| dk dK' d xi. The k-integral is

    int psi'(k det K') (det K')^2 |det(K'-k)| F(k) dk  ->  2 (det K')^2 F(0),   F = (nabla_xi K)(xi,xi) beta(xi),

with a dominating function polynomial times Schwartz. At a critical point (nabla_xi K)(xi,xi) = alpha, and beta(xi) = u^T phi x. QED

### Step 2. The third derivative

Write x_i' and x_i'' for the derivatives of the factors of gamma. With xi = (xi_1,...,xi_{p-1}) in blocks,
x_i'' = -|xi_i|^2 x_i, and at t=0

    gamma' = u,   gamma'' = w - x,   w = 2 sum_{cross pairs} xi_a xi_b e_ab,   gamma''' = r + (tangent vector),

where r = 6 sum_{i<j<k} (three factors replaced) is orthogonal to x, all e_a and all e_ab. Since h = gamma^T H gamma/2, at a
critical point

    alpha = r^T H x + 3 w^T H u.                                                                        (4.2)

Also w^T H x = sum_{a,b} xi_a xi_b A_ab = xi^T A xi =: X.

### Step 3. Wick calculus

Under rho the entries of H in an orthonormal basis are independent, cov(tr(Theta H), tr(Theta' H)) = 2 tr(Theta Theta'), and
P(d) rho = (-1)^k :P(H/2): rho for P homogeneous of degree k, where : : is Wick ordering. Apply (4.1) to
phi = 2 d^3 rho + (8/9) d^2 p_3(d) rho, for which sum d_ij phi_ij is the integrand of (3.3). Then
phi = -[ (1/4):H^3: + (1/36):H^2 tr H^3: ] rho, and

    C = -2 vol(X^) (2 pi)^{-d/2} int d xi E[ delta(K xi)(det K')^2 alpha Psi ],
    Psi = : (1/4) u^T H^3 x + (1/36) tr H^3  u^T H^2 x :   evaluated at g=0.                              (4.3)

Let F be the sigma-algebra generated by lambda, g, H_ab = e_a^T H e_b and A. The factor delta(K xi)(det K')^2 is F-measurable, and
alpha is a centred Gaussian independent of F. Gaussian integration by parts gives E[alpha Psi | F] = E[ d_V Psi | F ] with

    V = x r^T + r x^T + 3(u w^T + w u^T).

The derivative of a Wick polynomial is the Wick polynomial of the derivative. Conditioning on F keeps exactly the
Wick monomials built from entries generating F, that is H_xx = lambda, H_xa = g_a, H_ab and H_{x,ab} = A_ab. Using |u|=|x|=1 and the mutual
orthogonality of x,u,w,r, we have u^T V = 3 w^T and V x = r, and the surviving terms are

* (1/4) d_V(u^T H^3 x) = (1/4)[3 w^T H^2 x + u^T H V H x + u^T H^2 r]  ->  (3/4) X (lambda + H_uu).
* d_V tr H^3 = 6 r^T H^2 x + 18 u^T H^2 w -> 18 g_u X, and u^T H^2 x -> g_u lambda + sum_a H_ua g_a. At g = 0,
  :g_u^2: = -1 and :g_u g_a: = -xi_a. The product contributes -(1/2) X (lambda + H_uu) after the factor 1/36.
* d_V(u^T H^2 x) = 3 w^T H x + u^T H r -> 3X. In tr H^3 the surviving part is lambda^3 + 3 lambda(sum g_a^2 + Q_A) + 3 sum g_a g_b H_ab
  + tr H_d^3, where H_d = (H_ab) and Q_A = sum over cross pairs of A_ab^2. At g=0 it becomes
  lambda^3 + 3 lambda (Q_A - d) - 3 tr H_d + tr H_d^3.

Therefore

    E[alpha Psi | F] = : X { (lambda + H_uu)/4 + ( lambda^3 + 3 lambda (Q_A - d) - 3 tr H_d + tr H_d^3 )/12 } :.     (4.4)

Here :lambda^3: = lambda^3 - 6 lambda, :tr H_d^3: = tr H_d^3 - 3(d+1) tr H_d and :X Q_A: = X(Q_A - D_A) - 2X.

### Step 4. Coordinates on K xi = 0

Decompose along xi and xi^perp. The condition K xi = 0 reads H_xixi = lambda - X and H_{xi,perp} = -A_{xi,perp} =: t. Put

    h = X/2,  lambda = phi + h,  H_xixi = phi - h,  K' = T' + A' - h I,  T' = H' - phi I,

where H' and A' are the compressions of H_d and A to xi^perp. The density exp(-lambda^2/4 - (lambda-X)^2/4 - |t|^2/2) equals
exp(-phi^2/2) w_0 with w_0 = exp(-h^2/2 - |t|^2/2). So, up to one positive constant, E[ delta(K xi)(...) ] is the expectation of
w_0 (...) with independent phi ~ N(0,1), H' ~ GOE_{d-1} and A_0. Put D = (det K')^2, a = ||A'||^2 (Frobenius norm) and note
Q_A = 2h^2 + |t|^2 + a/2 and tr H_d^3 = H_xixi^3 + 3 H_xixi |t|^2 + 3 t^T H' t + tr H'^3. Substitution in (4.4) gives (check A3)

    E[alpha Psi | F] = X Delta / 2,
    Delta = h(h^2 + a/4 - D_A/2 - 1) + phi(2h^2 + |t|^2 + a/4 - D_A/2 - 1 - d) - tr H' + t^T H' t/2
            + :phi^3:/3 + :tr H'^3:/6.                                                                  (4.5)

With E_0[.] = E[ w_0 (.) ], and since vol(X^)(2 pi)^{-d/2} = c',

    C = - c' int d xi E[ delta(K xi) D X Delta ].                                                       (4.6)

### Step 5. Integration by parts

D is a polynomial in T' + A' - h. Let d' be the matrix derivative on Sym_{d-1}, s = tr d' and P = 2 tr d'^2 + s^2. Integrating out phi and H',
phi -> -s, :phi^3: -> -s^3, H' -> 2 d', :tr H'^3: -> 8 tr d'^3, all acting on D. By homogeneity
tr(K' d')D = 2(d-1) D, and E[tr(T' d')D] = E[P D], hence E[ tr((A'-h)d') D ] = E[(2(d-1) - P) D]. The same holds for sD, which has degree
2(d-1)-1.

Gaussian integration by parts in A_0 gives E[(Q_A - D_A)F] = E[ (sum A_ab d/dA_ab) F ], the Euler operator of A_0. Also
a/4 - D_A/2 = (Q_A - D_A - 2h^2 - |t|^2)/2. Apply this with F = 2h^2 w_0 D and F = 2h w_0 sD, using that h, t, A' are linear in
A_0. Collecting terms (check A4),

    E_0[X Delta D] = E_0[ -h^4 D - B + 2h Cub D ],
    B   = 2h^2|t|^2 D - 2(d-1)h^2 D + h^2 P D + h^3 sD - 2h t^T(d'D)t,
    Cub = (4/3) tr d'^3 + (tr d')(tr d'^2) + (1/6)(tr d')^3.                                            (4.7)

### Step 6. The rotation identity: the integral of E_0[B] over xi vanishes

Fix A_0 and let D^(B') = E D(T' + B'). On RP^{d-1} consider the tangent field V(xi) = h^2 w_0 (d'D^)(A'-h) t. It is odd in xi as a
vector, so it is well defined, and its divergence integrates to 0. Moving xi in direction eta in xi^perp,

    delta h = -t.eta,  delta t = -A' eta + 2h eta,  delta A' = eta t^T + t eta^T,
    delta w_0 = w_0 t^T(A'-h) eta,  delta(A'-h) = eta t^T + t eta^T + (t.eta) I.

Therefore div V / w_0 is the sum of

* -2h t^T(d'D)t from h^2;
* h^2 t^T(A'-h)(d'D)t from w_0. As K' d'D = 2D I and E[(T' d')D] = E[(2 d'^2 + s d')D], this is
  h^2 [ 2|t|^2 D - 2 t^T(d'^2 D)t - t^T(s d'D)t ] in expectation;
* -h^2 tr((A'-h)d')D + h^3 sD = -h^2(2(d-1)-P)D + h^3 sD from t;
* h^2 [ 2 t^T(d'^2 D)t + t^T(s d'D)t ] from d'D^.

The sum is B. So int d xi E_0[B] = 0 for every A_0, hence also after averaging.

### Step 7. Cub(det^2) = 0

Let D = det(Y)^2 on symmetric matrices of any size, G = Y^{-1}, g_k = tr G^k. Differentiating exp(2 ln det Y), with
d_S ln det = tr(GS), d_S d_T ln det = -tr(GSGT), d_S d_T d_R ln det = tr(GSGTGR) + tr(GSGRGT), and contracting,

    (tr d^3) D / D        = (1/2) g_1^3 - (9/2) g_1 g_2 + 4 g_3,
    (tr d)(tr d^2) D / D  = -2 g_1^3 + 8 g_1 g_2 - 6 g_3,
    (tr d)^3 D / D        = 8 g_1^3 - 12 g_1 g_2 + 4 g_3.

For the first line, the average over the eight orientations of the index pairs (ij),(jk),(ki) gives
(g_1^3 + 3g_1g_2 + 4g_3)/2 from the third cumulant, -6(g_1g_2+g_3) from the mixed terms and 8g_3 from the cube. In the
second line the three contributions are 2g_1g_2+2g_3, -2g_1^3-2g_1g_2-8g_3 and 8g_1g_2. With weights
4/3, 1, 1/6 the coefficients of g_1^3, g_1g_2, g_3 are 2/3-2+4/3, -6+8-2, 16/3-6+2/3, all zero. Hence Cub D = 0
where Y is invertible, and everywhere by continuity. (`verify.py` also checks this by exact differentiation for sizes 1 to 4.)

### Conclusion

(4.6), (4.7) and Steps 6 and 7 give C = c' int d xi E[delta(K xi) D h^4] = (c'/16) int d xi E[delta(K xi) D X^4], which is (1.2).
The integrand is nonnegative. As p-1 >= 2 there are at least two blocks, X = xi^T A_0 xi is a nonzero random variable for almost every
xi, and det K' != 0 almost surely, so C > 0. This proves Theorem A. For p = 2, X = 0 and C = 0, as it must be: a(n_1,m)=n_1 for m >= n_1.

**The case (2,2).** Here xi = (cos th, sin th), X = z sin 2th, |t| = |z cos 2th|, A' = -X, K' = T'-3h with Var T' = 3, and the density constant is
1/(4 pi). With c' = pi/2 and nu = 2-(3/4)sin^2 2th, the moments of z give the formula stated after Theorem A.

## 5. An exact difference formula for 2 x 2 x m

**Theorem 5.1.** For every real M >= 2, with a_M defined by (2.3),

    D(M) := a_M - a_{M+2}
     = (4 pi/(M+1)) E[ mu delta(det K) { mu( 2(M+1)/F - 2 - zeta^2 ) + ( 5 + 3 zeta^2 - 3(3M+2)/F )/2 } ],          (5.1)

where W ~ Wishart_2(M+2), F ~ chi^2_{M+1}, z ~ N(0,1) are independent, zeta = z/sqrt(F), K = W - F I + sqrt(F) z sigma_x and mu = tr K/2.

*Proof.* Assume first M >= 30. Write symmetric 2 x 2 matrices as [[mu+x, y],[y, mu-x]], q = det = mu^2-x^2-y^2,
and let m,k,n denote d/dmu, d/dx, d/dy, with u = m^2-k^2-n^2 and v = n^2. The transform of the law of K_M = W'-U+sqrt(U) z sigma_x in (2.3) is

    G_M = a_1^{-M/2} a_2^{-(M-1)/2},   a_1 = 1-2m+u,  a_2 = 1+2m-v.

The matrix in the theorem has transform G_{M+2}, and G_M = a_1 a_2 G_{M+2}. For M >= 30 the density of K has at least 8 continuous
derivatives of rapid decay (the Wishart density extended by zero has them, and K is W plus an independent matrix), so all
operators below may be moved to the density.

(i) *Euler identity.* |q| is homogeneous of degree 2. So for a transform J, with E = m d_m + k d_k + n d_n, the functional l(J) = <|q|, law with
transform J> satisfies l((E-2)J) = 0. Let r_0 = pi/(2(M^2-1)). Then

    D(M) = r_0 l( (M+1) a_1 a_2 G_{M+2} - (M-1) G_{M+2} ) + r_0 l( (E-2)[(1+m) a_1 a_2 G_{M+2}] ) = r_0 E[ p(d)|q| (K) ],

and expansion gives (check B1)

    p = [3m^2-u] + [(4M+2)m^3-(2M+2)mu] + [M uv-(3M+1)m^2 u-3M m^2 v] + [2M m u v].

(ii) *Distribution identity.*

    p(d)|q| = 8{ [3mu^2-(2M+4)mu] delta(q) + d_mu( [(4M+2)mu^2-(9M+3)mu] delta(q) ) - 3M d_y^2( (mu^2-2mu) delta(q) ) }.     (5.2)

Away from the origin this follows from d sgn(q) = 2 delta(q) dq and q delta^{(j)}(q) = -j delta^{(j-1)}(q) (check B2). Both sides are sums
of homogeneous distributions on R^3 of degrees 0,-1,-2,-3; note that mu delta(q) is a locally finite measure. The difference is
supported at the origin, and distributions with that support have degree at most -3. So only a multiple of delta_0 in degree -3 could remain. In degree -3 both
sides are odd under K -> -K while delta_0 is even, so it is absent.

(iii) *Integration by parts.* Put zeta = h/F with h = sqrt(F) z. Given W, the density of (F,h) is proportional to F^{(M-2)/2} exp(-F/2-h^2/(2F)). Shifting mu is shifting
-F, and shifting y is shifting h. So d_mu may be replaced by the factor (zeta^2-1+(M-2)/F)/2 and d_y^2 by zeta^2-1/F. The terms of (5.2)
then have the common factor M-1 and give (5.1) (check B3), as 8 r_0 (M-1) = 4 pi/(M+1).

(iv) *All M >= 2.* The left side of (5.1) is holomorphic in Re M > 1 by (2.3). The right side equals K(M) I(M) by Theorem 5.2, whose computation is valid for
all M >= 2 and whose integral converges locally uniformly in Re M > 3/2 by the estimates of Lemma 6.1. By the identity theorem (5.1) holds for M >= 2. QED

**Theorem 5.2.** D(M) = K(M) I(M) with K(M) = sqrt(2/pi) Gamma(M+1/2)/Gamma(M+2) and I(M) = int_0^{pi/2} da int_{-inf}^{inf} dt f(M,a,t). With S = sin a, C = cos a,
y = St/2 + sqrt(1+S^2t^2/4), Y = y^2, ch = sqrt(1+S^2t^2/4), h = M+1/2,

    Z = Y t^2,  c = C^2 t^2 + Y - 2,  E = (c+3+Z)/2,  f = Q Y^{(M+1)/2} E^{-(M+1/2)} / ch,
    4Q = (M+1)(M+3)[2(M+1)E/(M-1/2) - 2 - Z] + 2(M+1)c[2(M+1) - (2+Z)h/E]
         + c^2[2(M+1)h/E - (2+Z)h(h+1)/E^2] + (M+1)[5+3Z - 3(3M+2)E/(M-1/2)] + c[(5+3Z)h/E - 3(3M+2)].

*Proof.* On det K = 0 write K = 2 mu eta eta^T, eta a unit vector and xi perpendicular to it, xi at angle psi/2, S = sin psi, C = cos psi. Then
delta(det K) dx dy = d psi/2 with psi in [0,2 pi). From W = K + F - h_0 sigma_x (h_0 = F zeta) one finds, with Y = 1 - zeta S,
c = zeta^2 C^2/Y + Y - 2 and w = 2 mu - F c,

    det W = F Y w,    tr W = w + F(c+2)                                                                  (check B4).

The exponent of the joint density is -w/2 - F E with E = (c+3+zeta^2)/2, the powers are (F Y w)^{(M-1)/2} F^{(M-1)/2}, and dz = sqrt(F) d zeta. So w ~ chi^2_{M+1}, F ~ Gamma(M+1/2, rate E),
and mu = (w+Fc)/2. The averages E w = M+1, E w^2 = (M+1)(M+3), E F = h/E, E F^2 = h(h+1)/E^2, E F^{-1} = E/(M-1/2) give Q (check B4).
Finally substitute zeta = -t y, so that y - 1/y = S t, zeta^2 = Y t^2 = Z and |d zeta| = (Y/ch) dt, and reduce psi to [0, pi/2] by symmetry. The constant is

    (8 pi/(M+1)) Gamma(M+1/2) / ( 2^{M+2} sqrt(pi) Gamma(M/2+1) Gamma((M+1)/2) sqrt(2 pi) ) = K(M)

by the duplication formula. QED

**Reduction of Theorem B.** By Theorem A, a_M -> L. So a_M - L = sum_{j>=0} D(M+2j), and

    a_M - a_{M+1} = sum_{j>=0} [ D(M+2j) - D(M+1+2j) ].                                                   (5.3)

It suffices to prove D(M) > D(M+1) for every integer M >= 2. Then a(2,2,m-1) > a(2,2,m) for m-2 = M >= 2, that is m >= 4. As
K(M+1)/K(M) = (M+1/2)/(M+2), this is equivalent to

    ((M+2)/(M+1/2)) I(M) > I(M+1),      M = 2,3,4,...                                                    (5.4)

## 6. The range 2 <= M < 100

**Lemma 6.1.** (a) |Q|/E <= q_M := (3/2)(3M^2+12M+5). (b) For T > 0 the integral of |f| over 0<=a<=pi/2, |t|>=T is at most

    (pi/2) q_M int_T^inf [ 2(1+t^2)^{-(M+1)/2} + min( 2^{M+1/2}(1+t^2)^{-(M-1/2)}, 2 sqrt2 (1+t^2)^{-M/2} ) ] dt.

*Proof.* (a) Let v = 1/E and Z' = Z/E. Then c/E = 2-3v-Z', and v, Z' >= 0. As c >= -2, also v + Z' <= 2. So Q/E is a cubic polynomial of
(v,Z') on a triangle, and it is bounded by its largest Bernstein coefficient in absolute value. All ten are at most q_M in absolute value for M >= 2 (check B6).

(b) For t > 0 let y = y(a,t) >= 1, P = 1+t^2, R = 1+C^2t^2. Writing E = y^{+-1} B_{+-} one gets

    f(+-t) = (Q/E) y^{+-3/2} B_{+-}^{-(M-1/2)}/ch,   B_+ = (P y + R/y)/2,   B_- = (R y + P/y)/2,

and B_{+-} >= sqrt(PR) >= sqrt P. For f(-t) use y^2 >= 1+S^2t^2, ch^2 >= (1+S^2t^2)/4 and (1+S^2t^2)R >= P. This gives
|f(-t)| <= 2 q_M P^{-(M+2)/2} if M >= 3, and 2 q_M P^{-3/2} if M = 2. Both are covered by the first term. For f(t) use y <= 2ch, so y^{3/2}/ch <= 2 sqrt y, and
B_+ >= Py/2. Then |f(t)| <= q_M 2^{M+1/2} P^{-(M-1/2)}. Alternatively sqrt y <= (2B_+/P)^{1/2} gives 2 sqrt2 q_M P^{-M/2}. QED

**Quadrature with error bound.** On a rectangle of the (a,t)-plane the function f(t)+f(-t) is integrated by the 10-point tensor Gauss-Legendre rule.
If g is analytic in the Bernstein ellipse of parameter rho > 1 around [-1,1] and |g| <= B there, its Chebyshev coefficients satisfy
|c_k| <= 2B rho^{-k}. The rule is exact up to degree 19, and both the integral and the rule are bounded by 2 on T_k. So the error is at most
8 B rho^{-20}/(1-1/rho). The program applies this in each variable with rho = 2 or 3. The bound B is computed by interval arithmetic on a complex
rectangle containing the ellipse. The same evaluation certifies analyticity: 1+S^2t^2/4 has positive real part and y, B_{+-} do not vanish there.
Rectangles are bisected until the error bound is small. Nodes and weights are enclosed from 50-digit values.

Every elementary operation is rounded outward by one unit in the last place. exp, ln, sin and cos are enclosed by Taylor polynomials with explicit remainders;
the C library values enter only as starting guesses that are then corrected rigorously.

**Result (check C1).** Certified enclosures of I(M) for 2 <= M <= 100 satisfy (5.4) for 2 <= M < 100. Samples:

| M | enclosure of I(M) |
|---:|:---|
| 2 | [0.290017, 0.483948] |
| 3 | [0.250130, 0.293097] |
| 4 | [0.211234, 0.223790] |
| 5 | [0.180990, 0.189783] |
| 10 | [0.117631, 0.119629] |
| 100 | [0.034134, 0.034221] |

For instance, at M=2 the left side of (5.4) is at least 1.6 x 0.290017 = 0.4640, while I(3) <= 0.2931.

## 7. The range M >= 100

Put eps = 1/M, t = sqrt(eps) tau, T = tau^2, s = sin^2 a and J(eps) = sqrt(M) I(M) = int_0^{pi/2} da int_0^inf d tau F(eps;s,tau).

**Lemma 7.1 (regular form at eps = 0).** Let x = sT, z = eps x/4, w = T - x/2, ch = sqrt(1+z), b_0 = ch(1+eps w), rho = 2 z^{3/2}/b_0, Pi = b_0^2(1-rho^2). Let
g = (3/4) asinh(sqrt z)/sqrt z + (1+5eps/2)(x/4) b_0^{-1} atanh(rho)/rho and Lam = eps x g^2. Then

    F = ( 2 Pi^{-(1/eps+5/2)/2} / (ch(1-eps/2)) ) [ A_1 cosh sqrt(Lam) - B_1 ch (x/2) g sinh(sqrt Lam)/sqrt Lam ],              (7.1)

where A_1, B_1 are explicit polynomials in (eps,T,s) with 43 and 31 terms, listed in `verify.py`. They are defined by the exact identity

    (M-1/2) Q E^2 = M( A_1 +- (St/2) ch B_1/eps )     for +-t                                           (check B5).

*Proof.* With sh = S|t|/2 = sqrt z, B_{+-} = b_0 +- 2 sh^3 and Pi = B_+B_-. By B5, f(+-t) = (1-eps/2)^{-1} ch^{-1}(A_1 +- sh ch B_1/eps) y^{-+3/2} B_{+-}^{-(M+5/2)}. The last two factors equal
Pi^{-(M+5/2)/2} exp(-+ sqrt Lam), since (3/2) asinh(sh) + (M+5/2) atanh(rho) = sqrt(Lam). Add the two terms. QED

F is smooth in eps in [0,1/100], and (1/eps) ln Pi = (x/4)L(z) + 2wL(eps w) + ln(1-rho^2)/eps with L(u) = ln(1+u)/u. The formula also gives the envelope

    Pi^{-(1/eps+5/2)/2} cosh sqrt(Lam) <= y^{3/2} (PR)^{-(1/eps+5/2)/2},                                   (7.2)

because the left side is the mean of y^{-+3/2} B_{+-}^{-(M+5/2)}.

**Sufficient condition.** Let rho_M = ((M+2)/(M+1/2)) sqrt((M+1)/M). Then (5.4) reads rho_M J(1/M) > J(1/(M+1)). We have rho_M > 1+2/(M+1) (check B7). So if X' satisfies

    |J(1/(M+1)) - J(1/M)| <= X'/(M(M+1)),                                                                (7.3)

then (5.4) follows from X' < 2M J(1/M).

**Bound for X'.** Split the tau-integral at 16 and at 2 sqrt(M) (the same cut for M and M+1).

1. *0 <= tau <= 16.* The program differentiates (7.1) in eps and bounds |dF/d eps| by interval arithmetic on 32 x 150 cells of (a,tau), uniformly for eps in each of four intervals.
   The series functions are enclosed by monotone endpoint evaluation, (7.2) caps the exponential factors, and rho^2 <= 4z^3/((1+z)(1+2z)^2).
2. *16 <= tau <= 2 sqrt(M).* Lemma 7.2 below: contribution X2 < 2*10^{-12}.
3. *tau >= 2 sqrt(M).* Here |t| >= 2 for M and |t| >= 1.99 for M+1. Lemma 6.1 bounds both integrals. After multiplication by M(M+1) the bound
   decreases in M, and at M=100 it is X3 < 10^{-25}.

**Lemma 7.2.** Let 0 < eps <= 1/100, T >= 256, eps T <= 4. Put p_1 = sum |c_ijk| 4^i T^{j-i} for A_1 = sum c_ijk eps^i T^j s^k, p_1' = sum i|c_ijk| 4^{i-1} T^{j-i+1}, and define
p_2, p_2' in the same way for B_1. With G = 0.75+0.281T, G' = 0.72T+0.39T^2 and Lam' = TG^2+8GG',

    |dF/d eps| <= 2(1.006)(3.76)(1+T/100)^{-50} {
        p_1' + p_1 Lam'/2 + (sqrt2 T/2)( p_2'G + p_2 GT/8 + p_2 G' + p_2 G Lam'/2 )
        + (T/8+0.503+2.5T+0.615T^2)( p_1 + p_2 (sqrt2 T/2) G ) }.

*Proof.* Here z <= 1. Hence sh <= 1, ch <= sqrt 2, y^{3/2} <= (1+sqrt 2)^{3/2} < 3.76, and r := rho^2 <= 4z^3/((1+z)(1+2z)^2) <= 2/9, because eps w >= 2z and the bound increases on [0,1].
By (7.2) the exponential factor is at most 3.76(1+eps T)^{-1/(2 eps)} <= 3.76(1+T/100)^{-50}.
Moreover:

* |ch'/ch| <= T/8 and b_0'/b_0 <= T/8 + T.
* atanh(rho)/rho <= 1.0953, with derivative in r at most 0.551. Also (x/4)/b_0 <= T/4. Hence 0 <= g <= G.
* r/eps = xz^2/b_0^2 <= T/18, so |r'| <= max(3r/eps, 2r b_0'/b_0) <= T/2.
* |g'| <= T/32 + 0.685T + 0.316T^2 + 0.071T^2 <= G'. As eps x <= 4, |Lam'| <= xg^2 + 2 eps x g|g'| <= TG^2+8GG'.
* For Ln = (1/eps) ln Pi, 0 <= Ln <= x/4+2w <= 2T. With q = r/eps and l(r) = -ln(1-r)/r one has |q'| <= 0.125T^2, l <= 1.143 and l' <= 0.827, so
  |Ln'| <= T^2/32 + T^2 + 0.166T^2 <= 1.2T^2. The exponent e = -(1/2+5eps/4)Ln satisfies |e'| <= 2.5T + 0.5125(1.2)T^2.
* The derivatives of cosh sqrt(Lam) and sinh(sqrt Lam)/sqrt(Lam) are at most (1/2)cosh sqrt(Lam) |Lam'|. The prefactor 1/(ch(1-eps/2)) is at most 1.006, with logarithmic
  derivative at most T/8+0.503.

The product rule applied to (7.1) gives the claim. QED

The braces form a polynomial of degree 6 in T with nonnegative coefficients. For T >= T_1 = 256 one has (1+T/100)^{-50} <= (1+T_1/100)^{-50}(T/T_1)^{-kappa}, kappa = 0.5T_1/(1+T_1/100). Integration over tau >= 16
and a gives X2.

**Result (check C2).** Lower bounds for J at M = 100, 133, 200, 400 come from Section 6. Integer steps (7.3) propagate them through each range from both ends, or from M=400 for the last range.
A margin of 0.02 is added to the computed bound; it covers X2 and X3.

| range | bound X' | lower bound for J | 2M J at least |
|:---|---:|---:|---:|
| 100 <= M <= 133 | 45.671 | 0.2831 | 56.62 |
| 133 <= M <= 200 | 43.105 | 0.2842 | 75.59 |
| 200 <= M <= 400 | 40.751 | 0.2865 | 114.62 |
| M >= 400 | 39.780 | 0.2380 | 190.43 |

In every range X' < 2M J(1/M). So (5.4) holds for all M >= 100. Together with Section 6 it holds for all M >= 2, and (5.3) proves Theorem B. QED

## 8. What `verify.py` does and does not check

Run `python3 -IB verify.py`. It takes about one minute with four worker processes. The script exits with status 2 under `-O` or `-OO`, because its checks are assertions.

* A1 to A4: exact rational algebra for Section 4, Steps 4 to 7. Steps 1 to 3 (the fold lemma and the Wick reduction) are proved in the text only.
* B1 to B7: exact rational algebra for Sections 5 to 7.
* C1, C2: the interval certificate. It assumes IEEE-754 double arithmetic with correctly rounded +, -, *, / and sqrt.
* D: floating-point diagnostics that no proof uses. (i) C(2,2) computed from Theorem A agrees to 12 digits with lim M^2 D(M)/2 computed from Theorem 5.2. These come from independent derivations.
  (ii) For format (2,3), E[X Delta D] and -E[X^4 D]/16, integrated over xi, agree to 12 digits.

Exploratory checks outside the script, also not used in any proof: Monte Carlo estimates of C from (4.6) and (1.2) agree within errors for (2,2), (2,3), (3,3), (2,2,2), (2,2,2,2).
Summing Theorem 5.2 with a Monte Carlo value of L (error 0.0014) gives a(2,2,3), a(2,2,4), a(2,2,5) = 5.6035, 5.5547, 5.5351, in agreement with the values 5.604, 5.556, 5.536 in [DH, Section 5].

## 9. Open points

1. Conjecture 1.3 in the finite range d+1 < m < m_0 for formats other than 2 x 2 x m. An effective m_0 would follow from explicit constants in Lemma 3.1. The method of Sections 5 to 7 is specific to d = 2.
2. An exact identity at finite m that shows the sign of a(...,m-1) - a(...,m), analogous to (1.2). I searched for one with d = 2 and did not find it.

## References

* [DH] J. Draisma, E. Horobet, The average number of critical rank-one approximations to a tensor, Linear and Multilinear Algebra 64 (2016), 2498-2518. arXiv:1408.3507. Theorem 1.1, Conjecture 1.3, Section 5.
* [FO] S. Friedland, G. Ottaviani, The number of singular vector tuples and uniqueness of best rank-one approximation of tensors, Found. Comput. Math. 14 (2014), 1209-1242. (The complex count is constant for n_p - 1 >= d.)
* [AT] R. J. Adler, J. E. Taylor, Random Fields and Geometry, Springer, 2007. (Kac-Rice formula on manifolds.)
* [AW] J.-M. Azais, M. Wschebor, Level Sets and Extrema of Random Processes and Fields, Wiley, 2009.
* [M] R. J. Muirhead, Aspects of Multivariate Statistical Theory, Wiley, 1982. (Wishart density and transform.)
* [T] L. N. Trefethen, Is Gauss quadrature better than Clenshaw-Curtis?, SIAM Review 50 (2008), 67-87. (Chebyshev coefficient bounds; the estimate needed is derived in Section 6.)
