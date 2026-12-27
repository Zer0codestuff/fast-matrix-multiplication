# Hlawka's inequality for noncommuting matrices in the Schatten norms with p near 2

Partial result on OpenProblemsInNLA MI-25 (Audenaert and Kittaneh, arXiv:1201.5232, Section 8.2, Problem 7).

## 0. Result and scope

|X|_p denotes the Schatten p-norm. C_p is the least constant such that, for all complex matrices X, Y, Z of a common size,

    |X| + |Y| + |Z| - |X+Y+Z| <= C_p [ D(X,Y) + D(X,Z) + D(Y,Z) ],    D(U,V) = |U| + |V| - |U+V|.

**Theorem.** For every p with 1.98 <= p <= 2.01, C_p = 1. That is, for all complex matrices of every size,

    |X+Y|_p + |X+Z|_p + |Y+Z|_p <= |X|_p + |Y|_p + |Z|_p + |X+Y+Z|_p.                   (H)

By density of finite rank operators, (H) holds on the whole Schatten class S_p of a Hilbert space. The constant is attained by (X,-X,0). For these p, C_p = K_p = 1, where K_p is the constant for diagonal matrices.

**What was known.** For noncommuting matrices the value C_p = 1 was known only at p = 2 (Hlawka). For diagonal matrices K_p = 1 on [1, ln 3/ln(3/2)], that is up to 2.7095... (classical for p <= 2, Esa for p > 2). Finiteness of C_p for 1 < p < infinity is due to Esa, see Lee, arXiv:2611.30356. A web search on 2026-12-27, which included the README of the Esa repository and the text of the Lee paper, found no exponent other than 2 with C_p = 1 for general matrices.

**What is not proved.** MI-25 is not resolved: the exact value of C_p outside [1.98, 2.01] stays open. The interval is not optimal, and numerics (Section 8) suggest C_p = 1 on [1.4133..., 2.7095...]. The questions C_4 = K_4 and the logarithmic gap as p -> 1+ are open; nothing is claimed about them. The proof has had no independent review.

**Idea.** A convexity argument (Section 2) replaces (H) by an inequality between second differences of the norm in which the smallest of the four vectors no longer appears as a scale. That inequality has room to spare at p = 2, and it is transferred to p near 2 by complex interpolation, with p = 2 on one side of a thin strip and p = 1 or p = 4 on the other side. All errors are quadratic in the right angles, so nothing is lost when the vectors are nearly parallel. No step depends on the dimension.

## 1. Conventions

Fix p in [1.98, 2.01], p != 2, q = p/(p-1), and put

    alpha = |1 - 2/p|,   m = (1 - 2 alpha)/2,
    (p_0, omega) = (1, alpha) if p < 2,   (p_0, omega) = (4, 2 alpha) if p > 2.

Then 1/p = (1-omega)/2 + omega/p_0, and

    alpha <= 0.0102,   omega <= 0.0102,   m >= 0.4898.                                    (1)

Replacing X by [[0,X],[X*,0]] multiplies all norms by 2^(1/p). **So all matrices in (H) are Hermitian from now on.** |.| without index is the S_p norm, |.|_2 the Hilbert-Schmidt norm, and <U,V> = Re tr U*V.

*Powers.* For Hermitian u and complex z with Re z >= 0, u^[z] is the function sgn(t)|t|^z of u, with value 0 on the kernel. For Hermitian v != 0 let v^ = v/|v|, and let v~ = (v^)^[p/2] (a unit vector of S_2). Then v^ = (v~)^[2/p]. The functional J_v = (v~)^[2/q] satisfies |J_v|_q = 1 and <J_v, v> = |v|.

*Lifting.* If u, v are Hermitian with eigenbases (i), (j) and eigenvalues s_i, t_j, and w_ij = |<i|j>|^2, then tr f(u) g(v) = sum w_ij f(s_i) g(t_j) and |f(u)-g(v)|_2^2 = sum w_ij |f(s_i)-g(t_j)|^2. Similarly |g(v)*(f(u)-f(v))|_2^2 = |(f(u)-f(v))g(v)*|_2^2 = sum w_ij |g(t_j)|^2 |f(s_i)-f(t_j)|^2. Scalar inequalities in (s,t) that are quadratic in this sense therefore pass to matrices. If |u|_2 = |v|_2 = 1 then sum w_ij s_i^2 = sum w_ij t_j^2 = 1.

*Second difference.* For Hermitian A and M let V_A(M) = |A+M| + |A-M| - 2|A|. It is a convex and even function of M with V_A(0) = 0, so V_A(M) >= 0, and V_A(M) <= 2|M|.

## 2. Reduction

Put W = -(X+Y+Z). Then X+Y+Z+W = 0 and (H) is

    H := |X|+|Y|+|Z|+|W| - |X+Y| - |X+Z| - |Y+Z| >= 0.

As |X+Y| = |Z+W| and so on, H is symmetric in the four matrices. Rename them x, y, z, w so that, with a = |x|, b = |y|,

    a <= b <= min(|z|, |w|).

If a = 0 then H = 0. Let a > 0 and put

    A = (z-w)/2,  s = (x+y)/2,  d = x^ - y^,  V(M) = V_A(M),  T = ((a+b)/(2a)) (a + b - |x+y|).

**Lemma 1.** H >= (2a/(a+b)) [ V(s) + T - V(b d/2) ].

*Proof.* Since w = -(x+y+z), we have A = z + s, so z = A - s, -w = A + s, z + x = A + (x-y)/2, z + y = A - (x-y)/2. Hence H = (a+b-|x+y|) + V(s) - V((x-y)/2). Let r = (b-a)/(a+b), so 0 <= r < 1 and 1 - r = 2a/(a+b). With x = a x^, y = b y^ one checks

    (x-y)/2 = -r s + (ab/(a+b)) d = r(-s) + (1-r) (b d/2).

By convexity and evenness V((x-y)/2) <= r V(s) + (1-r) V(b d/2). Insert this. QED

So it suffices to prove

    V(b d/2) <= V(s) + T.                                                                 (2)

Let Delta = |x~ - y~|_2, sigma = |s|. Note sigma <= (a+b)/2 <= b.

## 3. Uniform convexity in terms of x~

**Lemma 2.** Let u, v be Hermitian, |u|_2 = |v|_2 = 1, and let {r, r'} = {p, q} in either order. Then 1 - tr u^[2/r] v^[2/r'] >= m |u-v|_2^2.

*Proof.* By symmetry let 1/r = (1+alpha)/2, 1/r' = (1-alpha)/2. By lifting, we need for real s, t

    (1+alpha)s^2/2 + (1-alpha)t^2/2 - sgn(st)|s|^(1+alpha)|t|^(1-alpha) >= m (s-t)^2.

If st >= 0 (take s,t >= 0), it holds even with (1-alpha)/2 in place of m: it then reads alpha s^2 + (1-alpha) st >= s^(1+alpha) t^(1-alpha), weighted AM-GM. If st < 0, let |s| = 1 and write t for |t|. The claim is

    3 alpha + alpha t^2 + 2 t^(1-alpha) - 2(1-2 alpha) t >= 0.

For t <= 1 use t^(1-alpha) >= t. For t > 1, t - t^(1-alpha) <= alpha t ln t, so the left side is at least alpha(3 + t^2 + 4t - 2t ln t) >= 0, because ln t <= t/2. QED

**Corollary 3.** For Hermitian u, v != 0 and P = |u|, Q = |v|: P + Q - |u+v| >= m (PQ/(P+Q)) |u~ - v~|_2^2. In particular T >= (m/2) b Delta^2.

*Proof.* Let J be a Hermitian norming functional of u+v, J = j^[2/q] with |j|_2 = 1. By Lemma 2, P + Q - |u+v| = P(1-<J,u^>) + Q(1-<J,v^>) >= m(P|j-u~|_2^2 + Q|j-v~|_2^2), and P|e|^2 + Q|f|^2 >= (PQ/(P+Q))|e-f|^2. QED

## 4. Interpolation

Let kappa = 1/p_0 - 1/2 (1/2 or -1/4). For a unit vector u of S_2 (Hermitian) and zeta in the strip 0 <= Re zeta <= 1 put

    u(zeta) = u^[1 + 2 kappa zeta],

that is u^[1+zeta] if p < 2 and u^[1-zeta/2] if p > 2. This is analytic in zeta, |u(i tau)|_2 = 1, |u(1+i tau)|_{p_0} = 1, and v~(omega) = v^.

**Lemma 4.** Let F(zeta) be a finite sum of terms c exp(mu zeta) u(zeta) with real mu, and let F(omega) be Hermitian. There are positive densities P_0, P_1 on the real line, depending only on omega, with

    |F(omega)| <= int P_0(tau) |F(i tau)|_2 dtau + int P_1(tau) |F(1+i tau)|_{p_0} dtau,
    int P_0 = 1-omega,  int P_1 = omega,  int (P_0+P_1) tau^2 = omega - omega^2.

Consequently int P_0 (1+tau^2) <= (1-omega)(1+omega) <= 1 and int P_1 (1+tau^2) <= 2 omega.

*Proof.* P_0, P_1 are the Poisson kernels of the strip at the point omega (they decay like exp(-pi|tau|)). Let j be Hermitian, |j|_2 = 1, with <j^[2/q], F(omega)> = |F(omega)|, and G(zeta) = j^[1 - 2 kappa zeta]. As 2/q = 1 - 2 kappa omega, G(omega) = j^[2/q]. On Re zeta = 0 we have |G|_2 = 1. On Re zeta = 1 the norm of G is at most 1 in the dual of S_{p_0}: for p_0 = 1 the exponent is imaginary and G is a partial isometry, for p_0 = 4 the exponent has real part 3/2 and |G|_{4/3} = 1. The function tr G(zeta)F(zeta) is analytic in the open strip, bounded and continuous on the closed strip. Represent its value at omega by the Poisson formula and use Hoelder's inequality. The moments come from the harmonic functions 1, Re zeta and (Im zeta)^2 - (Re zeta)^2, whose growth is allowed by the decay of the kernels: the last one gives -omega^2 = int P_0 tau^2 + int P_1 (tau^2 - 1). Finally int P_0 tau^2 <= omega - omega^2 = omega(1-omega). QED

**Lemma 5 (near side).** For unit u, v and delta = |u-v|_2: |u(i tau) - v(i tau)|_2^2 <= (1+tau^2) delta^2.

*Proof.* The exponent is 1 + i tau' with |tau'| <= |tau|. For s, t of the same sign, with phi = tau' ln(s/t), the scalar expression is (s-t)^2 + 2st(1-cos phi) <= (s-t)^2 + tau^2 st ln^2(s/t) <= (1+tau^2)(s-t)^2, since the geometric mean is at most the logarithmic mean. For opposite signs it is s^2+t^2+2|st|cos phi <= (s-t)^2. QED

**Lemma 6 (far side).** Let u, v be unit vectors, delta = |u-v|_2, X = u(1+i tau), Y = v(1+i tau). For every complex beta

    |Y + beta (X - Y)|_{p_0} <= 1 + Gamma(|beta|) (1+tau^2) delta^2,   Gamma(r) = 3(r + r^2 + r^3 + r^4).

Moreover |X - Y|_{p_0} <= 3 (1+tau^2) delta^(1/2).

*Proof for p_0 = 1.* The exponent is 2 + i tau, so X = x_1 x_2, Y = y_1 y_2 with x_1 = u, x_2 = |u|^(1+i tau), y_1 = v, y_2 = |v|^(1+i tau). Put e_i = x_i - y_i. Then |e_1|_2 = delta, |e_2|_2^2 <= (1+tau^2) delta^2 as in Lemma 5 (apply it to |s|,|t| and use (|s|-|t|)^2 <= (s-t)^2), and

    Y + beta(X-Y) = (y_1 + beta e_1)(y_2 + beta e_2) + beta(1-beta) e_1 e_2.

First, tr y_1 e_1 = -delta^2/2, so |y_1+beta e_1|_2^2 <= 1 + (|beta|+|beta|^2) delta^2. Next, tr y_2* e_2 = sum w_ij |s||t| exp(i phi) - 1 with phi = tau ln|s/t|. Its real part has modulus |e_2|_2^2/2 <= (1+tau^2)delta^2/2. For the imaginary part use | sin phi - phi | <= phi^2/2, st ln^2(s/t) <= (s-t)^2 and

    | st ln(s/t) - (s^2-t^2)/2 | <= (s-t)^2/2     (s,t > 0),

which for s/t = exp(2y), y >= 0, says sinh 2y - 2y <= cosh 2y - 1. As sum w_ij (s_i^2 - t_j^2) = 0, the imaginary part has modulus at most (|tau| + tau^2) delta^2/2. With |tau| <= (1+tau^2)/2 we get |tr y_2* e_2| <= (5/4)(1+tau^2)delta^2, and |y_2+beta e_2|_2^2 <= 1 + ((5/2)|beta| + |beta|^2)(1+tau^2)delta^2. Therefore the S_1 norm in question is at most

    1 + (1/2)((7/2)|beta| + 2|beta|^2)(1+tau^2)delta^2 + |beta|(1+|beta|)(1+tau^2)delta^2 <= 1 + (3|beta|+3|beta|^2)(1+tau^2)delta^2.

Finally X - Y = e_1 x_2 + y_1 e_2 gives |X-Y|_1 <= 2(1+tau^2)^(1/2) delta <= 2 sqrt(2) (1+tau^2) delta^(1/2), as delta <= 2.

*Proof for p_0 = 4.* Now X = f(u), Y = f(v), f(t) = sgn(t)|t|^(1/2 - i tau/2). Let D = X - Y and c^2 = (3/2)(1+tau^2)delta^2.

(a) |Y*D|_2, |DY*|_2, |X*D|_2 are at most c. By lifting this is |t| |f(s)-f(t)|^2 <= (3/2)(1+tau^2)(s-t)^2 (and the same with s and t exchanged). For opposite signs the left side is at most |t|(|s|^(1/2)+|t|^(1/2))^2 <= (3/2)(|s|+|t|)^2: with |t| = 1, |s| = x^2 this follows from 1+x <= (3/2)^(1/2)(1+x^2), whose discriminant is negative. For the same sign, let s,t >= 0: the left side is t(s^(1/2)-t^(1/2))^2 + 2t(st)^(1/2)(1-cos phi), phi = (tau/2) ln(s/t). The first term is at most (s-t)^2, the second at most (tau^2/4) t (st)^(1/2) ln^2(s/t), and

    t (st)^(1/2) ln^2(s/t) <= 2.78 (s-t)^2.                                              (3)

With s/t = exp(2y), (3) is y^2 exp(-y) <= 2.78 sinh^2 y. It is clear for y >= 0. For y = -g < 0 it follows from exp(-g/2) sinh(g)/g >= 0.6: for g <= 1 because exp(-1/2) > 0.6; for 1 <= g <= 2 because sinh(g)/g >= 1+g^2/6 and (1+g^2/6)exp(-g/2) is decreasing, with value 0.613... at g = 2; for g >= 2 because (exp(g/2) - exp(-3g/2))/(2g) is increasing there, with value 0.667... at g = 2.

(b) From D*D = X*D - Y*D, |D*D|_2 <= 2c.

(c) The number l = tr Y*YY*X - 1 satisfies |l| <= 1.05 (1+tau^2) delta^2. By lifting and the normalizations, l = sum w_ij E(s_i,t_j) with

    E(s,t) = sgn(st)|t|^(3/2)|s|^(1/2) exp(-i phi) - (3t^2+s^2)/4 + i (tau/4)(s^2-t^2),   phi = (tau/2) ln|s/t|.

By homogeneity let |t| = 1 and x = |s|. Same sign: 0 <= (3+x^2)/4 - x^(1/2) <= (3/4)(1-x)^2, where the second inequality is (y-1)^2(y+2) >= 0 with y = x^(1/2). By (3), x^(1/2)(1-cos phi) and x^(1/2)|sin phi - phi| are at most x^(1/2) phi^2/2 <= 0.3475 tau^2 (1-x)^2. Also

    | x^(1/2) ln x - (x^2-1)/2 | <= (1-x)^2.                                             (4)

With x = exp(2y), (4) is |sinh 2y - 2y exp(-y)| <= 4 sinh^2 y. For y >= 0: 0 <= sinh 2y - 2y exp(-y) <= (sinh 2y - 2y) + 2y^2 <= 4 sinh^2 y. For y = -g < 0: sinh 2g - 2g exp(g) <= sinh 2g - 2g <= 2 sinh^2 g, and 2g exp(g) - sinh 2g = 2g cosh g + 2g sinh g - 2 sinh g cosh g <= 2 sinh^2 g. Altogether |E| <= (3/4 + 0.695 tau^2 + |tau|/2)(1-x)^2 <= (1+tau^2)(1-x)^2. Opposite signs: |E| <= (3+x^2)/4 + x^(1/2) + (|tau|/4)(1+x)^2 <= (0.9 + |tau|/4)(1+x)^2 <= 1.05(1+tau^2)(1+x)^2, where 0.9(1+x)^2 - (3+x^2)/4 - x^(1/2) = 0.65 y^4 + 1.8 y^2 - y + 0.15 > 0 since the discriminant of 1.8 y^2 - y + 0.15 is negative.

Now let Z = Y + beta D. Then Z*Z = Y*Y + N + |beta|^2 D*D, N = beta Y*D + conj(beta) D*Y, and |Z|_4^4 = |Z*Z|_2^2 is

    1 + 2 Re tr Y*Y N + |N|_2^2 + 2|beta|^2 tr Y*Y D*D + 2|beta|^2 Re tr N D*D + |beta|^4 |D*D|_2^2.

Here 2 Re tr Y*Y N = 4 Re(beta l) (note tr Y*YY*Y = 1 and that Y is normal), |N|_2 <= 2|beta|c, tr Y*Y D*D = |DY*|_2^2 <= c^2. So with r = |beta|

    |Z|_4^4 <= 1 + (1+tau^2)delta^2 (4.2 r + 6 r^2 + 3 r^2 + 12 r^3 + 6 r^4),

and the fourth root is at most 1 + (1+tau^2)delta^2(1.05 r + 2.25 r^2 + 3 r^3 + 1.5 r^4). Finally |D|_4 = |D*D|_2^(1/2) <= (2c)^(1/2) <= 1.6 (1+tau^2) delta^(1/2). QED

## 5. Two consequences for the second difference

Let v_+ = A + s = -w, v_- = A - s = z, N_+- = |v_+-|, n = min(N_+, N_-) >= b >= sigma, S = N_+ + N_- = 2|A| + V(s), g = |N_+ - N_-|/2 <= sigma, e = |v_+~ - v_-~|_2. By Corollary 3,

    V(s) = N_+ + N_- - |v_+ + v_-| >= m (N_+ N_-/S) e^2 >= (m n/2) e^2.                  (5)

Exchanging z and w changes A into -A and v_+ into -v_-, and nothing in (2) changes. So let N_+ >= N_-, and consider

    G(zeta) = (1/2)[ N_+ v_+~(zeta) - N_- v_-~(zeta) ],   G(omega) = s.

By Lemma 5 and |Pu-Qv|_2^2 = (P-Q)^2 + PQ|u-v|_2^2 (unit u,v),

    |G(i tau)|_2^2 <= g^2 + (1/4) N_+ N_- (1+tau^2) e^2.                                 (6)

**Lemma 7.** sigma <= ( g^2 + S V(s)/(4m) )^(1/2) + omega S/2.

*Proof.* On the far side |G| <= S/2. On the near side use (6), (5) and Jensen's inequality for the concave square root: with k = N_+N_-e^2/4, int P_0 (g^2 + (1+tau^2)k)^(1/2) <= (1-omega)(g^2 + (1+omega)k)^(1/2) <= (g^2+k)^(1/2). QED

**Lemma 8.** If sigma > 0 and rho = n/sigma (>= 1), then sigma - g <= 34 rho^3 V(s).

*Proof.* Case g >= sigma/2. Then G = g [Y + beta(X-Y)] with Y = v_+~(zeta), X = v_-~(zeta), beta = -n/(2g), |beta| <= rho. By (6) the near side is at most g + N_+N_-(1+tau^2)e^2/(8g), by Lemma 6 the far side at most g + g Gamma(|beta|)(1+tau^2)e^2. So sigma - g <= e^2 [ N_+N_-/(8g) + 2 omega g Gamma(|beta|) ]. As N_+ = n + 2g <= 3n, the first term is at most (3/4) n rho. As g|beta| = n/2, g Gamma(|beta|) <= 6 n rho^3. By (5), e^2 <= 2V(s)/(mn). Total: (2/m)(0.75 + 12 omega) rho^3 V(s) <= 3.6 rho^3 V(s).

Case g < sigma/2. By (6) the near side is at most g + (1/2)(N_+N_-)^(1/2)(1+tau^2)^(1/2) e, and by Lemma 6 the far side at most g + (n/2) 3 (1+tau^2) e^(1/2). Now N_+ <= n + sigma <= 2n, and int P_0(1+tau^2)^(1/2) <= 1 by the Cauchy-Schwarz inequality. So sigma/2 < sigma - g <= 0.7075 n e + 3 omega n e^(1/2). Either 0.7075 n e >= sigma/4, so e >= 0.35/rho, or e^(1/2) >= 1/(12 omega rho), so e >= 66/rho^2. In both cases e >= 0.35/rho^2, and (5) gives V(s) >= 0.2449 * 0.1225 n/rho^4 >= 0.0299 sigma/rho^3. Hence sigma <= 34 rho^3 V(s). QED

**Lemma 9.** For 0 <= lambda <= 1 (and N_+ >= N_-), |A - lambda s| + lambda sigma - |A| <= lambda ( sigma - g + V(s)/2 ).

*Proof.* The function f(t) = |A+ts| is convex, so f(-lambda) - f(0) <= lambda (f(-1) - f(0)) = lambda (N_- - |A|) = lambda (V(s)/2 - g). QED

## 6. Proof of (2)

Scale so that b = 1. Write V = V(s) and K = |A|. By Corollary 3, T >= (m/2)Delta^2, so with Dd := Delta^2/4 in [0,1]

    (1 - 2 alpha) Dd <= T.                                                               (7)

From |x+y| = 2 sigma and the definition of T,

    2 sigma = 1 + a - 2aT/(1+a),    T = (1+a)(1+a-2 sigma)/(2a).                         (8)

**Simple upper bound.** Let F_+-(zeta) = K A~(zeta) +- (1/2)(x~(zeta) - y~(zeta)), so F_+-(omega) = A +- d/2 (omit the first term if A = 0). On the near side the parallelogram law and Lemma 5 give |F_+|_2 + |F_-|_2 <= 2(K^2 + (1+tau^2)Dd)^(1/2). On the far side |F_+| + |F_-| <= 2K + 2. By Lemma 4 and Jensen (as in Lemma 7; h(D) = (K^2+D)^(1/2) - K is concave, h(0) = 0, so (1-omega)h((1+omega)D) <= h(D)),

    V(d/2) <= 2 [ (K^2 + Dd)^(1/2) - K ] + 2 omega.                                      (9)

### 6.1 Case K >= 1.4, sigma < 1/8

By (8) and AM-GM, T > (1+a)(3/4+a)/(2a) = (7/4 + a + 3/(4a))/2 >= (7/4 + sqrt 3)/2 > 1.74. By (9), V(d/2) <= Dd/K + 2 omega < 0.75. So (2) holds.

### 6.2 Case K >= 1.4, sigma >= 1/8

Assume V < V(d/2), otherwise (2) is clear. Then V < 2|d/2| <= 2. Hence n <= S/2 <= K + 1 <= 1.72 K and rho <= 13.8 K, so 34 rho^3 <= 89400 K^3. Put

    lambda = 1/(180000 K^3),   A1 = |A - lambda s| + lambda (a+1)/2.

By Lemmas 8 and 9, and because (a+1)/2 = sigma + (a+1-|x+y|)/2 with a+1-|x+y| <= T,

    A1 <= K + V/2 + lambda T/2,                                                          (10)

since 2 lambda (89400 K^3 + 1/2) <= 1. Also A1 >= K by the triangle inequality. Define R > 1 by R^(1-omega) = 4/lambda and

    F_+-(zeta) = |A - lambda s| (A - lambda s)~(zeta) + (lambda/2)[ a x~(zeta) + y~(zeta) ] +- (1/2) R^(omega - zeta) [ x~(zeta) - y~(zeta) ].

(A - lambda s is not 0 since K > sigma.) Then F_+-(omega) = A - lambda s + lambda s +- d/2 = A +- d/2.

*Near side.* The sum of the first two terms has S_2 norm at most A1, and the last one squared is at most R^(2 omega)(1+tau^2)Dd. By the parallelogram law |F_+|_2 + |F_-|_2 <= 2(A1^2 + R^(2 omega)(1+tau^2)Dd)^(1/2) <= 2 A1 + R^(2 omega)(1+tau^2)Dd/K.

*Far side.* With X = x~(zeta), Y = y~(zeta), the last two terms are (lambda/2)(a+1)[Y + beta(X-Y)], where

    beta = a/(a+1) +- R^(omega-zeta)/(lambda(a+1)),   |beta| <= (a + 1/4)/(a+1) <= 5/8,   Gamma(5/8) < 5.

By Lemma 6 |F_+-| <= A1 + 5 lambda (1+tau^2) Delta^2 (as (a+1)/2 <= 1).

By Lemma 4 and (10), with Delta^2 = 4 Dd,

    V(d/2) <= V + lambda T + [ R^(2 omega)/K + 80 omega lambda ] Dd.

By (7), (2) follows if

    R^(2 omega)/K + 80 omega lambda <= (1 - lambda)(1 - 2 alpha).                        (11)

Put E = 2 omega/(1-omega) <= 0.0207. Then R^(2 omega)/K = (720000 K^3)^E / K is decreasing in K, and at K = 1.4 its logarithm is at most 0.0207 * 14.4970 - 0.3364 < -0.0363, so R^(2 omega)/K < 0.9644. As lambda < 2.1e-6, the left side of (11) is below 0.965, and the right side is above 0.979. So (2) holds.

### 6.3 Case K < 1.4

By (9) it suffices to show

    M := V + T - 2[(K^2+Dd)^(1/2) - K] - 2 omega >= 0.                                   (12)

Since n >= 1, g = S/2 - n <= K + V/2 - 1. In particular V >= 2(1-K). Lemma 7 and (1) give

    sigma <= ( (K - 1 + V/2)^2 + (2K+V)V/1.959 )^(1/2) + 0.0051 (2K + V).                (13)

(Here K - 1 + V/2 >= 0, and the right side is increasing in K and in V on this range.) From (8): if T <= 1/2 then 2aT/(1+a) <= a, so sigma >= 1/2. If T <= 1 then 2 sigma >= (1+a^2)/(1+a) >= 2 sqrt 2 - 2, so sigma > 0.414. Also Dd <= 1, and by (7) Dd <= T + 2 alpha Dd <= T + 0.0204; and 2 omega <= 0.0204.

(i) *T > 1.* If K >= 1, 2[(K^2+Dd)^(1/2)-K] <= 2 sqrt 2 - 2 < 0.829 and M > 0.15. If K < 1, V >= 2(1-K) gives M >= 2 + T - 2(1+1)^(1/2) - 2 omega > 0.15.

(ii) *T <= 1/2, K >= 1.* If V < 0.04, the right side of (13) is below ( 0.42^2 + 2.84*0.04/1.959 )^(1/2) + 0.0051*2.84 < 0.4987 < sigma, a contradiction. So V >= 0.04. Since 2[(K^2+Dd)^(1/2)-K] <= Dd/K <= Dd <= T/(1-2 alpha) <= T + 0.0105, M >= 0.04 - 0.0105 - 0.0204 > 0.

(iii) *1/2 < T <= 1, K >= 1.15.* M >= T (1 - 1/(0.9796 * 1.15)) - 0.0204 > 0.5 * 0.112 - 0.0204 > 0.

(iv) *1/2 < T <= 1, 1 <= K < 1.15.* If V < 0.05, the right side of (13) is below ( 0.175^2 + 2.35*0.05/1.959 )^(1/2) + 0.0051*2.35 < 0.314 < sigma. So V >= 0.05 and M >= 0.05 - 0.0204 - 0.0204 > 0.

(v) *T <= 1, K < 1.* If V < 0.1, the right side of (13) is below ( 0.05^2 + 2.1*0.1/1.959 )^(1/2) + 0.0051*2.1 < 0.343 < sigma. So V >= 0.1.
If K >= 0.8: the function 2[(k^2+Dd)^(1/2)-k] has derivative -2[1 - k/(k^2+Dd)^(1/2)], which is increasing in k, and its value at k = 1 is at most Dd. So its value at K is at most Dd + 2(1-K)[1 - K/(K^2+Dd)^(1/2)] <= Dd + V[1 - K/(K^2+Dd)^(1/2)], and M >= V K/(K^2+1)^(1/2) + (T - Dd) - 2 omega >= 0.1*0.62 - 0.0408 > 0.
If K < 0.8: by V >= 2(1-K), M >= 2 + T - 2(0.64+Dd)^(1/2) - 0.0204 >= 2 + Dd - 2(0.64+Dd)^(1/2) - 0.0408. With y = (0.64+Dd)^(1/2) this is (y-1)^2 + 0.36 - 0.0408 > 0.

This proves (12), hence (2), hence (H). As C_p >= 1 always, C_p = 1. The case p = 2 is Hlawka's inequality. QED

## 7. Remarks

1. The restriction on p comes almost entirely from (11), that is from 2 omega ln(4/lambda) < ln K at the threshold K = 1.4. The constant 180000 enters only through its logarithm. Tuning would enlarge the interval by a moderate factor, but this argument cannot reach the conjectured endpoints.
2. The naive perturbation of the parallelogram law fails. With P = sum over the three pairings {ij|kl} of (|x_i|+|x_j|-|x_i+x_j|)(|x_k|+|x_l|-|x_i+x_j|), Sg = sum |x_i| and Eo = sum |x_i|^2 - sum over the pairings of |x_i+x_j|^2, one has the identity Sg H = P + Eo. For p > 2 the ratio Eo/P tends to -1 along commuting triples of widely different sizes (x = eps^2 e_1, y = eps e_1, z = e_2 with eps -> 0). So an estimate |Eo| <= C|p-2| P is false, and the scale-free reduction of Section 2 is needed.
3. Lemma 6 is where both far exponents matter. On S_1 and on S_4 the norm of W v(1+i tau) - c u(1+i tau) exceeds W - c only by a quadratic quantity in |u-v|_2, although |u(1+i tau) - v(1+i tau)| itself is of first order (p_0 = 1) or of order 1/2 (p_0 = 4).

## 8. Numerical evidence for more (not proved, not used)

Random-start L-BFGS minimization of Sg H / P (which is 1 at p = 2 and negative exactly when (H) fails). Entries are the smallest values found, so they are upper bounds for the infimum. Real and complex matrices of the stated size.

| p | real 2x2 | complex 2x2 | complex 3x3 | complex 4x4 |
|---|---|---|---|---|
| 1.42 | 0.16428 | 0.02711 | 0.02711 | |
| 1.5 | 0.38726 | 0.30053 | 0.30053 | 0.30053 |
| 1.7 | 0.70003 | 0.70047 | 0.70843 | |
| 1.9 | 0.90001 | 0.90005 | 0.90006 | |
| 1.97 | 0.97001 | 0.97004 | 0.97012 | |
| 2.1 | 0.28234 | 0.28049 | 0.37158 | |
| 2.3 | 0.02204 | 0.02677 | 0.04901 | |
| 2.5 | 0.00241 | 0.00588 | 0.02589 | |

At p = 1.5, 1.8, 2.2, 2.5 real 4x4, complex 4x4 and complex 5x5 matrices were also run, and at p = 1.7, 1.8, 1.9 structured starts near Jordan blocks of sizes 4, 6, 8. No violation of (H) was found in [1.42, 2.7]. This suggests:

* (H) holds exactly on [p_c, p_W] = [2 ln 2/ln(8/3), ln 3/ln(3/2)]. It fails below p_c and above p_W by the companion note x15 and by Esa.
* For p < 2 close to 2, the infimum of Sg H/P equals p - 1. For p > 2 it appears to be 0, in agreement with Remark 2.
* A direct search for large ratios at p = 2.8, 3, 4, 8 in sizes 3, 4 (complex) and 4, 5 (Hermitian) found only values that agree with K_p to about 1e-6 (K_3 = 1.09325, K_4 = 1.46711, K_8 = 3.18561). This supports C_p = K_p for p > 2 but proves nothing.

## 9. References

1. K. M. R. Audenaert, F. Kittaneh, *Problems and Conjectures in Matrix and Operator Inequalities*, arXiv:1201.5232, Section 8.2, Problem 7.
2. S. Lee, *The Hlawka-Schatten inequality: an exposition of recent progress*, arXiv:2611.30356.
3. E. Esa, *Dimension-independent Hlawka constants for Schatten norms*, github.com/savarin/hlawka-schatten (existence, diagonal constant K_p, K_p = 1 up to ln 3/ln(3/2)).
4. J. Bergh, J. Loefstroem, *Interpolation Spaces*, Springer 1976 (Poisson kernels of the strip, Section 4; interpolation of Schatten classes is not used as a black box, Lemma 4 is proved directly).

## 10. Verification

`python3 -IB verify.py` uses only the standard library and refuses to run under -O or -OO. It checks

* in exact rational arithmetic: the algebra of Lemma 1, the exponent bookkeeping, the AM-GM weights, the polynomial and discriminant certificates of Lemma 6 and the coefficient sums there;
* in outward-rounded interval arithmetic (assuming the platform log and exp are accurate to 1e-13 relative): every numerical constant of Lemmas 6 and 8 and of Section 6, for the whole interval 1.98 <= p <= 2.01;
* in floating point, as an audit and not as a proof: Lemmas 1, 2, 4 (moments), 5, 6, 7, 8 and inequalities (2), (H) on seeded random and nearly degenerate noncommuting triples, with a negative control (p = 1.3, the 2x2 triple of the companion note, where (H) fails).

The verifier does not replace the proof in Sections 2 to 6.
