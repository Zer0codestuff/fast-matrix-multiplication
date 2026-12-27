# Sharp large-p asymptotics of the Hlawka constants of the Schatten norms, and noncommutative lower bounds near p = 1

Partial results on OpenProblemsInNLA MI-25 (Audenaert and Kittaneh, arXiv:1201.5232, Section 8.2, Problem 7).

## 0. Status and results

For 1 <= p < infinity let C_p be the least constant such that, for all complex matrices X, Y, Z of a common size,

    L <= C_p R,   L = |X| + |Y| + |Z| - |X+Y+Z|,   R = D(X,Y) + D(X,Z) + D(Y,Z),       (0)

where |.| is the Schatten p-norm and D(U,V) = |U| + |V| - |U+V|. Let K_p be the least constant for diagonal matrices. Clearly 1 <= K_p <= C_p (take (X,-X,0) for the first inequality). All logarithms are natural.

**MI-25 is not resolved here.** The exact value of C_p for p != 2 remains open. What is proved:

**Theorem A (sharp limit at infinity).** For every p >= 2,

    C_p <= p/(3 ln 2) + 34 sqrt(p),                                                    (A1)

and for every p >= 8

    C_p >= K_p >= p/(3 ln 2) - (ln p)/4 - 1.                                           (A2)

Hence lim C_p / p = lim K_p / p = 1/(3 ln 2) = 0.48089..., and C_p / K_p -> 1. Noncommutativity does not change the leading term at infinity.

**Theorem B (lower bound at p = 1).** Put s = p - 1. For 0 < s <= 2/3,

    C_p >= 2 / ( 3 s (ln(1/s) + 2) ),                                                  (B1)

while C_p <= 2p/(p-1) for 1 < p <= 2. So C_p tends to infinity as p -> 1+ at least as fast as (2/3) / (s ln(1/s)) and at most as fast as 2/s. The logarithmic gap is open.

**Theorem C (strict separation below an explicit exponent).** Let p_c = 2 ln 2 / ln(8/3) = 1.41339.... For 1 < p < p_c,

    C_p >= 2 / (6 - sqrt(6) 2^(1/p)) > 1 = K_p.                                        (C1)

The witness consists of three rank-one complex symmetric 2 x 2 matrices with a threefold symmetry.

### What was known

* C_2 = 1 (Hlawka), and K_p = 1 for 1 <= p <= 2 (embedding of l_p into L_1).
* C_1 = infinity: M. J. Colbrook (2026-09-11, MI-25 record). Simpler 2 x 2 example: S. Lee, arXiv:2611.30356v1, Theorem 2.1.
* C_p < infinity for 1 < p < infinity: E. Esa (github.com/savarin/hlawka-schatten, PALOMAR-2026-09-07-000005); written proof in Lee, Theorem 2.3. No asymptotic statement about C_p is made in these sources.
* The diagonal constant K_p. Esa's formula is

      K_p = max over 1/2 <= t <= 2 of [3 (t^p+2)^(1/p) - 3^(1/p) |2-t|] / [6 (t^p+2)^(1/p) - 3 (2|1-t|^p + 2^p)^(1/p)],

  registered for p >= 256 (PALOMAR-2026-09-25-000006). The current repository README also states a Lean proof for every p >= 1 ("Synthesis", registration pending), with K_p = 1 exactly up to p_W = ln 3 / ln(3/2) = 2.7095.... Therefore the diagonal gap 1 < p < 256 mentioned in older summaries is reported closed by Esa, and nothing in this note claims it. Our proofs do not use this formula: (A2) is a direct computation with Esa's cyclic triple.
* Two external theorems are used in the upper bounds: Audenaert's trace inequality (Lemma 2, arXiv:1109.3057, Corollary 1), and, for the crude bounds of Section 6 only, the comparison theorem of Esa and Lee (arXiv:2611.30356v1, proof of Theorem 2.3).

A web search on 2026-12-27 found no earlier determination of the asymptotics of C_p. The proofs have had no independent review.

## 1. Setup for Theorem A

Let p >= 4, q = p/(p-1), e = 2/(p-1), so that

    q - 1 = 1/(p-1) = e/2,     2q = 2 + e,     (p-1)(q-1) = 1,     e p = 2q.

Write |M|_2 for the Hilbert-Schmidt norm. If X = 0 (or Y = 0 or Z = 0) then L <= R by inspection, so let x = |X|, y = |Y|, z = |Z| all be positive.

**Doubling.** For X of size N x M let H(X) be the Hermitian matrix [[0, X], [X*, 0]] and G = diag(I_N, -I_M). For J of size N x M put

    J# = (1/2) [[ |J*|, J ], [ J*, |J| ]].

A singular value decomposition J = sum s_i u_i v_i* gives J# = sum s_i f_i f_i*, with the orthonormal vectors f_i = (u_i, v_i)/sqrt(2). Hence J# >= 0, |J#|_{S_q} = |J|_{S_q}, and tr J# H(X) = Re tr J* X. The vectors G f_i = (u_i, -v_i)/sqrt(2) are orthogonal to every f_k, so

    J# G J# = 0.                                                                       (1)

For a Hermitian H write H = H_+ - H_-. If H = H(X)/x then H has the eigenvalues +-s_i(X)/x, so tr H_+^p = 1, and G H G = -H gives H_- = G H_+ G. By Hoelder, for every W >= 0,

    tr W H(X) <= tr W H(X)_+ <= |W|_{S_q} |X|,                                         (2)

and equality holds for W = J# when J is a norming functional of X (|J|_{S_q} = 1 and Re tr J* X = |X|).

Let J_12, J_13, J_23 be norming functionals of X+Y, X+Z, Y+Z (any unit vector if the sum vanishes) and A_12 = J_12#, and so on. These are positive with tr A^q = 1. Let H_X = H(X)/x, and similarly for Y, Z. For U in {X,Y,Z} and a pair ij containing U, put

    d_U(ij) = 1 - tr A_ij H_U >= 0.

Then D(X,Y) = x d_X(12) + y d_Y(12), and similarly for the other pairs. Summing,

    R = sum of |U| d_U(ij) over the six incidences.                                    (3)

**Functional calculus convention.** If S and T are Hermitian with eigenbases (i), (j) and eigenvalues s_i, t_j, and w_ij = |<i|j>|^2, then tr f(S) g(T) = sum w_ij f(s_i) g(t_j), and |f(S) - g(T)|_2^2 = sum w_ij |f(s_i) - g(t_j)|^2. Scalar inequalities of the form sum_k f_k(s) g_k(t) >= 0 therefore lift to traces. This is used repeatedly.

## 2. Lower bound for the pair defects

Let A, B >= 0 with tr A^q = tr B^q = 1 and put a = A^(1/2), b = B^(1/2),

    Delta^2 = |a^q - b^q|_2^2 = 2 - 2 tr a^q b^q,     f = tr a^q b^q = 1 - Delta^2/2 in [0,1].

**Lemma 2 (Audenaert 2011, Corollary 1).** For 1 <= q <= 2 and A, B >= 0,

    tr (A+B)^q <= tr A^q + tr B^q + (2^q - 2) tr A^(q/2) B^(q/2).

*Proof, for completeness.* For 1 < q < 2, u^q = c_q * integral over t > 0 of (exp(-tu) - 1 + tu) t^(-1-q) dt with c_q > 0. The Golden-Thompson inequality tr exp(-t(A+B)) <= tr exp(-tA) exp(-tB), and equality of traces for the affine terms, give tr (A+B)^q <= sum w_ij (a_i + b_j)^q. It remains to see that (u+v)^q <= u^q + v^q + (2^q - 2)(uv)^(q/2). By homogeneity let u = exp(r), v = exp(-r), r >= 0. The difference 2 cosh(qr) + 2^q - 2 - (2 cosh r)^q vanishes at r = 0, and its derivative is 2q[sinh(qr) - sinh(r)(2 cosh r)^(q-1)]. For fixed r > 0, ln sinh(qr) is concave in q, the logarithm of the other term is affine in q, and both agree at q = 1 and q = 2. So the derivative is nonnegative. QED

**Lemma 3.** 2 - |A+B|_{S_q} >= g Delta^2 with g = (1 - 2^(1-q))/q.

*Proof.* Lemma 2 gives tr (A+B)^q <= 2^q - (2^q - 2) Delta^2/2 = 2^q [1 - (1 - 2^(1-q)) Delta^2/2]. Take the power 1/q <= 1 and use (1-u)^(1/q) <= 1 - u/q. QED

Let Delta_X be the quantity Delta for (A_12, A_13), Delta_Y for (A_12, A_23), Delta_Z for (A_13, A_23). By (2), x d_X(12) + x d_X(13) = 2x - tr (A_12 + A_13) H(X) >= x (2 - |A_12 + A_13|_{S_q}). With (3) and Lemma 3,

    R >= g ( x Delta_X^2 + y Delta_Y^2 + z Delta_Z^2 ).                                (4)

Since pg = (p-1)(1 - exp(-ln 2/(p-1))) and 1 - exp(-u) >= u - u^2/2,

    p g >= ln 2 (1 - ln 2/(2(p-1))).                                                   (5)

## 3. Scalar and spectral lemmas

In this section a, b >= 0 are as in Section 2 (tr a^(2q) = tr b^(2q) = 1), G is as in Section 1, and H = H(U)/|U| for some U.

**Lemma 4.** For all numbers alpha, beta, h, s, k >= 0:

1. (1-k)^2 <= q (k^p/p + 1/q - k).
2. (h^(p/2) - s^q)^2 <= p (h^p/p + s^(2q)/q - h s^2).
3. (beta-alpha)^2 max(alpha,beta)^e <= (beta-alpha)(beta^(1+e) - alpha^(1+e)) <= (beta^q - alpha^q)^2.
4. beta^(2q)/(2q) + (1 - 1/(2q)) alpha^(2q) - alpha^(2q-1) beta <= (1/2)(1 + 1/p)(beta^q - alpha^q)^2.

*Proof.* (1) Since q/p = q-1, the claim is k^2 - (2-q)k <= (q-1)k^p, that is k <= (2-q) + (q-1)k^(p-1). This is weighted AM-GM because (q-1)(p-1) = 1.

(2) With u = h^(p/2), v = s^q the claim is u^(2/p) v^(2-2/p) <= (1-2/p) v^2 + (2/p) uv, which is weighted AM-GM.

(3) Let beta > alpha. Then beta^(1+e) - alpha^(1+e) >= (beta-alpha) beta^e, which is the first inequality. As 1+e = 2q-1, the difference of the last two expressions is alpha beta^(2q-1) + beta alpha^(2q-1) - 2(alpha beta)^q, a perfect square.

(4) Put c = 1 - 1/(2q) = (1/2)(1+1/p). By homogeneity let alpha = 1, v = beta^q. The claim c(v-1)^2 - v^2/(2q) - c + v^(1/q) >= 0 reads (1-1/q) v^2 + v^(1/q) >= (2-1/q) v. This is weighted AM-GM: the exponent is [2(1-1/q) + 1/q]/(2-1/q) = 1. QED

Summing Lemma 4(4) with the weights w_ij, and using the two normalizations,

    1 - tr a^(1+e) b <= (1/2)(1+1/p) Delta^2.                                          (6)

**Lemma 5 (cross terms).** Let h = b-a and d = 1 - tr a^2 H_+. Then d >= 0 and

    | tr a^(1+e) h - Re tr a H_+ h | <= sqrt(q d) Delta.

*Proof.* d >= 0 is (2). The left side is at most |a^(1-e/2)(a^e - H_+)|_2 |h a^(e/2)|_2 by Cauchy-Schwarz. With s_j, h_i the eigenvalues of a and H_+, the first factor squared equals sum w_ij s_j^(2-e)(s_j^e - h_i)^2. Lemma 4(1) with k = h_i/s_j^e, multiplied by s_j^(2q) (recall 2+e = 2q = ep), bounds it by q sum w_ij (h_i^p/p + s_j^(2q)/q - h_i s_j^2) = q d. (For s_j = 0 the term vanishes.) The second factor squared is sum w'_jk s_j^e (b_k - s_j)^2 <= Delta^2 by Lemma 4(3). QED

**Lemma 6 (the opposite sign).** Suppose in addition that a G a = b G b = 0. Let d = 1 - tr a^2 H_+, let c = b - f a, let eta > 0, and put

    Q = (1 + e/eta)^2 exp(2 eta),     v = exp(-eta(p-1)/2).

Then sqrt(tr c H_- c) <= sqrt( (1-f^2) + (3/2)(Q-1) Delta^2 ) + v ( 2 sqrt(d) + Delta/sqrt(p) ).

*Proof.* For l > 0 let F_l be the spectral projection of H_- for (l, infinity), so H_- = integral of F_l dl and tr c H_- c = integral of |F_l c|_2^2 dl. Let chi(u) = 1 for u <= exp(-2 eta), chi(u) = 0 for u >= exp(-eta), and affine in ln u in between. Put psi_l(s) = s chi(s^e/l) and phi_l(s) = s - psi_l(s) on [0,infinity). Then

* phi_l is nondecreasing with Lipschitz constant at most 1 + e/eta, since u chi'(u) >= -1/eta;
* phi_l(s) = 0 if s^e <= exp(-2 eta) l, and phi_l(s) = s if s^e >= exp(-eta) l;
* 0 <= psi_l(s) <= T_l := (exp(-eta) l)^((p-1)/2), since 1/e = (p-1)/2.

Write c = [phi_l(b) - f phi_l(a)] + [psi_l(b) - f psi_l(a)] and use Minkowski's inequality in L^2(dl; Hilbert-Schmidt).

*High part.* By the first two properties and Lemma 4(3), the integral of |phi_l(b) - phi_l(a)|_2^2 dl is at most sum w_ij (1+e/eta)^2 exp(2 eta)(b_j - a_i)^2 max(a_i,b_j)^e <= Q Delta^2. Also the integral of tr phi_l(b)^2 is at most exp(2 eta) tr b^(2+e) <= Q, and the integral of tr phi_l(a)^2 is at least exp(eta) tr a^(2+e) >= 1. From the identity |P - fS|_2^2 = f|P-S|_2^2 + (1-f)|P|_2^2 - f(1-f)|S|_2^2 and Delta^2 = 2(1-f),

    integral of |phi_l(b) - f phi_l(a)|_2^2 dl <= f Q Delta^2 + (1-f) Q - f(1-f)
        = (1-f^2) + (Q-1)(1-f)(2f+1) <= (1-f^2) + (3/2)(Q-1) Delta^2.

*Low part.* Let a~ = G a G and E = H_-^(p/2) - a~^q = G (H_+^(p/2) - a^q) G. Lemma 4(2) gives |E|_2^2 <= p d. Since a~ a = 0, H_-^(p/2) psi_l(a) = E psi_l(a), hence F_l psi_l(a) = F_l H_-^(-p/2) E psi_l(a), the inverse being taken on the range of F_l. With (i) an eigenbasis of H_- with eigenvalues h_i,

    integral of |F_l psi_l(a)|_2^2 dl <= sum_i |E* i|^2 h_i^(-p) * integral from 0 to h_i of (exp(-eta) l)^(p-1) dl
        = (v^2/p) |E|_2^2 <= v^2 d.

The same argument for b, with |H_-^(p/2) - b~^q|_2 <= |E|_2 + |a~^q - b~^q|_2 <= sqrt(pd) + Delta, gives the bound (v^2/p)(sqrt(pd) + Delta)^2. Add the square roots and use f <= 1. QED

**Lemma 7.** Let 0 <= t <= 1, w = (1-t)a + t b, m = 1 - t(1-t) Delta^2. Then tr w^(2q) <= m.

*Proof.* The function u^q is operator convex for 1 <= q <= 2, so 0 <= w^q <= V := (1-t)a^q + t b^q and tr w^(2q) <= tr V^2 = m. QED

## 4. The vertex estimate

Fix kappa in (0,1] and eta > 0, let Q and v be as in Lemma 6, and put

    sigma = 2 kappa + (3/2)(1+kappa)(Q-1) + 2(1+1/kappa) v^2/p + 2/p,     K = 20 + (18+q)/kappa.

**Proposition 8.** With h_X = yz/(y+z),

    L <= 2 h_X Delta_X^2 (1 + 2 sigma) + (1/2) x Delta_X^2 (kappa + 1/p) + 2 K R.      (7)

The same holds after permuting the roles of X, Y, Z.

*Proof.* Let A = A_12, B = A_13, a = A^(1/2), b = B^(1/2), Delta = Delta_X. By (1), a G a = b G b = 0. Let

    t = z/(y+z),   w = (1-t)a + t b,   m = 1 - t(1-t) Delta^2,   h = b - a.

Note y t = z(1-t) = h_X, y t^2 + z(1-t)^2 = h_X, t(1-t) <= 1/4, and m >= 1 - Delta^2/4 = (1+f)/2 >= 1/2.

*Test functional.* Put P_U = tr w^2 H_U and P = x P_X + y P_Y + z P_Z = tr w^2 H(X+Y+Z). By (2) and Lemma 7, P <= m^(1/q) |X+Y+Z| if P >= 0, and this is trivial if P < 0. So

    L <= m^(-1/q) [ x B_X + y B_Y + z B_Z ],   B_U = 1/p + m/q - P_U,                  (8)

because m^(1/q) <= 1/p + m/q. Moreover m^(-1/q) <= 1/m <= 2/(1+f) <= 2.

*The term B_X.* Let d_a = d_X(12), d_b = d_X(13). Expanding the quadratic form,

    P_X = (1-t)(1-d_a) + t(1-d_b) - t(1-t) tr h H_X h,     tr h H_X h <= tr h (H_X)_+ h.

Lemma 5 at a and at b (with h replaced by -h) and Lemma 4(3) give

    tr h (H_X)_+ h = Re tr b (H_X)_+ h - Re tr a (H_X)_+ h
        <= tr (b^(1+e) - a^(1+e))(b-a) + sqrt(q)(sqrt(d_a)+sqrt(d_b)) Delta <= Delta^2 + sqrt(q)(sqrt(d_a)+sqrt(d_b)) Delta.

(1 - tr a^2 H_+ <= 1 - tr a^2 H was used.) Since 1/p + 1/q = 1 and sqrt(q d) Delta <= kappa Delta^2/2 + q d/(2 kappa),

    B_X <= t(1-t) Delta^2 (kappa + 1/p) + (1 + q/(8 kappa))(d_a + d_b).                (9)

*The term B_Y.* Let d = d_Y(12), H = H_Y. From d = (1 - tr a^2 H_+) + tr a^2 H_- with both terms nonnegative, 1-d <= tr a^2 H_+ <= 1 and tr a^2 H_- <= d.

Positive part. By Lemma 5 and (6), Re tr a H_+ h >= -(1/2)(1+1/p) Delta^2 - sqrt(q d) Delta. Therefore

    Re tr w H_+ a = tr a^2 H_+ + t Re tr a H_+ h >= (1 - t Delta^2/2) - r,   r = d + t Delta^2/(2p) + t sqrt(q d) Delta.

By Cauchy-Schwarz (Re tr w H_+ a)^2 <= tr w^2 H_+ * tr a^2 H_+ <= tr w^2 H_+. As 0 <= 1 - t Delta^2/2 <= 1, this yields tr w^2 H_+ >= (1 - t Delta^2/2)^2 - 2r (if 1 - t Delta^2/2 < r the right side is not positive).

Negative part. With c = b - f a we have w = (1-t+tf) a + t c, so by Lemma 6

    sqrt(tr w^2 H_-) <= sqrt(d) + t sqrt(tr c H_- c) <= t sqrt((1-f^2) + (3/2)(Q-1)Delta^2) + 3 sqrt(d) + t v Delta/sqrt(p).

Using (u+u')^2 <= (1+kappa)u^2 + (1+1/kappa)u'^2, (3 sqrt(d) + t v Delta/sqrt(p))^2 <= 18 d + 2 t^2 v^2 Delta^2/p, and 1-f^2 <= Delta^2,

    tr w^2 H_- <= t^2(1-f^2) + kappa t^2 Delta^2 + (3/2)(1+kappa)(Q-1) t^2 Delta^2 + (1+1/kappa)(18 d + 2 t^2 v^2 Delta^2/p).

Collecting. Since 1/p + m/q = 1 - t(1-t)Delta^2 + t(1-t)Delta^2/p and 1 - (1 - t Delta^2/2)^2 = t Delta^2 - t^2 Delta^4/4, the terms without small factors are t^2 Delta^2 (1 - Delta^2/4) = t^2 (1-f^2). With 2 t sqrt(q d) Delta <= t(kappa Delta^2 + q d/kappa), and t^2 <= t,

    B_Y <= 2 t^2 (1-f^2) + sigma t Delta^2 + K d_Y(12).                                (10)

*The term B_Z.* Exchanging a and b, and t and 1-t: B_Z <= 2(1-t)^2(1-f^2) + sigma(1-t)Delta^2 + K d_Z(13).

*Conclusion.* x(d_a+d_b) + y d_Y(12) + z d_Z(13) = D(X,Y) + D(X,Z) <= R and 1 + q/(8 kappa) <= K. So

    x B_X + y B_Y + z B_Z <= 2(1-f^2) h_X + 2 sigma h_X Delta^2 + x t(1-t)Delta^2(kappa+1/p) + K R.

Multiply by m^(-1/q). For the first term use the factor 2/(1+f): 2(1-f^2) h_X * 2/(1+f) = 4(1-f)h_X = 2 h_X Delta^2. For the others use the factor 2, and t(1-t) <= 1/4. This is (7). QED

## 5. Proof of (A1) for p >= 400

By (4), |U| Delta_U^2 <= R/g for each U. Put

    L' = L - 2 K R - (kappa + 1/p) R/(2g).

Proposition 8 gives L' <= 2(1+2 sigma) h_U Delta_U^2 for each U in {X,Y,Z}. If L' <= 0 there is nothing to add. If L' > 0, multiply by |U|/h_U and sum. As 1/h_X = 1/y + 1/z,

    sum |U| Delta_U^2 >= L'/(2(1+2 sigma)) * [ x/y + x/z + y/x + y/z + z/x + z/y ] >= 3 L'/(1+2 sigma)

by AM-GM. With (4), L' <= (1+2 sigma) R/(3g). Hence for every p >= 4, kappa in (0,1], eta > 0,

    C_p <= (1+2 sigma)/(3g) + (kappa + 1/p)/(2g) + 2K.                                 (11)

(The case R = 0 is included: then L <= 0.)

Now let p >= 400, r = 1/sqrt(p) <= 1/20, kappa = 4r <= 1/5, eta = sqrt(2) r.

* e/eta = sqrt(2) r p/(p-1) <= 1.0026 sqrt(2) r, so Q <= exp(5.6643 r) and Q - 1 <= 6.55 r (convexity of exp on [0, 0.2833]).
* v^2 = exp(-sqrt(2)(p-1)/sqrt(p)) <= exp(-28).
* sigma <= 8r + (3/2)(6/5)(6.55) r + 0.1 r + 0.001 r <= 19.9 r.
* By (5), 1/g <= (p/ln 2)(1 + 0.71/p), because 1/(1-u) <= 1 + 2u on [0,1/2].

Then (1+2 sigma)/(3g) <= p/(3 ln 2) * (1 + 39.8 r)(1 + 0.71 r^2) <= p/(3 ln 2) + 19.21 sqrt(p). The second term of (11) is at most 2.93 sqrt(p). Finally 2K = 40 + (18+q) sqrt(p)/2 <= 2 sqrt(p) + 9.51 sqrt(p). The sum of the coefficients is below 33.7. This proves (A1) for p >= 400.

## 6. Crude explicit bounds, and (A1) for 2 <= p <= 400

**Proposition 9.** C_p <= 2p/(p-1) for 1 < p <= 2 and C_p <= 2p^2/(p-1) for p >= 2.

*Proof.* Let T(u) = |u|^p - pu + p - 1 and W(u) = (sgn(u)|u|^(p/2) - 1)^2 for real u. By the proof of Theorem 2.3 in Lee's paper (after Esa), C_p <= M/m whenever m W <= T <= M W on the real line and m <= 1 <= M. (Lee's m_p, M_p are m/p, M/p.) Let u >= 0 and s = |u|.

Case 1 < p <= 2, m = (p-1)/p, M = 2.
* T(u) <= 2W(u): this reads u^p + pu + (3-p) >= 4u^(p/2), AM-GM with weights 1/4, p/4, (3-p)/4.
* T(-s) <= 2W(-s): with s <= ((2-p)/p) s^p + ((2p-2)/p) s^(p/2) (AM-GM) one gets ps <= (2-p)s^p + (2p-2)s^(p/2) <= s^p + 4s^(p/2), and p-1 <= 2.
* T(u) >= (p-1)W(u): this reads (2-p)u^p + 2(p-1)u^(p/2) >= pu, AM-GM.
* T(-s) >= ((p-1)/p) W(-s): W(-s) = (1+s^(p/2))^2 <= p + (p/(p-1)) s^p, so the right side is at most (p-1) + s^p.

Case p >= 2, m = (p-1)/p, M = 2p.
* T(u) >= W(u) is Lemma 4(2) with s = 1. T(-s) >= ((p-1)/p)W(-s): W(-s) <= (p/(p-1))s^p + p, so the right side is at most s^p + p - 1.
* T(u) <= 2pW(u): with a = u^(p/2) this reads (2p-1)a^2 + p a^(2/p) + (p+1) >= 4pa, AM-GM.
* T(-s) <= 2pW(-s): for s <= 1, T(-s) <= 2p. For s >= 1, ps <= p s^(p/2), and p-1 <= 2p, 1 <= 2p. QED

For 2 <= p <= 400, 2p^2/(p-1) = 2p + 2 + 2/(p-1). The function 2p + 2 + 2/(p-1) - p/(3 ln 2) - 34 sqrt(p) is convex, and it is negative at p = 2 (less than -41) and at p = 400 (less than -70). So (A1) holds on [2,400]. QED

## 7. Proof of (A2)

Take the diagonal triple X = diag(-t,1,1), Y = diag(1,-t,1), Z = diag(1,1,-t) with t = 1 - (ln p)/p, p >= 8. Put n = (2+t^p)^(1/p). Then |X| = |Y| = |Z| = n, |X+Y+Z| = 3^(1/p)(2-t), and each pair sum has norm (2(1-t)^p + 2^p)^(1/p) >= 2. As t^p <= 1/p, 1 < n <= exp(B) with B = (ln 2 + 1/(2p))/p. So 0 < R' := 6(n-1), R <= R', and L >= 2 - zeta, zeta = (1 + (ln p)/p) 3^(1/p) - 1. From 1/(exp(B)-1) >= 1/B - 1/2,

    1/(6(n-1)) >= p/(6 ln 2) - 1/(12 (ln 2)^2) - 1/12 >= p/(6 ln 2) - 0.257.

Next, p zeta = 3^(1/p) ln p + p(3^(1/p) - 1). Since p(3^(1/p)-1) is decreasing and is below 1.179 at p = 8, and (ln p)/p <= (ln 8)/8 < 0.26, p zeta <= ln p + 1.179 + 1.179 * 0.26 < ln p + 1.49. In particular zeta < 1/2, so L > 0, and then R > 0 because L <= C_p R with C_p finite (Proposition 9). Consequently

    K_p >= L/R >= (2-zeta)(p/(6 ln 2) - 0.257) >= p/(3 ln 2) - 0.514 - (ln p + 1.49)/(6 ln 2) >= p/(3 ln 2) - (ln p)/4 - 1,

using 1/(6 ln 2) < 0.2405. QED

## 8. Proofs of Theorems B and C

Let om = exp(2 pi i/3), 0 < u <= 2/3, c = sqrt(1-u), s = sqrt(u). For k = 0,1,2 let v_k = (c, om^k s)^T and X_k = v_k v_k^T (transpose, not adjoint). Then |X_k| = 1 for every p. Since the sums over k of om^k and om^(2k) vanish, X_0+X_1+X_2 = diag(3c^2, 0), so L = 3 - 3(1-u) = 3u.

For j != k let g = <v_j, v_k> = 1 - u + u om^(+-1), so Re g = 1 - 3u/2 and (Im g)^2 = 3u^2/4. The matrix M = X_j + X_k = V V^T with V = [v_j v_k] satisfies

    |M|_2^2 = 2 + 2 Re g^2,     |det M| = |det V|^2 = 1 - |g|^2.

For a 2 x 2 matrix with singular values s_1 >= s_2, (s_1 +- s_2)^2 = |M|_2^2 +- 2|det M|. Hence s_1 + s_2 = 2 sqrt(1 - (Im g)^2) and s_1 - s_2 = 2 Re g:

    s_1, s_2 = sqrt(1 - 3u^2/4) +- (1 - 3u/2),     R = 6 - 3 (s_1^p + s_2^p)^(1/p).    (12)

*Theorem C.* For u = 2/3, s_1 = s_2 = sqrt(2/3), L = 2 and R = 6 - 3 * 2^(1/p) sqrt(2/3) = 6 - sqrt(6) 2^(1/p). For p > 1 we have 2^(1/p) < 2 < sqrt(6), so R > 0. The ratio exceeds 1 if and only if 2^(1/p) > 4/sqrt(6) = sqrt(8/3), that is p < p_c. The value K_p = 1 for p <= 2 is classical. QED

*Theorem B.* Let A = sqrt(1 - 3u^2/4) and y = s_2/(s_1+s_2) = (1 - (1-3u/2)/A)/2. Since A <= 1, 0 <= y <= 3u/4 <= 1/2. Next,

    2 - (s_1+s_2) = 2(1-A) = (3u^2/2)/(1+A) <= u^2,

because A >= sqrt(2/3) > 1/2. With p = 1+s (from here on s = p-1), (1-y)^p + y^p <= 1 and 1 - exp(-a) <= a,

    (s_1+s_2) - (s_1^p+s_2^p)^(1/p) <= 2[1 - (1-y)^p - y^p] <= 2s[(1-y) ln(1/(1-y)) + y ln(1/y)] <= 2 s y (1 + ln(1/y)).

The function y(1 + ln(1/y)) is increasing on (0,1), so y may be replaced by 3u/4. Therefore R/3 <= u^2 + (3/2) s u (1 + ln(4/(3u))), and

    C_p >= L/R >= 1/( u + (3/2) s (1 + ln(4/(3u))) ).

For u = s <= 2/3 the right side is (2/3)/( s [ ln(1/s) + 5/3 + ln(4/3) ] ), and 5/3 + ln(4/3) < 2. This is (B1). The upper bound is Proposition 9. QED

## 9. What remains open, and numerical evidence

Nothing in this section is proved or used above. The searches (double precision L-BFGS from random starts, `numerics_search.py`) give lower bounds only.

| p | K_p formula | best real 2x2 | best complex 2x2 | best 3x3 |
|---|---|---|---|---|
| 1.05 | 1 | 3.20054 | 3.20217 | 3.20214 |
| 1.1 | 1 | 2.00410 | 2.01396 | 2.01396 |
| 1.25 | 1 | 1.18940 | 1.21728 | 1.21728 |
| 1.3 | 1 | 1.09070 | 1.12330 | 1.12330 |
| 1.4 | 1 | 1.00000 | 1.00986 | 1.00986 |
| 1.42, 1.5, 1.75, 2.3, 2.5, 2.7 | 1 | 1.00000 | 1.00000 | 1.00000 |
| 3 | 1.09325 | 1.00000 | 1.00000 | 1.09325 |
| 4 | 1.46711 | 1.00000 | 1.04540 | 1.46711 |
| 8 | 3.18561 | 1.00000 | 1.39560 | 3.18561 |
| 32 | 14.35017 | | | 14.35017 |

(Not every size was run at every exponent of the grouped row.) This suggests, without proof:

1. C_p = K_p for every p >= p_c. In particular C_p = 1 on [p_c, p_W], and C_4 = K_4 = 1.46711.... We found no noncommuting triple beating the diagonal constant for p > 2.
2. For 1 < p < p_c the optimum is attained in size 2 with complex entries and with the threefold symmetry of Section 8. The rank-one family (12) is close to optimal but not optimal (at p = 1.3 it gives 1.12283, against 1.12330).
3. (p-1) ln(1/(p-1)) C_p -> 2/3 as p -> 1+. The real 2 x 2 family, C small and A, B two nearly parallel projections, has the same leading constant 2/3 in a heuristic expansion. Only the lower bound is proved here. A proof of an upper bound O(1/((p-1) ln(1/(p-1)))) would have to use all three pair defects together.

The constant 34 in (A1) and the order sqrt(p) of the error are not optimized.

## 10. References

1. K. M. R. Audenaert, F. Kittaneh, *Problems and Conjectures in Matrix and Operator Inequalities*, arXiv:1201.5232, Section 8.2, Problem 7.
2. K. M. R. Audenaert, *Trace inequalities for completely monotone functions and Bernstein functions*, arXiv:1109.3057, Theorem 4 and Corollary 1.
3. S. Lee, *The Hlawka-Schatten inequality: an exposition of recent progress*, arXiv:2611.30356v1, Theorems 2.1 and 2.3.
4. E. Esa, *Dimension-independent Hlawka constants for Schatten norms*, github.com/savarin/hlawka-schatten; PALOMAR-2026-09-07-000005, PALOMAR-2026-09-25-000006, PALOMAR-2026-11-29-000084.
5. M. J. Colbrook, partial result for MI-25 (2026-09-11), OpenProblemsInNLA, matrix-inequalities-and-norms/MI-25.
6. S. Golden, *Lower bounds for the Helmholtz function*, Phys. Rev. 137 (1965); C. J. Thompson, *Inequality with applications in statistical mechanics*, J. Math. Phys. 6 (1965).

## 11. Verification

`python3 -IB verify.py` uses only the standard library and refuses to run under -O or -OO. It checks

* exactly, in rational arithmetic: exponent bookkeeping, every AM-GM certificate, and the algebra of (12) in Q(om);
* in outward-rounded interval arithmetic: every numerical constant in Sections 5, 6, 7 and 8, the bracket for p_c, and samples of (A2), (B1), (C1);
* in floating point, as an audit and not as a proof: Lemmas 3, 5, 6, 7, Proposition 8 and inequality (11) on seeded random and near-extremal matrix triples.

The verifier does not replace the analytic proof in Sections 2 to 8.
