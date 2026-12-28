# Sharp direct instance optimality of the Lanczos matrix exponential

December 28, 2026. **Theorem (full direct same-space heat action).** Let A be any finite real symmetric or complex Hermitian matrix, b nonzero, t>=0, and let L_m=Q_m exp(-t T_m) Q_m* b be the ordinary exact-arithmetic m-dimensional Lanczos approximation (T_m=Q_m* A Q_m). Define the worst-case ratio C_m(B) over all A,b,t of spectral width t(lambda_max-lambda_min)<=B, with denominator the best Euclidean approximation to exp(-t A)b from the SAME Krylov space K_m. Take ratio 1 when that space is invariant. For m>=1, put

    mu_m(B) = int_0^1 u(1-u)^(m-1)exp(Bu)du / int_0^1 (1-u)^(m-1)exp(Bu)du,
    X=B mu_m(B).

Then with absolute numerical constants, simultaneously for every m,B>=0,

    1 + c X²/(1+X) <= C_m(B)² <= 1 + 2 X²/(1+X),                 (1)
    C_m(B) <= sqrt(1+X) <= sqrt(1+B).

One can take c=1/4096. The lower is already a supremum on **real diagonal matrices of size m+1**. Thus this is a full sharp uniform order for the actual excess-squared error ratio, including its limit 1, all joint spectral widths and iteration counts, no shift/condition-number dependence, no earlier-time maximum, no lost Krylov iterations, and no replacement of the actual Lanczos output. Zero width/time is exact. In particular for B>=2m, X lies between B/2 and B, so the sharp worst-case factor is order sqrt(B). For B<=m/2, X is order B/m (uniform constants), so the ratio is 1+Theta((B/m)^2). The explicit single scalar integral describes the full transition without splitting regimes.

**Direct priority gate December 28 2026.** Amsel–Chen–Greenbaum–Cameron Musco–Christopher Musco, [NeurIPS 2024](https://proceedings.neurips.cc/paper_files/paper/2024/file/fcc3dc27672a12510babe448d665e152-Paper-Conference.pdf), Appendix B.1 reproduces the weaker [Druskin–Greenbaum–Knizhnerman 1998](https://doi.org/10.1137/S1064827596303661) Eq.45 for the exponential: an earlier-time maximum, fewer degrees in the reference polynomial, and a quadratic spectral-time prefactor. The 2024 paper explicitly repeats the question of removing the earlier-time maximum; [Musco's direct near-optimality slides](https://www.chrismusco.com/talks/lanczos_optimality.pdf), pp.72–73, explicitly ask for a direct instance-optimality bound for the exponential. [Schweitzer 2503.04427](https://arxiv.org/abs/2503.04427) and [Chen–Persson 2608.07160v1](https://arxiv.org/pdf/2608.07160v1) give genuine same-space near-optimality for Stieltjes and related (f/z Stieltjes) families, the latter with optimal condition-number factors (Theorems 1/2/5). The exponential is not in those families. We explicitly credit their orthogonality/error-function idea and weighted projection inequality, as well as classical Hermite–Genocchi divided differences and Gaussian orthogonal polynomials. New here: decompose actual spectral measures with the Ritz polynomial fixed, use exact reciprocal barycentric residual laws on each extreme bank, then solve the sharp exponential crossover. Nonnegativity, monotone convergence, or uniform polynomial-error results are not instance optimality. Direct arXiv, GitHub, 2025–26 searches before and after the argument did not find an equal-scope direct bound. A bounded novelty gate, not exhaustive precedence guarantee. No roundoff model or MM exponent claim.

## 1. Reduce *every actual* instance to m+1 spectral atoms with the same Ritz polynomial

Affine shift/scale replaces tA by a Hermitian matrix with spectrum in [0,B] and f(x)=e^(-x); a scalar factor cancels in the ratio. Normalize b and let w_i>0 be its spectral weights on distinct x_i. If there are <=m such labels, the Krylov method is exact. Otherwise the monic degree-m polynomial pi(x)=det(xI-T_m) has simple roots theta_j, and is orthogonal to degrees <m under w. Ordinary Lanczos returns q(A)b for the degree <m polynomial q interpolating f on theta_j. The squared numerator and denominator are, respectively,

    N(w)=sum w_i |f(x_i)-q(x_i)|²,
    E(w)=min_(deg p<m) sum w_i |f(x_i)-p(x_i)|².

Keep the actual x_i and pi fixed and consider the compact polytope of all nonnegative w' satisfying sum w'=1 and sum w'_i pi(x_i)x_i^j=0 for j=0,...,m-1. Every extreme point has support <=m+1 by the elementary rank/nullspace perturbation test. If its support contains a zero of pi, that individual atom is feasible and must be its entire support by extremality. Such atoms have N=E=0. Otherwise the Vandermonde system forces exactly m+1 nonzero support nodes: a nonzero annihilating vector requires at least m+1 distinct nodes. On that bank pi is still the actual Ritz polynomial, by unique monic orthogonality, and q the same Lanczos interpolant. Finally N is linear in weights and E is concave (minimum of linear forms). Thus ANY uniform bound N<=C² E on these extreme m+1-point banks transfers to every original spectral measure with precisely the SAME m, q and error norm. This is not a reduction of the best polynomial to a different degree; the original minimum is at least the weighted sum of the separate minima.

For a bank x_0<...<x_m write P(z)=prod_i(z-x_i). Orthogonality gives w_i pi(x_i)=a/P'(x_i), since this is the one-dimensional nullspace of the Vandermonde row matrix (Lagrange interpolation of x^j for j<m). The normalized residual masses are

    r_i = w_i pi(x_i)^2 / sum_j w_j pi(x_j)^2 = pi(x_i)/P'(x_i)>0,
    sum_i r_i=1.                                                 (2)

The equality follows because sum pi(x_i)/P'(x_i)=1 by the leading coefficient identity. Strict positivity gives sign alternation, hence theta_j strictly interlace x_{j-1}<theta_j<x_j for j=1..m. Conversely ANY strictly positive probability r fixes the monic polynomial pi=sum_i r_i P(z)/(z-x_i), with those interlacing roots, and w_i proportional to r_i/pi(x_i)^2 gives true orthogonality. These weights are physically realized by a real b_i=sqrt(w_i) on D=diag(x_i); no freedom to choose a Ritz polynomial separately from the input.

Let D(y_0,...,y_m)=(-1)^m f[y_0,...,y_m] be the positive sign-adjusted divided difference of the exponential. Repeated nodes use continuity. Hermite–Genocchi gives

    D(y_0,...,y_m) = (1/m!) E exp(-sum_j V_j y_j),                 (3)

with V uniform on the m-dimensional probability simplex (Dirichlet all ones). In particular D is separately decreasing. Set s(x)=D(x,theta_1,...,theta_m)>0. Then f(x)-q(x)=(-1)^m pi(x)s(x). In the m+1-dimensional bank the orthogonal complement of polynomials of degree<m is the single line pi. Hence the exact ratio and denominator identity are

    N/E = (sum_i r_i s(x_i)^2)/(sum_i r_i s(x_i))²,
    sum_i r_i s(x_i)=D(x_0,...,x_m).                              (4)

The second follows from (2) and the top divided difference of f-q, since q has degree<m. This also handles actual complex A,b through their nonnegative scalar spectral weights.

## 2. Two sharp upper mechanisms: interlacing and small-width tilt

Write x_0=0 after an extra shift, and H=x_m<=B. From interlacing and separate monotonicity of D,

    max_i s(x_i)/D(x_0,...,x_m)
       <= D(0,0,x_1,...,x_(m-1))/D(0,H,x_1,...,x_(m-1)).          (5)

For m=1 this is H/(1-e^-H). For m>=2 group the first two simplex coordinates into T, condition on T and the normalized remaining Dirichlet bank. Their two relative masses are uniform on the unit interval. The numerator conditional exponential factor from these two is 1; the denominator's is (1-e^(-HT))/(HT). Thus the ratio in (5) is an average of the increasing function HT/(1-e^(-HT)) under the denominator probability. Compared with replacing all the intermediate x_j by H, the density is multiplied by

    W(T)=E exp((1-T) sum_j (H-x_j) U_j),

where U is the conditional remaining simplex, independent of T. This W is nonincreasing in T. The covariance of an increasing and a decreasing function of a scalar is nonpositive (two independent copies), so the ratio is maximized when all intermediate x_j=H.

For the resulting confluent pair of banks, the denominator simplex weight on the unique zero node is Beta(1,m) tilted by exp(Hu); the numerator's total weight on two zero nodes is Beta(2,m-1) tilted by exp(Hu). Their ratio of normalizers is (m-1) E_H[u/(1-u)]=1+H mu_m(H), by integrating the derivative of u(1-u)^(m-1)exp(Hu) at the endpoints. For m=1 the direct integral H/(1-e^-H) equals the same expression. mu_m is increasing in H (its derivative equals its tilted variance). Consequently (5) is <=1+X. Since E_r s²<=max(s) E_r s, (4) gives the promised strongest simple bound N/E<=1+X.

A second bound is essential when the excess tends to zero. On [0,B], for any fixed theta_j in that interval, the ratio s(0)/s(B) is E[e^(Bu)] with respect to the simplex marginal of the first coordinate in the denominator s(B). Relative to ordinary Beta(1,m), this marginal has decreasing density factor E exp((1-u) sum(B-theta_j)V_j) (remaining simplex normalized). Thus s(0)/s(B)<=R_m(B), where R_m(B)=m int_0^1 (1-u)^(m-1)e^(Bu)du, and log R_m(B)=int_0^B mu_m(v)dv<=X. Kantorovich's elementary scalar bound E s²/(E s)² <=(M+l)^2/(4Ml) for l<=s<=M follows by averaging (M-s)(s-l)>=0 and minimizing the resulting one-variable ratio. So N/E-1<=sinh²(X/2). For X<=1 this is <=X²/2, and for X>=1 use the previous excess<=X. Both imply the upper in (1). By Section 1 the argument transfers to the full arbitrary original bank.

The two stated regimes: un-tilted mean 1/(m+1) is a lower bound for mu. If B>=2m, v=1-u has a gamma(m,rate B) density conditioned on v<=1, hence its mean is at most m/B. If B<=m/2 and m>=4, use (1-u)^(m-1)<=exp(-(m-1)u) and denominator >=1/m; the numerator integral <=(m-1-B)^-2<=16/m². The finite m<4 cases follow from mu<=1. Thus X is order B/m. The ratios in these regimes follow directly from (1), with the exact scalar formula for all intermediate B/m.

## 3. Sharp lower at every width and iteration count, on actual real diagonal banks

Fix B>0 and m. Let x_0=0, x_1<...<x_m=B all tending to B (m=1 simply 0,B). Choose r_0=alpha in (0,1), and the other r_i arbitrary fixed positive of sum 1-alpha. Use the converse construction in Section 1, so that the actual true weights w give pi and theta as claimed. In the limit

    pi(z) -> (z-B)^(m-1)(z-alpha B),
    theta -> alpha B, B,...,B.

This follows from the literal polynomial sum and continuity of roots. At every finite stage the spectral diameter is EXACTLY B and the m-dimensional Krylov space is noninvariant. Formula (3) is continuous at coincident nodes, so (4) has a literal positive finite limit. Write D0=D(0,B,...,B), c=alpha B. The limit of s(B)/D0 is

    D(c,B,...,B)/D0 = E_B exp(-alpha B U),

where U has the tilted Beta(1,m) law defining mu. Using the exact mean identity (4), the limiting squared ratio satisfies

    N/E - 1 = ((1-alpha)/alpha) [1-E_B exp(-alpha B U)]².         (6)

Indeed for the two distinct limiting values a=s(0)/D0 and b=s(B)/D0, alpha a+(1-alpha)b=1, and their variance is ((1-alpha)/alpha)(1-b)^2. This limit is a lower bound on the actual finite-input supremum, not an assertion that the singular limiting bank is itself a hard Krylov instance.

For completeness the tilted law has log-concave density on [0,1]. Its survival S(t)=Pr(U>=t) has increasing hazard because S(t)/density(t) is the integral of density(t+v)/density(t), which decreases in t by log-concavity (extend density by zero outside support). Hence log S concave, S(0)=1, and S(t+s)<=S(t)S(s). Integration on the positive quadrant gives E U²/2<=mu². Paley–Zygmund or direct Cauchy–Schwarz gives Pr(U>=mu/2)>=1/8. Choose alpha=min(1/2,1/X), so alpha X<=1 and alpha>=1/(2+X). Then

    1-E_B exp(-alpha B U) >= (1/8)(1-e^(-alpha X/2)) >= alpha X/32.

By (6) the excess is >=alpha(1-alpha)X²/1024 >=X²/[4096(1+X)]. This is the lower in (1), uniformly all m and B. It proves that neither the sqrt-width loss at small m/width nor the much better large-m crossover can be improved in order, even by analyzing ordinary Lanczos on real diagonal inputs. The comparison is to the BEST polynomial at the true spectral measure, with the original start and exactly the same space.

## Exact support and limitations

The exact verifier uses rational actual monic orthogonal polynomials and diagonal spectral banks (including physical rational weights and square-root starts conceptually), checks barycentric and divided-difference identities with exact polynomial test functions, actual moment-polytope splitting and orthogonality, exact confluent exponential-series integrals and rational Taylor enclosures for the tilted Beta means and ratio formula. The theorem rests on the integral/probability analysis, not a floating numerical curve. No real-rounding, adaptive-query, inverse CG, or arbitrary other function claim.
