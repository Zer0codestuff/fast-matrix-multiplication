# Harmonic extension need not preserve operator Lipschitzness: an explicit matrix-stability barrier

28 December 2026. **Theorem.** There is an explicit real nonnegative C^1 function f on the unit circle, operator Lipschitz with an absolute constant for all unitary matrices (indeed all unitary Hilbert-space operators), whose continuous harmonic extension H to the closed disk is NOT EVEN SCALAR Lipschitz. For every sufficiently small delta>0,
    H(1−delta)−H(1) >= c delta log(1/delta)/[log(2+log(1/delta))]^2.
In particular H is not operator Lipschitz on the closed disk. This answers negatively the directly stated Aleksandrov–Peller 2016 open question immediately following Theorem 3.9.8 in their English survey [arXiv:1611.01593v1, p.71](https://arxiv.org/pdf/1611.01593v1). Their analogous upper-half-plane question is also answered negatively by the same periodic boundary function composed with exp(i z).

**Finite, exact matrix-function barrier.** For each N>=4 the proof gives a real trigonometric polynomial p_N of Laurent degree 2N with rational coefficients, sup norm bounded and unitary operator Lipschitz norm O(log(2+log N)), but its harmonic polynomial extension P_N obeys
    |P_N(1−delta)−P_N(1)| >= c delta log N,   0<delta<=1/(2N).
This is an unbounded separation of perturbation constants even on scalar normal inputs, not merely a failure of a particular algorithm. It is also directly a noisy matvec stability obstruction: two scalar normal inputs differing by delta have an identical admissible midpoint oracle for both forward and adjoint, forcing error >=c delta log N, whereas the boundary unitary function has modulus <=C delta log(2+log N). The boundary operator-norm bound itself establishes the contrast; no algorithmic result is needed to prove the counterexample. In the infinite case the normal-disk loss relative to unitary perturbation is at least log(1/delta)/[log(2+log(1/delta))]^2. No claim for arbitrary extension instead of harmonic extension, actual RNE stability, ordinary MM complexity, or hardware performance.

**Direct priority gate Dec28 2026.** The problem wording was checked at the original 2016 survey, p.71 after Thm 3.9.8; the question is precisely whether continuous harmonic f on the closed disk with f|T in OL(T) is in OL(D), not whether an analytic extension preserves OL (their positive theorem). The essential known absolute-value estimate is [Aleksandrov–Peller, Estimates of operator moduli of continuity, arXiv:1104.3553v1](https://arxiv.org/pdf/1104.3553v1), Theorems 4.7–4.9, explicitly bounding the Schur kernel (x−y)/(x+y) on spectral-gap positive intervals by O(log(2+log(b/a))); we reproduce a short cutoff Fourier upper to make the construction self-contained. Their logarithmic-logarithmic absolute-value result and classical operator Bernstein/Fejér facts are not new claims. The current [Peller, Besov spaces in operator theory, 2024](https://www.mathnet.ru/links/891999d18805c4b4a84f4d7cf4343f0a/rm10140_eng.pdf), and 2025–26 direct Peller/Aleksandrov papers e.g. [2505.03687](https://arxiv.org/abs/2505.03687), [2611.01149](https://arxiv.org/abs/2611.01149) treat perturbation/trace calculus rather than a solution of this harmonic-extension question. The recent Dec27 [Turturean Hexagon 2612.09000](https://hexagonmath.org/pdf/2612.09000) sharp arbitrary-modulus and polynomial operator Bernstein lower is a different question. Direct arXiv, GitHub/OpenAI math overview, Hexagon/aiXiv and primary literature 2025–26 searches before and after the proof did not locate an equal-scope answer. Bounded gate, not exhaustive precedence guarantee. Novel mechanism: use the strict loglog vs log gap for a smoothed absolute-value cusp, preserve it in rational nonnegative Fejér polynomials, then sum a sparse sequence to obtain the explicit fixed f (rather than only growing family counterexamples).

## 1. The known gap estimate and its direct consequence for a smoothed cusp

For positive spectral labels x,y in [epsilon,2], the cross-sign divided difference of absolute value is (x−y)/(x+y)=tanh((log x−log y)/2) up to sign. This has Schur multiplier norm <=C log(2+log(2/epsilon)) by the credited Theorem 4.7.

Here is also a short direct proof: set L=max(1,log(2/epsilon)) and choose a fixed smooth real cutoff chi equal to 1 on [-1,1] and vanishing outside [-2,2]. Let g_L(t)=tanh(t/2) chi(t/L). Then ||g_L||_1<=C L, ||g_L'||_1<=C, ||g_L''||_1<=C. The derivative estimates follow by the product rule from integrability of tanh's first and second derivatives, |tanh|<=1, and scaling norms of the fixed cutoff derivatives. Fourier transform convention ghat(xi)=integral g(t)e^(-i xi t)dt; integration by parts gives
    |ghat_L(xi)|<=C min(L,1/|xi|,1/|xi|²).
Integrating on |xi|<=1/L, 1/L..1, >1 proves ||ghat_L||_1<=C log(2+L). The kernel factorization is the exact Fourier integral
    g_L(log x−log y)=(1/2pi) integral ghat_L(xi) x^(i xi) y^(-i xi) dxi.
Both factors are phases of modulus one, so multiplying an operator kernel by this kernel has norm at most ||ghat_L||_1/(2pi); equivalently on physical positive matrices this is an integral of left/right unitary products with no dimension factor. This also proves the same bound on arbitrary Hilbert spaces, by functional calculus or complete scalar Schur factorization.

If S,T are self-adjoint with spectra contained in [-2,-epsilon] U [epsilon,2], their absolute-value difference can be written in the two spectral bases as the divided-difference kernel applied to S−T. Same-sign blocks have constant +/-1; the cross-sign blocks have the preceding estimate. Splitting into four blocks and using the triangle inequality gives
    || |S|−|T| || <= C log(2+log(2/epsilon)) ||S−T||.            (1)
For arbitrary Hilbert-space operators approximate by finite-spectrum step functions in norm preserving the gap (spectral projectors need not have finite rank; Fourier phase products or complete Schur norm give the same estimate), then pass to continuous functional calculus limits. Thus (1) is not limited to finite matrices.

For a real self-adjoint contraction X define the literal Hermitian matrix/operator
    J_e(X)=[[X,epsilon I],[epsilon I,−X]].
It satisfies J_e(X)^2=diag(X²+epsilon² I,X²+epsilon² I). Thus |J_e(X)|=diag(sqrt(X²+epsilon² I),sqrt(X²+epsilon² I)), its spectral magnitudes lie in [epsilon,sqrt(2)] for epsilon<=1, and ||J_e(X)−J_e(Y)||=||X−Y||. Equation (1) now proves for
    h_e(x)=sqrt(x²+epsilon²)−epsilon,  x in [-1,1],
the operator Lipschitz norm on the interval <=C log(2+log(2/epsilon)). This use of block square roots is an analytic identity defining the scalar function, not an algorithmic matrix inverse/root. Clearly 0<=|x|−h_e(x)<=epsilon and |h_e'(x)|<=1.

For true unitaries U,V, Im(U)=(U−U*)/(2i) is self-adjoint contractive, with ||Im(U)−Im(V)||<=||U−V||. Consequently the circular function
    f_e(e^(i theta))=h_e(sin theta)
obeys
    ||f_e||_OL(T) <= C log(2+log(2/epsilon)),  ||f_e−|sin theta|||_inf<=epsilon.   (2)
In particular it is an actual smooth operator-Lipschitz approximation of the elementary scalar cusp on the circle, not an assumption that all scalar smoothings preserve operator norms.

## 2. Rational nonnegative finite Laurent polynomials preserve the strict gap

Set
    alpha_(k,N)=(1−k/(N+1))/(4k²−1),  1<=k<=N,
    p_N(e^(i theta))=sum_{k=1}^N alpha_(k,N)(1−cos(2k theta)).
All coefficients alpha are rational positive, p_N(1)=0, p_N>=0, and sup norm <=2 sum 1/(4k²−1)<=1 by telescoping 1/(4k²−1)=(1/2)(1/(2k−1)−1/(2k+1)).

Classical exact Fourier expansion |sin theta|=2/pi−(4/pi) sum_{k>=1} cos(2k theta)/(4k²−1) follows by elementary integration on [0,pi] (absolutely convergent). Use the positive normalized Fejér kernel of order N+1 at the doubled angle 2t, integrated on the full circle (probability kernel despite doubling). Its Fourier multiplier is 1−|k|/(N+1) on exponents 2k for |k|<=N, zero otherwise. Call convolution S_N. Thus
    p_N=(pi/4)( S_N |sin| − (S_N |sin|)(1) ).
For any operator Lipschitz circle function g, ||S_N g||_OL <=||g||_OL, by integrating the operator inequality for the simultaneous unitary rotations e^(it)U,e^(it)V with the same positive probability kernel. The scalar Lipschitz bound in angular distance similarly is not increased.

Take epsilon=1/N. By (2), S_N f_e has OL seminorm <=C log(2+log(2N)). The difference t_N=S_N(|sin|−f_e) is literal Laurent polynomial of degree at most 2N and sup norm <=1/N. Classical operator Bernstein inequality on circle (direct 1611.01593 §1.4) gives ||t_N||_OL<=C (2N)||t_N||_inf<=2C. One can also derive it: for any unitary U,V write V=e^(iK)U with K self-adjoint, ||K||<= (pi/2)||U−V||. Scalar pairings of t_N(e^(i s K)U) are entire of exponential type <=2N||K||, bounded on real s by the unitary spectral theorem. Classical Bernstein gives Lipschitz along this path at most 2N||K|| ||t_N||_inf. Integration from 0 to1 proves the inequality, with the same bound for arbitrary Hilbert spaces. Positive convolution and subtraction of constant now show
    ||p_N||_OL(T) <= C log(2+log N).                            (3)
Also every p_N has scalar angular derivative bounded by pi/4, since |sin| is 1-Lipschitz and S_N is positive. Each is a smooth polynomial. These two bounds and positivity are the only boundary properties used in the infinite construction.

The harmonic extension is exactly the real polynomial in z,zbar
    P_N(r e^(i theta))=sum alpha_(k,N) (1−r^(2k) cos(2k theta)).
It has rational coefficients in z,zbar. It is nonnegative everywhere (each term), P_N(1)=0. For delta in (0,1), take r=1−delta. For all 1<=k<=min(floor(N/2),floor(1/(2delta))),
    alpha_(k,N)>=1/(8k²),
    1−(1−delta)^(2k)>=1−e^(−2k delta)>=k delta
(the latter for 0<=2k delta<=1, using 1−e^-s>=s/2).
Thus
    P_N(1−delta)>= (delta/8) sum_{k=1}^{min(floor(N/2),floor(1/(2delta)))} 1/k.   (4)
When delta<=1/(2N), the harmonic sum >=c log N. This is the stated strict rational finite polynomial amplification. In particular ||P_N||_OL(D), even scalar Lipschitz norm, is >=c log N by letting delta decrease; the *unitary* OL bound is only loglog N. No claim that boundary OL lower attains exactly the upper in (3) is needed.

## 3. A single explicit C^1 counterexample, with all-small-scale separation

Take N_j=2^(2^j), j=1,2,..., and
    f(e^(i theta))=sum_{j>=1} j^-3 p_(N_j)(e^(i theta)).
This defines a uniform convergent continuous nonnegative boundary function, since sup p_N<=1. All p_N vanish at 1. The derivative series converges uniformly by the uniform bound pi/4, so f is genuinely C^1 in theta (and f'(0)=0 since each polynomial has that derivative at its zero). By (3),
    sum_j j^-3 ||p_(N_j)||_OL <= C sum_j (1+j)/j³ < infinity.
For any true unitary U,V, the continuous functional calculus and absolute convergence of the operator estimates prove the actual OL inequality for f, with absolute constant independent of all dimension. In particular no appeal to closed-graph theorem needed.

Its harmonic extension H=sum_j j^-3 P_(N_j) is uniform on the closed disk (sup P_N<=1) and harmonic inside (uniform local limit of harmonic polynomials), with boundary f. For 0<delta sufficiently small, let J>=1 be the first index with N_J>=1/delta. Then J<=C log(2+log(1/delta)). For every j>=J, in (4) the summation cap is at least floor(1/(2delta))−1, so that P_(N_j)(1−delta)>=c delta log(1/delta). Every other term is nonnegative. Hence
    H(1−delta)−H(1) >= c delta log(1/delta) sum_{j>=J} j^-3
                     >= c delta log(1/delta)/J².
Here sum tail>=integral_J^infty x^-3 dx=1/(2J²). The ratio by delta diverges. The difference is attained already for scalar matrices [1] and [1−delta], so H fails the scalar Lipschitz prerequisite of OL(D) (or on its open interior alone: a uniform Lipschitz inequality there would extend to the boundary by continuity). This answers the named question for real-valued nonnegative C^1 boundary data and for normal-matrix operator Lipschitzness in precisely the stated sense.

For the analogous half-plane, take F(t)=f(e^(it)) on R. For any self-adjoint X,Y of bounded difference, ||e^(iX)−e^(iY)||<=||X−Y|| by the standard Duhamel estimate (strong functional calculus version for unbounded self-adjoint; bounded cases also follow directly). Therefore F is OL(R). Its bounded continuous harmonic extension to the upper half-plane is H(e^(i z)), composition of H with the analytic map exp(i z); equivalently the usual Poisson extension of the periodic continuous F. At z=i y, y>0, replace delta by 1−e^-y, comparable to y for y→0. The very same lower bound rules out scalar Lipschitzness near 0. No claim on more general boundary extensions.

## 4. Exact noisy matrix calculus obstruction and reproduction

For each finite p_N the polynomial normal action P_N(A) with A normal contraction uses the displayed harmonic polynomial in A,A*. Even for scalar A=1 and A=1−delta, actual oracle responses to forward/adjoint queries can both be the same midpoint; their relative errors are <=delta times the input norm. By (4), no algorithm (even arbitrary randomized, unlimited queries) can guarantee error below c delta log N simultaneously on the two inputs at success>1/2. For the boundary unitary problem Omega_p_N(delta)<=C delta log(2+log N); the operator modulus itself establishes the conditioning separation. In the infinite case the analogous scalar lower is the all-small-scale divergent ratio in §3. Hence the sharp analytic extension result for operator Lipschitz f cannot be imported to harmonic functional calculus of normal matrices: there is a real information-theoretic conditioning obstruction, not only lack of a stable algorithm.

The finite exact fixture reproduces rational Fejér coefficients/telescoping bounds, actual Gaussian-rational normal spectral test matrices and their scalar/matrix perturbation, positive finite lower cells, and the physical Hermitian block-square identity. It checks rigorous lower coefficient bounds rather than estimating the infinite series from numerical plotting; the explicit series and operator-norm estimates above are the proof. Neither the known gap estimate nor its Fourier proof is claimed to be a new theorem.
