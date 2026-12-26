# The sharp factor-two boundary-depth frontier for complete spectral labels of arbitrary diagonalizable matrices

26 December 2026. **Exact replay accompanies the proof.** This substantial generalization of the radial exterior-pole result [f98ad5f6...59d5](../radial-inverse-accuracy/README.md) is scale AND translation invariant. Let A be arbitrary diagonalizable complex n-by-n with eigenbasis condition <=K. Let Lambda be its finite set of distinct eigenvalues, D=diam(Lambda) and C=conv(Lambda). Define depth of lambda in Lambda as its distance to the boundary of C in the plane (zero if C has empty interior). Neither C, D nor a center is supplied. Under exact one-sided matvec access, FIXED 0<=c<2, 0<epsilon<1/32, 0<delta<1/4 there is a randomized algorithm using

    O_c(min(n, epsilon^-1 log(nK/delta)))                                 (T)

queries which reports a finite set S: every eigenvalue of depth <=c epsilon D has a report within epsilon D; every report is within epsilon D of at least one actual eigenvalue. If D=0 the scalar label is recovered exactly. This is full-spectrum SOUNDNESS, not two-sided Hausdorff comparison to the exact truncated set without boundary tolerance. In particular every exposed or unexposed boundary label is recovered, not merely one maximizer of each support direction, and ALL labels of diagonalizable matrices whose spectra lie on the boundary of their own convex hull are obtained at this rate even when the eigenbasis is nonorthogonal. This applies to arbitrary shifted/scaled curved or flat convex shapes, not just a circular outer band. There is no supplied geometric oracle. For every fixed c>=2, the new half-rotated antipodal hard distribution in §5 proves Omega(min(n^(1/3), gamma epsilon sqrt(n))) even with original eigenbasis condition <=(1+gamma)^2 for arbitrary fixed gamma>0 and original D exactly 2. Thus the sharp factor-two boundary depth includes equality. The result is a query theorem, no bit-time/offline-work claim.

**Prior gate:** Amsel workshop 2602.05394v3 §3.5 Problem3.9 (stronger all-near-largest-label variant), Townsend KE-03 (one label), Musco–Musco–Shah 2605.31430v1 §2.5/§3 (normal density polyanalytic moments), Chen–Epperly–Mahoney–Meyer–Urschel *A new angle on matrix–vector complexity* Nov27 2026 https://math.mit.edu/~urschel/preprints/angle.pdf Theorems1.3,1.9 and §1.6 (polar-rectangle filters / isolated eigenvector approximation), and *Robust bounds for Krylov methods revisited*, Numerical Algorithms 2026 https://link.springer.com/article/10.1007/s10543-026-01112-0 (geometric/polynomial bounds for Krylov methods). Fresh current arXiv/GitHub/2025–26 direct search for complete near-convex-hull-boundary spectral support learning found no same scope; ordinary Arnoldi, support extrema and numerical-range approximation are not all-label completeness with full soundness. The new ingredients are simultaneous unknown-center spectral-radius estimation, support-function estimation from the SAME analytic power bank, and a cap filter whose final pole need only be outside a certified supporting HALFPLANE (not an enclosing disk). The lower extends [e9a4f9b2...5e41](../nonnormal-lower/README.md) and 50b5aa79...8137c by using an antipodal even-node set with identical diameter in both experiments. No dependency on a new unrefereed filter-degree result.

## 1. Uniform center and scale from a single Gaussian bank

Choose a standard complex Gaussian g. Normalize a conceptual eigenbasis V with ||V||=1, ||V^-1||<=K. As in f98ad5... §2, with probability >=1-delta/2 simultaneously

    min_i |(V^-1 g)_i| >= sqrt(a), a=delta/(4n);
    ||g|| <= sqrt(b), b=4n/delta.

This one event suffices for ALL tests, including any adaptively chosen scalar center, scale and direction. The row norms of V^-1 are >=1; no independence of eigen-coefficients required. Compute Ag once. Take mu0=g*Ag/(g*g); if Ag=mu0 g then A=mu0 I on the event because all eigen-coefficients are nonzero. Return the exact singleton. (The zero Gaussian event has probability zero.) Otherwise D>0 on the event and set B=A-mu0 I. For any actual original eigenvalue lambda_ref, ||A-lambda_ref I||<=K D, so |mu0-lambda_ref|<=K D; the spectral radius of B is <=(K+1)D. This is merely an optional helpful coarse bound, not a K factor in the final query complexity.

Take m=O(log(nK/delta)) large enough. Given the powers B^j g for 0<=j<=m, for EVERY scalar xi one can compute

    l(xi)=(||(B-xi I)^m g||/||g||)^(1/m)

by a literal binomial combination. For R(xi)=max_(lambda in sigma(B))|lambda-xi|, simultaneously

    R(xi)/(1+1/100) <= l(xi) <= (1+1/100) R(xi).                  (1)

Indeed the lower ratio before taking mth roots is sqrt(a)/(K sqrt(b)), the upper K. Since both are uniform in xi, arbitrary many offline tests cost no more matvecs. The non-scalar case has l>0 at all centers. Let Rstar=min_xi R(xi) be the actual minimum enclosing radius (not yet known); D/2<=Rstar<=D. A minimum enclosing center lies in the spectral convex hull, because orthogonal projection of any point onto that hull cannot increase its distances to the labels. Hence it lies within R(0)<=1.01 l(0) of zero.

Use nested finite dyadic square grids in [-2l(0),2l(0)]² with maximum coordinate mesh h tending to zero. There is always a grid point at distance <=h from a minimum enclosing center. Let L_h be the least l(xi) on the grid, and xi_h an attained grid minimizer. Stop when h<=L_h/16. This occurs after finitely many levels because L_h>=Rstar/1.01>0. Now

    L_h <= 1.01 (Rstar+h) <= 1.01 (Rstar+L_h/16).

Thus R(xi_h)<=1.01 L_h and s=2 L_h satisfies R(xi_h)<=s<=3D. Set H=(B-xi_h I)/s, actual labels in unit disk; Delta=D/s then lies in [1/3,2]. Centers, powers, norms and roots in (1) can be held as exact scalar expressions in the free offline model, or guarded rational comparisons with slightly tightened slack. No requirement to evaluate exponentially many matrices: only the initial m powers, and every later shifted/scaled polynomial is again a scalar combination of the ORIGINAL B-power bank. This is why there is no factor K, numeric translation size or conditioning of a centering procedure in (T).

## 2. Support-function acquisition for the UNKNOWN actual spectral hull

Let normalized labels be lambda (|lambda|<=1), h(u)=max_lambda Re(conj(u) lambda) for unit direction u. The support function has Lipschitz constant1 in u. Choose rational c1 with c<c1<2, beta a sufficiently small positive rational depending only on c,c1, say beta< (c1-c)/256 and beta<1/256. Let T0=O_c(epsilon^-1 log(nK/delta)). Conceptually

    sqrt(a)/K * exp(T0 h(u))
       <= ||exp(T0 conj(u) H)g||
       <= K sqrt(b) * exp(T0 h(u)).                               (2)

This holds for all unit u simultaneously on the event. Use the actual truncated scalar exponential Taylor polynomial in T0 conj(u) H. The scalar tail on |lambda|<=1 after degree J-1 is <=2^-J exp(2T0), by multiplying each omitted coefficient by 2^j. Choose J=O(T0+log(nK/delta)) such that K sqrt(b) times this is <= (sqrt(a)/(8K)) exp(-T0), a uniform fraction of the lower vector bound in (2). Thus the computed vector is nonzero and its log norm divided by T0 differs from h(u) by <= beta epsilon/2, for sufficiently large constant in T0. A further guarded scalar approximation (e.g. comparing against rational approximations to exp of trial real values via exact Taylor remainder, bisecting bounded interval) yields a rational estimate hat h(u) with error <= beta epsilon. Put h±(u)=hat h(u)±beta epsilon; these are valid lower/upper support values and differ from the true h by <=2beta epsilon. The entire direction search uses the SAME bank, now extended up to J; no per-direction matvecs. Unbounded offline arithmetic permits conservative numerical comparisons with arbitrary slack, not presumed finite-bit speed. Both (1) and (2) hold on the same initial probability event.

Take a finite symmetric grid of rational unit directions with Euclidean spacing <=beta epsilon. Such a dense finite grid follows from rational unit-circle parametrization and its negative. The diameter of a finite planar set is its maximum width max_u (h(u)+h(-u)): by maximization jointly over u and both labels. Thus

    Delta_lo = max_grid (h-(u)+h-(-u))
    satisfies  Delta-6beta epsilon <= Delta_lo <= Delta.

As Delta>=1/3 and epsilon<1/32 this is strictly positive, at least1/4. Set e=epsilon Delta_lo; then e>=epsilon/4, e<=2epsilon, and e s<=epsilon D. The normalized depth of each desired label is <=c epsilon Delta, and there is a unit u with h(u)-Re(conj(u)lambda) equal to that depth. Proof: for lambda inside C the largest disk centered there and contained in C has radius min_u(h(u)-Re(conj(u)lambda)) by the supporting halfplane representation of compact convex sets; for C with empty interior both quantities are zero. The radial case is a special geometry, but no radial enclosure is now required beyond the coarse unit disk.

## 3. Uniform filter for a report cap meeting a supporting halfplane

For any test point |w|<=1 and any unit direction u retained by the test

    h+(u)-Re(conj(u)w) <= c1 e,                                  (3)

all true labels lie in the halfplane Re(conj(u)(lambda-w))<=c1 e. Put t=c1/2, eta=(1-t)/2, z0=w+t e u, and let F_w,u be the part of the unit disk in that halfplane and at distance >=e from z0. Move the pole w to p=w+B0 u with B0=(t+1-eta)e. The whole segment is at distance >=eta e from F_w,u, by the cap argument of f98ad5... §1. Since c1=2t, the final pole is outside the SUPPORTING HALFPLANE by at least B0-c1e=eta e. It need NOT be outside the unit disk.

Set rho=eta e/2. The constant-number pole shifts from f98ad5... §1, with error budget rho zeta/8 instead of rho zeta/4, apply verbatim because their only geometry was distance >=eta e from the far set. In particular we obtain

    P_M(lambda)=sum_(m=1..D0) C_m (r_M/(lambda-p))^m,
    sum |C_m|<=1, D0=O_c(log(1/(rho zeta))),
    sup_F |P_M(lambda)-rho/(lambda-w)|<=rho zeta/8,

r_M=rho+B0=O_c(e). There are a fixed number of shifts depending only on c1; the coefficient absolute sum bound and binomial tails are literal, not a hidden analytic filter theorem.

Here is the new halfplane final approximation. Let Z=conj(u)(p-lambda)=B0-conj(u)(lambda-w); Re Z>=eta e on F_w,u. Repeated integration by parts gives, for integer m>=1,

    (r_M/(lambda-p))^m = (-r_M conj(u))^m /(m-1)!
                        * integral_0^infty x^(m-1) exp(-Z x) dx.

At truncation x=T1 the absolute tail is <= (2r_M/(eta e))^m exp(-eta e T1/2) by reserving half the exponential decay and integrating the rest. Since D0 is logarithmic, T1=O_c(e^-1 (D0+log(1/(rho zeta)))) suffices for error <=rho zeta/8 uniformly after the coefficient sum. On [0,T1], write exp(-Z x)=exp(-B0 x) exp(x conj(u)(lambda-w)). The latter has a literal Taylor polynomial in lambda-w of degree J1-1 with uniform tail <=2^-J1 exp(4 T1) on |lambda|<=1, since |lambda-w|<=2. The integral of the remaining positive envelope, including the outside r_M^m/(m-1)! factor, is <=(r_M/B0)^m (integrate to infinity). This is C_c^m. Choose J1=O(T1+D0+log(1/(rho zeta))) making the resulting polynomial approximation error <=rho zeta/8 on F_w,u.

All scalar coefficients are computable to sufficient accuracy without any matrix queries: explicitly they are finite sums of complex factors and integrals integral_0^T1 x^k exp(-B0 x) dx. The latter is k! B0^(-k-1) times [1-exp(-B0 T1) sum_(j=0..k)(B0 T1)^j/j!] by integration by parts. Rational approximation of the exponential to a sufficiently tight explicit scalar tolerance controls the total polynomial-coefficient absolute error in lambda coordinates by <=rho zeta/8. One may instead use arbitrarily fine certified rational quadrature, since no offline work bound is claimed. Thus there is an ACTUAL finite polynomial P with uniform error <=rho zeta/2 on F. Its coefficient absolute sum in lambda coordinates is bounded uniformly in w,u by C_c^D0 exp(2 T1)+rho zeta/8: the Taylor coefficient sum in these coordinates is <=sum_(j<J1) (2x)^j/j! <=exp(2T1). Define the final polynomial

    q_w,u(lambda)=1-(lambda-w)P(lambda)/rho.

It satisfies q_w,u(w)=1 exactly, sup_F |q_w,u|<=zeta (since |lambda-w|<=2), and deg O_c(e^-1 log(1/(e zeta)))=O_c(epsilon^-1 log(1/(epsilon zeta))). Its coefficient absolute sum is uniformly <=1+2(C_c^D0 exp(2T1)+rho zeta/8)/rho. The telescoping power identity for |lambda|,|w|<=1 bounds |q_w,u(lambda)-1| by this coefficient sum times the degree and |lambda-w|. This gives a uniform strictly positive rational mesh size for guaranteed modulus >=1/2 near w, for every retained candidate. No bounded coefficient size or finite-bit efficiency asserted.

## 4. Actual common bank, output selection, sharp upper

Choose the same zeta=sqrt(a)/(16 K² sqrt(b)) as in the radial theorem (a conservative rational lower bound is fine). For all possible w,u, the degree and mesh bounds in §3 are uniform; extend the ORIGINAL B-power bank until it covers the maximum of m,J and this degree. Every q_w,u(H)g and the earlier exponential polynomial is a scalar linear combination in this bank; centering/scaling introduces no additional queries per test.

Enumerate a sufficiently fine finite grid w in the unit disk (rational polar coordinates suffice), and the earlier unit direction grid. Choose w spacing <=beta epsilon, <=(1-t)e/2 (strict), and small enough for |q_w,u(lambda)|>=1/2 under §3's uniform derivative bound. Retain tests satisfying (3). For any desired label lambda, a grid direction u is within beta epsilon of a direction realizing its actual depth. The normalized support gap at w near lambda then is

    h+(u)-Re(conj(u)w) <= c epsilon Delta + 5 beta epsilon

(two from direction Lipschitz, two from support upper error, one from point grid). On the other hand
c1 e-c epsilon Delta >= epsilon[(c1-c)Delta-6c1 beta epsilon] >= (c1-c)epsilon/4
using Delta>=1/3, c1<2, epsilon<1/32 and beta<(c1-c)/256. Therefore some such test is retained. The same coefficient guard ensures |q_w,u(lambda)|>=1/2, and its report z0 is within e of that label.

Accept retained tests iff ||q_w,u(H)g||>sqrt(a)/(4K). If every true label is at distance >=e from z0, each lies in F_w,u by (3), and ||q_w,u(H)g||<=K zeta sqrt(b)=sqrt(a)/(16K), so reject. For the retained test near any desired label the norm is >=sqrt(a)/(2K), so accept. Return original coordinates mu0+xi_h+s z0. This gives soundness and coverage at e s<=epsilon D simultaneously without a union bound over the number of grid points: the SAME initial Gaussian event suffices.

Total query count O_c(epsilon^-1 log(nK/(delta epsilon))). If epsilon>=1/n, log(1/epsilon)<=log n; otherwise use n column reads, plus free offline eigensolve, compute diameter/hull, report all approximate labels. One may also choose the n-read branch whenever the declared upper bound exceeds n. Thus (T) follows. Exact real input can simulate complex queries at most a factor two. Uniform all-label support when C is a segment (all depths zero) is included even for diagonalizable nonnormal real-spectrum matrices; for a single point the exact scalar guard handles it. The radial-boundary proof f98ad5... remains useful separately because its original tolerance is epsilon times spectral radius, not diameter. Neither algorithm is claimed to approximate eigenvectors or multiplicities.

## 5. Sharp lower for actual convex-hull depth and exact diameter

Use [e9a4f9b2...5e41](../nonnormal-lower/README.md) lower with one change to the moment interpolation nodes. For maximum q queries put p=2q+2 EVEN (rather than 2q+1) and take all p roots z_j=exp(i(2j+1)pi/p) of -1. They are conjugation-closed, antipodal, none equals +1. The identities of 50b5... §1 remain exact since |k|<=2q<p: sum_j z_j^k=0 for 0<|k|<p, alpha_j=(1/p)(1+sum_(a=1..q) r^a (z_j^a+z_j^-a)), sum alpha_j z_j^b=r^b, sum alpha_j²< C/(p(1-r)), and the tensor product mixed-moment interpolation. All pair/scalar background allocation and Wishart translations are identical, L=floor(n/(2p²)), h=q+1; large scalar subtraction at any genuine z0. The complete transcript TV bound remains C(q+1)/(gamma(1-r)sqrt(n)) when n>=C'(q+1)^3. No new distributional assumption.

Take r=1-4epsilon. Both exact supports have diameter D=2 because they contain an antipodal pair and are in the unit disk. The hidden r belongs to the convex hull of its experiment trivially, and its depth is <=h(+1)-r<=1-r=4epsilon=2epsilon D. Meanwhile every background node satisfies |z_j-r|²=(1-r)²+2r(1-Re z_j)>(2epsilon D)². Thus the epsilon D neighborhood of the hidden label cannot contain any sound report for experiment0, and a valid experiment1 output with c>=2 must contain a report in that neighborhood. This distinguishes with probability>=2/3 whenever each instance is solved with that probability. As in the preceding lower, TV<1/3 rules this out for q+1 below a sufficiently small constant times min(n^(1/3), gamma epsilon sqrt(n)). Ordinary input conditioning and eigbasis conditioning bounds remain those in the original (r>=1/2). Realification retains conjugate-closed spectrum; if an odd real dimension adds one common scalar, pad -1. It is not necessarily a rotated node in this even case but is in the unit disk, does not alter exact diameter2, and stays strictly farther than 2epsilon D from r; the common Gaussian contribution does not affect the transcript comparison. No lower for A* access.

This proves the sharp FIXED-c transition for genuine unknown convex-hull depth at scale of diameter, extending the radial-band threshold. At c<2, fixed epsilon and K, logarithmic n; at c>=2, fixed small epsilon and any fixed K>1, polynomial n. The normal lower companion's unitary hard family also lies entirely on its convex hull boundary; the algorithm's tolerance epsilon D<=2epsilon R in that family, so the same normal-derived inverse-accuracy lower applies in its stated regime up to constants. No claimed precise crossover for c tending to2, no general ordinary MM exponent, no bound on offline raster or coefficients, no claim of estimating actual rank with bounded bits. Exact fixtures test the literal shared shift polynomial, unknown center/scale inequalities, support projection geometry, integrated polynomial coefficient identities, and changed antipodal moments. Finite arithmetic checks do not replace the mathematical proof.
