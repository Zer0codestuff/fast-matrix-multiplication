# A cap-specific exterior-pole filter gives inverse-accuracy one-sided spectral queries below the exact factor-two threshold

26 December 2026. **Exact replay accompanies the proof.** This stronger positive theorem replaces only the query upper rate in immutable [3e032c50...19e2](../polar-filter-foundation/README.md), and uses the same model and soundness. For any diagonalizable complex n-by-n A with eigenbasis condition <=K, unknown spectral radius R, FIXED constant 0<=c<2, 0<epsilon<1/32 and 0<delta<1/4, one-sided exact matvecs suffice to report a finite set S with both:

* every true label of modulus >=(1-c epsilon)R has a report within epsilon R;
* every report lies within epsilon R of some true label of A.

The new total query bound is

    O_c(min(n, epsilon^-1 log(nK/delta))).                              (T)

This is the SAME inverse-accuracy degree as the normal full-support bound [764553f2...5310](../normal-complete-support/README.md), despite nonnormality, and answers the all-near-largest-label strengthening of Amsel et al. arXiv:2602.05394v3 §3.5 Problem3.9 (c=1, not merely one-label). The hard lower [e9a4f9b2...5e41](../nonnormal-lower/README.md) and rotated equality companion 50b5aa79...8137c show polynomial n dependence for every c>=2, even K arbitrarily close to one, at fixed accuracy. In the fixed-c regime the threshold is sharp INCLUDING equality. No claim of optimal constants in c or a characterized varying-c transition; no ordinary bit/time complexity or multiplicity claim. This upper precision power matches the full normal query upper, and at least for fixed K and the normal lower regime, the inverse-accuracy scaling cannot universally be improved even at c=0. (The normal hard instance there has all outer labels of modulus exactly R, so requiring the full outer set includes all of them.) No exact truncated-band Hausdorff claim: labels just below threshold may also be reported if sound.

**Prior gate:** direct Amsel workshop 2602.05394v3 §3.5, Townsend KE-03 one-label, Musco–Musco–Shah 2605.31430v1 polyanalytic normal spectral density, and Chen–Epperly–Mahoney–Meyer–Urschel *A new angle on matrix–vector complexity* Nov27 2026, https://math.mit.edu/~urschel/preprints/angle.pdf Theorems 1.3 and 1.9, §§1.5–1.6. The latter gives sharp polar-rectangle filters with accuracy exponent depending on the missing angle, and analyzes eigenvector approximation from angular isolation. Our earlier 3e032 positive proof used a generic polar-sector filter with nonoptimal polynomial degree. The NEW improvement here exploits the FULL disk-and-cap geometry: the removed report disk intersects the exterior with a constant-fraction aperture, so only a constant number of small shifts moves an initial pole OUTSIDE the spectral-radius disk. Its final Taylor expansion can be bounded by a tilted negative-binomial sum with the exact geometric distance to that disk; this gives exponent precisely one, not the general polar-rectangle exponent and not dependence on a recent polynomial-filter theorem. Fresh Dec26 arXiv/GitHub/2025–26 direct search found no same scope.

## 1. Local cap filter: explicit degree and coefficient bounds

Fix c<c1<2, t=c1/2 and eta=(1-t)/2>0. Let e>0 small and w be any complex test point satisfying 1-c1 e<=|w|<=1, u=w/|w|. The reported approximation will be z0=w+t e u. Write

    F_w={lambda: |lambda|<=1, |lambda-z0|>=e}.

Move the pole w radially outward to p=w+B u, B=(t+1-eta)e. EVERY point p_i on this entire segment is within (1-eta)e of z0: the distance is convex along a segment and the endpoint distances are t e=(1-2eta)e and (1-eta)e. Hence for all lambda in F_w and all p_i on the segment,

    |lambda-p_i|>=eta e.                                                (1)

At the final pole, |p|>=1-c1 e+B = 1+eta e. In particular it is outside the unit disk by a fixed fraction of e, independent of w. This is stronger than merely existence of a missing polar angle. It does NOT use any spectral gap between the actual labels.

Put rho=eta e/2. Partition the segment into M equal real radial steps Delta=B/M, M a sufficiently large integer depending ONLY on c1. Define p_i=w+i Delta u, r_i=rho+i Delta. Thus r_i stays between rho and rho+B=O_c(e), and |lambda-p_i|>=a r_i for lambda in F_w with a=eta e/(rho+B)>0 a FIXED constant. Choose M so 2Delta/(a rho)<=1/4. (Since B/rho is fixed, M is fixed.) Start P_0(lambda)=rho/(lambda-w). For each i approximate the rational sum

    P_i(lambda)=sum_(m=1..D_i) C_m (r_i/(lambda-p_i))^m,
    sum_m |C_m|<=1, D_0=1.

Writing v=Delta/r_(i+1), the expansion for each normalized pole power is

    (r_i/(lambda-p_i))^m =
    (1-v)^m sum_(l>=0) binom(m+l-1,l) (-u v)^l
                                 (r_(i+1)/(lambda-p_(i+1)))^(m+l).     (2)

The sign follows from lambda-p_i=(lambda-p_(i+1))+Delta u. Since |u|=1 the scalar absolute coefficient sum over ALL terms in (2) is exactly one. Truncate at l<L_i. The tail on F_w is bounded by

    (2/a)^m (2v/a)^L_i/(1-2v/a),

using |r_(i+1)/(lambda-p_(i+1))|<=1/a and binom(m+l-1,l)<=2^(m+l). Thus L_i=O_c(D_i+log(M/(rho zeta))) makes the error <=rho zeta/(4M) for each term, and the sum of coefficients in the next rational sum is still <=1. D_(i+1)<=D_i+L_i. Since M is a FIXED constant, after all shifts D=D_M=O_c(log(1/(rho zeta))), and |P_M(lambda)-rho/(lambda-w)|<=rho zeta/4 on F_w. No amplification of the accumulated error: each step approximates the literal current rational sum in the same uniform norm on F_w.

Now expand the final normalized pole power on the entire unit disk:

    (r_M/(lambda-p))^m =
    (r_M/(-p))^m sum_(l>=0) binom(m+l-1,l) (lambda/p)^l.              (3)

The geometric ratio |lambda/p|<=1/(1+eta e) is close to one, so a crude 2^l bound is invalid. Instead set s=1+eta e/2, so 1<s<|p|, and use the exact negative-binomial generating series after multiplying each term by s^l. The tail from l>=L is bounded by

    sum_(l>=L) (r_M/|p|)^m binom(m+l-1,l) |p|^-l
      <= s^-L (r_M/|p|)^m (1-s/|p|)^-m
       = s^-L (r_M/(|p|-s))^m
      <= exp(-eta e L/4) C_c^m.                                     (4)

Here log(1+eta e/2)>=eta e/4, and r_M/(|p|-s)<=2 r_M/(eta e)=C_c. This works even if m itself grows logarithmically, and uses no uncontrolled coefficients. Choose L=O_c(e^-1 (D+log(1/(rho zeta)))) so the total tail (coefficient l1 of P_M<=1) is <=rho zeta/4. Let P be the resulting polynomial of degree <L. Then on F_w, |P(lambda)-rho/(lambda-w)|<=rho zeta/2. Define

    q_w(lambda)=1-(lambda-w) P(lambda)/rho.

It has q_w(w)=1 exactly, sup_F_w |q_w|<=zeta since |lambda-w|<=2, and degree O_c(e^-1 log(1/(e zeta))). All coefficients can be generated by actual finite binomial sums; w,u,e may be exact rational/algebraic coordinates. No transcendental function evaluation is needed for the construction after parameter choice (conservative integer powers suffice for each tail target).

Uniform coefficient ledger: the full unweighted sum of absolute coefficients in (3) is (r_M/(|p|-1))^m<=C_c^m. Hence for a fixed explicit C_c>=1, the coefficient l1 of P is <=C_c^D, and that of q_w is <=1+2 C_c^D/rho. These bounds are uniform over all grid w. This is needed only for finite grid enumeration, not a short-bit-cost claim. In particular for |lambda|,|w|<=1,

    |q_w(lambda)-1|
     <= deg(q_w) (1+2 C_c^D/rho) |lambda-w|,

by lambda^j-w^j=(lambda-w) sum_(k=0..j-1)lambda^k w^(j-1-k). Thus an explicit uniformly fine mesh guarantees |q_w(lambda)|>=1/2 whenever a true label lies sufficiently close to w.

## 2. Common one-sided query bank and unknown original scale

All details of the Gaussian coefficient guard and radius estimate in 3e032...19e2 §3 remain literal. Normalize V with ||V||=1, ||V^-1||<=K. Standard complex Gaussian g has, simultaneously with probability >=1-delta/2, each |(V^-1 g)_i|>=sqrt(a) for a=delta/(4n), and ||g||<=sqrt(b) for b=4n/delta. Rows of V^-1 have norms >=1, hence no independence assumption on those coefficients is needed. If Ag=0 then A=0 on the event. Otherwise m=O_c(epsilon^-1 log(nK/delta)) power queries give scale s0 in [R,(1+tau)R], tau=(2-c)epsilon/16, via the guarded power ratio computation in that proof. Set H=A/s0 and e=epsilon/(1+tau). Its eigenvalues lie in the unit disk. Every desired true normalized label has radial depth <=(c+tau/epsilon)e<c1 e with c1=(c+2)/2.

Set zeta=sqrt(a)/(16 K² sqrt(b)). Use §1 with these same e,c1,zeta at all candidate points. The uniform degree bound D_final=O_c(e^-1 log(1/(e zeta))) means a SINGLE bank of H^j g up to this degree evaluates q_w(H)g for EVERY w, because q_w differs only in scalar polynomial coefficients. Use a finite, sufficiently fine grid of rational radii and rational unit-circle directions (or algebraic points), restricted to the annulus. Uniform bound from §1 ensures that every desired label is near a test w within eta_w, with |q_w(lambda)|>=1/2 and eta_w<(1-t)e/2; choose eta_w also smaller than the strict radial-depth reserve. Grid size/offline work is not charged in this exact matvec metric. For each w accept iff ||q_w(H)g||>sqrt(a)/(4K), reporting s0(w+t e u).

If all true labels lie in F_w, the upper bound ||q_w(H)g||<=K zeta sqrt(b)=sqrt(a)/(16K) prevents a spurious report. At a grid test within eta_w of a desired true label, norm>=sigma_min(V)|(V^-1g)_i|/2>=sqrt(a)/(2K), guaranteeing acceptance. Its report-to-label distance <=t e+eta_w<e, and any accepted point has some true label within e. Since e s0<=epsilon R, both requested conclusions follow on the probability event. Same bank, no repeated query per test. Real matrices need at most twice as many real queries via complex splitting.

Total queries O_c(epsilon^-1 log(nK/(delta epsilon))). If epsilon>=1/n, log(1/epsilon)<=log n and this is O_c(epsilon^-1 log(nK/delta)). If epsilon<1/n, use the alternative n-column exact read and offline eigensolve. In every case the smaller branch gives (T). Zero matrix case also covered by probability guard and n-read branch. No claim of practical offline speed, bounded precision or guaranteed exact rank in finite-bit arithmetic.

## 3. Complete threshold and comparison

At fixed c<2, fixed epsilon and K, (T) is logarithmic in n for this whole class. For each c>=2, the rotated-root lower 50b5... uses the same query and report semantics and gives polynomial dependence even for any fixed K>1 arbitrarily near one, at that fixed small epsilon; the lower's hidden radial depth is EXACTLY 2epsilon. On normal/unitary inputs the separate 7645 normal upper covers all labels regardless of c, and its unitary lower for the log n /epsilon regime has all labels at modulus R (the same hard support is thus included even at c=0). This gives a matching normal-derived lower in that regime for the above upper, without claiming matching arbitrary K or near-critical constants.

The novelty is not an efficient real-world spectral solver: the query model permits a large offline raster and exact arbitrary scalar arithmetic. It is the complete sharp geometric condition on the outer band of diagonalizable nonnormal spectra, plus an inverse-accuracy query degree despite the one-sided limitation. Tests use actual rational binomial coefficients, pole shift and tilted-tail inequalities, exact polynomial constant-at-test and common-bank equality, including nonnormal triangular similarities. Mathematical proof and independent audit are necessary in addition to finite exact tests.
