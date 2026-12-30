# Sharp target-dependent additive bottleneck dimension, with maximal uniform-error obstruction

Independent mathematical result, 2026-12-30. This is a continuous representation theorem, not a hardware performance claim. It determines the exact scalar indexed one-ary pooling dimension and a strictly more general two-block representation dimension. It does not determine the exact width of all deep Kolmogorov–Arnold networks, higher-arity pooling, or vector-element Deep Sets.

## 1. Statement and explicit universal obstruction

Let d>=1, X=[-1,1]^d, and I=[0,1]. For any nonnegative integer M consider the class

    C_M = { (x,t) -> rho(A(x)+B(t)) :
            A:X->R^M, B:I->R^M, rho:R^M->R all continuous }.

The three maps may all depend on the target function and the approximation tolerance. In particular A can couple all d variables arbitrarily. R^0 denotes a singleton.

**Theorem.** There is an explicit continuous f_d:X×I->[0,1], independent of M, A, B and rho, such that if M<=d, every continuous A,B have a literal collision: for some u,v in X×I,

    A(u_x)+B(u_t) = A(v_x)+B(v_t),  f_d(u)=0, f_d(v)=1.       (1)

Consequently

    inf_{g∈C_M} ||f_d-g||_∞ = 1/2           (M<=d).           (2)

This is the largest possible error to the class among all continuous targets in [0,1], since the constant 1/2 belongs to it. For M>=d+1, every continuous target is represented exactly: place x and t in separate coordinate slots and extend the outer function by coordinate clipping. This proves an exact dimension threshold d+1, with the maximal constant-baseline obstruction at every smaller dimension.

For explicit f_d set q(x)=max_j |x_j|, b(x)=min(1,2(1-q(x))) and c(s)=max(-1,min(1,2s)). Thus b=1 on [-1/2,1/2]^d, b=0 on the boundary of X, and 0<=b<=1. On the first half of the context interval set

    f_d(x,t) = (1-2t)b(x)+2t       (0<=t<=1/2).             (3)

Write t_0=1/2 and t_i=1/2+i/(2d), i=1,...,d. At the remaining decoder nodes prescribe

    f_d(x,t_i)=(1+c(x_i))/2.                                 (4)

Between consecutive nodes t_i interpolate linearly in t, starting from f_d(x,t_0)=1. These formulas are continuous and explicitly in [0,1]; no encoder enters their definition.

## 2. A degree lemma for continuous encoders

Here and below degree means ordinary Brouwer degree on an open bounded domain in R^d, defined for a map continuous on its closure and a point off the boundary image. We use its standard homotopy invariance, additivity/excision, affine orientation rule, normalization and nonzero-degree existence. For clarity the composition step below is reduced to finitely many local affine maps.

**Lemma.** Let A:X->R^d be continuous. Put

    N_i=A({x∈X:x_i<=-1/2}),   P_i=A({x∈X:x_i>=1/2}).

If N_i and P_i are disjoint for every i, then there exists z=A(x_*) with ||x_*||_∞<1/2 such that z∉A(∂X) and deg(A,int X,z)≠0.

**Proof.** The sets N_i,P_i are nonempty disjoint compact sets. Define the continuous separator on R^d

    D_i(z) = (dist(z,N_i)-dist(z,P_i))/(dist(z,N_i)+dist(z,P_i)).

It equals -1 on N_i and +1 on P_i. Let D=(D_1,...,D_d). Choose a closed box Q whose interior contains A(X), triangulate Q with small mesh, and approximate D on Q by the continuous affine interpolant D' on the triangulation with sup norm error <1/4. Such an approximation follows from uniform continuity and barycentric interpolation. Choose y∈(-1/4,1/4)^d not in the D' image of any proper simplex face or any full simplex on which the affine linear part is singular. The excluded set lies in a finite union of proper affine subspaces, so such y exists.

The boundary of X maps under D'∘A into points having at least one coordinate of the same sign as the corresponding boundary coordinate of x and with absolute value >3/4. Therefore the straight-line homotopy from D'∘A to the identity avoids y throughout ∂X. The degree of D'∘A on int X at y is +1.

All preimages of y under D' in Q lie in interiors of nonsingular full-dimensional simplices, one per such simplex at most. Retain the finitely many preimages z_j lying in A(X); none lies in A(∂X). For each j, a small neighborhood of z_j lies in that simplex, avoids the boundary image, and can be chosen disjoint from the other preimage neighborhoods. On this neighborhood D' is an invertible affine map with linear part L_j. By excision on the disjoint preimage neighborhoods in int X, then by the affine orientation rule, the degree is

    1 = deg(D'∘A,int X,y)
      = Σ_j sign(det L_j) deg(A,int X,z_j).                  (5)

For detail, use the inverse image under A of each small neighborhood as the corresponding excision domain; all preimages of y under D'∘A are contained in this union, and all preimages of z_j under A lie in the jth domain. No injectivity of A is assumed. The local affine orientation rule therefore gives the stated summand exactly. The domains may be empty only for preimages outside A(X), which were discarded.

At least one summand has nonzero degree. Choose its z=z_j. Since D'(z)=y and the approximation error is <1/4, we have |D_i(z)|<1/2 for all i. Hence every x with A(x)=z has |x_i|<1/2 for each i, by the defining saturation values of D_i. At least one such x exists, completing the proof. QED.

## 3. Translation trapping and the binary collision

Pad M<=d with zero coordinates, so it suffices to prove (1) for maps to R^d, allowing maps with image in a proper subspace.

If some N_i∩P_i is nonempty, choose x^-,x^+ realizing its common value. Then A(x^-)+B(t_i)=A(x^+)+B(t_i), while (4) gives exactly 0 and 1. This is the first possible certificate.

Otherwise use the lemma to obtain z=A(x_*) with x_* in the central plateau and nonzero degree. Set K=A(X), L=A(∂X), v(t)=B(t)-B(0). K is nonempty compact connected and L is a nonempty compact subset of K. Suppose no collision as in (1) exists.

The continuous path z+v(t), 0<=t<=1/2, does not intersect L: an intersection with A(y) for y∈∂X would give

    A(x_*)+B(t) = A(y)+B(0),
    f_d(x_*,t)=1, f_d(y,0)=0,

by (3). Nonzero-degree trapping now applies. Let U be the component of R^d\\L containing z. The degree deg(A,int X,·) is constant on U, by local constancy off the boundary image, and is nonzero there; consequently U⊂K. (In particular U is bounded.) The path stays in U, so z+v(1/2)∈U.

Now the entire translate K+v(1/2) is disjoint from L, or else some A(x)+B(1/2)=A(y)+B(0) for y∈∂X, again an exact 1-versus-0 collision since the end of the main slice is identically 1. This translate is connected and contains z+v(1/2), so it is contained wholly in U. Thus

    K+v(1/2) ⊂ U ⊂ K.                                       (6)

For a nonempty compact set K, a translate K+v⊂K forces v=0: maximize the linear functional z↦v·z on K and compare the maximum on K+v, which increases by ||v||². Hence (6) gives K⊂U, impossible because the nonempty set L lies in K and is disjoint from U. The contradiction proves (1), including zero-padded widths. Equation (2) follows by the triangle inequality at the two collided values and the achievable constant baseline.

## 4. Consequences and precise prior comparison

For n=d+1 scalar inputs, let the indexed one-ary map be Φ(x_1,...,x_n)=Σ_i φ_i(x_i), where the continuous φ_i may be independently chosen and may depend on the scalar target. Taking A(x)=Σ_{i<=d}φ_i(x_i) and B=φ_n proves that the minimal universal latent dimension of this architecture is exactly n (an affine reparameterization changes X×I to [0,1]^n). Below n the same explicit target has uniform approximation error exactly 1/2. The proof in fact allows a fully joint A on n-1 variables, considerably more freedom than independent scalar encoders. The upper bound n is the coordinate-slot construction; there is no assumption of fixed, target-independent features in the lower bound.

For arbitrary-depth continuous edge-function KANs, a first hidden layer of width M<n is such an additive map. The remainder is a continuous joint outer function, so the same target cannot be uniformly approximated by these networks even at arbitrary depth. This statement concerns the first bottleneck only. It does not assert that width n suffices for arbitrary deep KANs; the unrestricted continuous joint outer function in C_M is not necessarily a realizable width-n KAN. No training, complexity of parameter fitting, finite precision, or measured accelerator performance is asserted.

Direct primary comparison (checked 2026-12-30):

* A. Syed, A. Nambiar and J. W. Siegel, *Embedding Dimension Lower Bounds for Universality of Deep Sets and Janossy Pooling*, arXiv:2605.08377v1, May 2026, https://arxiv.org/html/2605.08377v1 . Definitions 2–3, §3.1, Theorem 1 and §5 identify the distinct indexed architecture with independent encoders. Their Theorem 1 specializes to M_ind(1,n,1)>=n-1, and the coordinate-slot upper bound is n. Their method proves literal separated-set collisions below that lower bound. The present degree-and-translation argument closes the indexed scalar frontier (including its critical n-1 dimension), obtains the sharp constant baseline, and works even when the first n-1 inputs are jointly encoded. Neither higher-arity nor vector-element frontier is asserted here. Their §3.3 reduction from shared symmetric to indexed encoders goes in the direction M_univ>=M_ind, not the reverse; the already known shared-map lower bound n therefore does not establish indexed lower bound n.
* E. Wagstaff, F. Fuchs, M. Engelcke, M. Osborne and I. Posner, *Universal Approximation of Functions on Sets*, JMLR 23(151), 2022, https://www.jmlr.org/papers/v23/21-0730.html . Their shared scalar Deep Sets latent threshold n and worst-case constant-baseline separation are known and are expressly not new claims here. Their architecture imposes one common feature map and permutation symmetry. The independent or joint A freedom in our theorem is absent in that result.
* R. C. Buck, *Nomographic functions are nowhere dense*, Proc. Amer. Math. Soc. 85 (1982), 195–199, https://www.jstor.org/stable/2044280 . Classical scalar nomographic obstruction concerns a single real latent coordinate; our threshold covers all M<n with independently chosen vector encoders. The classical Kolmogorov superposition theorem and the 2n+1 lower bound for its separable outer decomposition concern a different, more restrictive outer class; see Syed–Nambiar–Siegel §3.1.
* V. Ismailov, *Necessary and sufficient conditions for universality of Kolmogorov-Arnold networks*, arXiv:2604.23765, April 2026, https://arxiv.org/abs/2604.23765 . This studies allowable edge-function alphabets and depth, not the present arbitrary joint outer bottleneck class.

The current targeted searches for indexed Janossy latent dimension, generalized/vector nomography dimension and arbitrary continuous-edge KAN width, including December 2026 primary arXiv, GitHub and CertXiv queries, found no earlier same-scope indexed/joint two-block threshold or this critical-dimension collision argument. This is a prior-art search result, not a universal priority guarantee.

## 5. Exact reproduction and scope of controls

`verify.py` uses exact Python rational arithmetic. It checks the explicit target at rational context/coordinate witnesses; constructs literal 0-versus-1 latent collisions for scalar piecewise-linear encoders, rational planar triangulated encoders, and higher-dimensional triangular affine encoders including projected lower widths. The planar checks compute face image intersections or a boundary winding number and a translated image crossing; no floating comparison is used. Each resulting equality of both latent vectors and the target endpoint values is checked exactly. These are finite reproducible proof controls, not a replacement for the arbitrary-continuous-map proof above. The theorem is proved by Brouwer degree and compactness, not inferred from the examples.
