# Complete agnostic finite-family metalearning surface: affine essential facets and local moments

## 1. Model and full theorem

A finite set Z of labeled observations is fixed. A nonempty finite specialization family F_i for each i=1,...,M specifies finitely many binary loss functions Z-> {0,1}; in the usual classification model these are the classification errors of the specialized classifiers under representation i. The abstract formulation therefore contains any fixed finite class family on a finite feature space. The population optimal specialized risks are

    a_i(P)=min_{f in F_i} E_P f(Z),   P in probability simplex Delta(Z).

In particular a_i is continuous, piecewise affine and valued in [0,1]. An unknown probability law Q over Delta(Z) supplies t independent tasks P_1,...,P_t. Conditional on each P_j, the learner sees n independent samples from that task, and the task grouping is known. A proper meta learner returns one i, with excess risk E_{P~Q} a_i(P) - min_l E_{P~Q} a_l(P). Let R(n,t) be the infimum over arbitrary randomized learners of the supremum over Q of expected excess risk (not a high-confidence or computational efficiency claim). The class family is fixed; all implicit constants may depend on it and Z, but never on n,t.

Call two indices equivalent if their risk functions coincide everywhere. Merge such indices. An index is essential if for some Q its expected risk is the unique minimum among distinct risk functions. We prove that for every fixed family, exactly one of the following three mutually exclusive regimes holds, uniformly for integers n,t>=1.

* One essential index: R(n,t)=0 exactly.
* At least two essential indices, and all differences a_i-a_j between essential indices are affine in P: R(n,t)=Theta_family(t^(-1/2)).
* Otherwise:

    R(n,t) = Theta_family( t^(-1/2) + max{1/n, 1/sqrt(n log(e t))} ).   (1)

Thus worst-case agnostic proper metalearning has a sharp fixed-shot dichotomy: either one observation per task is enough for uniform consistency as the number of tasks tends to infinity, or no fixed number of observations per task is enough. In the latter case the optimal limiting infinitely-many-task error is Theta_family(1/n), with the precise joint intermediate regime (1). The theorem is for fixed finite families/domain, not uniform constants in cardinalities or arbitrary infinite classes. All lower bounds apply to randomized proper outputs, and the upper is information-theoretic, not a practical model training or GPU result.

Primary comparison: Aliakbarpour, Bairaktari, Brown, Smith, Srebro, Ullman, COLT 2024 [Metalearning with Very Few Samples Per Task, arXiv:2312.13978v2](https://arxiv.org/html/2312.13978v2), Definition 3.3 and Theorem 5.9 give an agnostic upper with O(VC/epsilon^2) observations per task and polynomial task count via empirical error. Alon, Hanneke, Moran, Shalit [On the ERM Principle in Meta-Learning, arXiv:2411.17898v1](https://arxiv.org/pdf/2411.17898v1), analyze the realizable ERM surface and its two projections via relative Helly; they do not treat the agnostic proper surface. The scalar binomial mixture literature, e.g. Vinayak, Kong, Valiant, Kakade [Maximum Likelihood Estimation for Learning Populations of Parameters, ICML 2019](https://proceedings.mlr.press/v97/vinayak19a.html), and their cited Tian et al. 2017 moment lower and local-moment methods, already gives related 1/n and 1/sqrt(n log t) scales in Wasserstein estimation. We credit that technique and do not claim new scalar population-estimation rates. Our contribution is the exact necessary and sufficient geometric classification of every finite finite-domain agnostic proper meta family, including the zero/one-shot alternatives, reduction of any nonaffine essential decision facet to an actual two-world lower, and matching full finite-domain upper for all task/sample counts. No realizable Helly theorem is being reused.

## 2. Essential classes, adjacency, and fixed affine dichotomy

Write q_i(Q)=int a_i(P) dQ(P). There exists a finite law Q whose q_i are all distinct after merging identical risk functions: each nonzero pairwise difference has some witness P, collect finitely many such P, then avoid finitely many proper linear equality hyperplanes in the relative interior of the simplex of weights on them. Perturb any given Q towards that law by arbitrarily small positive amounts avoiding finitely many weights at which a tie occurs. A subsequence of the resulting unique minimizing indices is constant. Continuity implies this essential index minimizes at the original Q. Thus minimizing over essential indices alone gives the same optimum for every Q.

Furthermore a learner returning a nonessential index j can, without increasing its expected risk at any Q, replace j by a fixed randomized essential index. Indeed for every Q, min_{essential i} E_Q(a_i-a_j)<=0. The set of vectors (E_Q(a_i-a_j))_i is the compact convex hull of the continuous image of Delta(Z). The finite-dimensional bilinear minimax theorem gives weights lambda over essential i such that sup_Q sum_i lambda_i E_Q(a_i-a_j)<=0. Hence for expected regret we may restrict lower bounds to learners whose output is essential. If only one exists, output it with zero risk.

We next show that if at least two essential differences are not affine, there is a *single adjacent essential pair* i,j having nonaffine difference, together with a fixed local facet where all other essential indices are strictly worse. Here adjacent means the two full-dimensional unique-minimum cells share a relatively open facet in a simplex of finitely supported Q. Construct a finite set B={P_s:s=1,...,b} whose evaluation vectors (1,a_1(P_s),...,a_M(P_s)) span the span of these vectors over all P. Also include finite support witnesses for every essential i (Caratheodory applied to the risk vector convex hull suffices). Consequently all linear relations between risk functions on B hold globally on Delta(Z); and each essential index is uniquely optimal on a relatively open set of strictly positive weights over B (perturb its witness slightly towards the uniform full support law).

On that open weight simplex, partition into cells minimizing the linear mean risks, after discarding all nonessential indices. All essential cells have nonempty interior. Their full-dimensional cells form a connected facet adjacency graph: join two interior points by a polygonal path in the open simplex, with generic intermediate points, avoiding all codimension >=2 intersections of distinct equality hyperplanes. At each transverse crossing that changes the minimizing index, the equalities of tied risks all describe the same hyperplane. Any third tied essential index k would then have its risk globally an affine combination of the two winner risks i,j on the whole weight simplex (since the two affine differences vanish on the same codimension-one hyperplane). The coefficients must lie strictly between zero and one: otherwise k beats one of the asserted adjacent winners immediately on its side, or shares its identical risk; both impossible. Such a strict convex combination is never uniquely minimizing, a contradiction. This relation on B is global by its span property. Thus a change has exactly the two tied essential indices and all other essential ones strictly above, and the adjacency graph is connected. The argument includes one-dimensional simplices (then no codimension >=2 hyperplane intersections except empty ones). If every adjacent difference were affine on Delta(Z), connectedness would imply all essential differences affine. Otherwise choose a nonaffine adjacent pair.

For any adjacent essential pair, fix an interior facet law Q_* on B and a direction v in its weight simplex such that moving a fixed small amount in either sign makes i or j uniquely minimizing. On a sufficiently short closed segment through Q_*, the remaining essential indices stay separated above BOTH i,j by a fixed gap g>0 (if there are none, ignore this constraint). The function q_i-q_j takes both signs on the ends and crosses linearly. This supplies all fixed local facet laws used below.

If every essential difference is affine, fix reference i_0. The coefficient vector of each affine difference on the probability simplex is its values at the point masses on Z, bounded by 1. One sample per task is iid marginal E_Q P. Its empirical averages of the difference coefficients are unbiased, with expected maximum absolute deviation O_family(1/sqrt t). Output a minimal estimated difference. Regret is at most twice the maximum error. This gives the affine upper; Section 3 gives its matching lower.

## 3. Universal task-count lower at every nontrivial family

Use any adjacent essential pair's interior facet Q_* from Section 2. With Q_* strictly positive on B, choose fixed direction v with zero sum and with sum_s v_s(a_i(P_s)-a_j(P_s)) nonzero. For s sufficiently small the two actual laws Q_+=Q_*+s v and Q_-=Q_*-s v stay on the facet neighborhood's two sides; i and j are their opposite unique essential winners and all wrong essential outputs cost at least c_family s. The chi-square divergence between these latent task laws is at most C_family s^2, because Q_* has all weights positive and s is sufficiently small. Take s=c_family'/sqrt(t) small enough that TV between the t independent latent task sequences is <=1/4 (product chi-square, or Hellinger). Conditional samples given tasks are a common Markov kernel, so no additional information about the alternative is gained by allowing any n. Under equal prior on the two worlds, every decision has probability at least (1-TV)/2>=3/8 of selecting a wrong essential index, after mapping any nonessential output as in Section 2. Thus R(n,t)>=c_family/sqrt(t).

## 4. A quantitative moment-matching kink lemma

We give a self-contained moment construction to avoid needing any optimal polynomial approximation constant. For every integer k>=1, there exist probability measures mu_+,mu_- on [-1,1] with all moments equal through degree k and

    | int |x| d(mu_+-mu_-)(x) | >= c/k.                        (2)

Let L=k+1, and F_L(theta)=L^-1 | sum_{j=0}^{L-1} exp(i j theta) |^2 be the nonnegative Fejer kernel, normalized to integrate 1 against dtheta/(2pi). Its Fourier coefficients are 1-|j|/L for |j|<L, zero otherwise. Let S(theta)=cos(4L theta) F_L(theta). Its spectrum has absolute frequencies between 3L+1 and 5L-1, so it integrates to zero against all trigonometric polynomials of degree <=k; its L1 norm is <=1. Push the signed measure S(theta)dtheta/(2pi) forward by x=sin theta. Then all moments through k vanish. The Fourier series of |sin theta| is

    2/pi - (4/pi) sum_{j>=1} cos(2j theta)/(4j^2-1),

obtained by integrating the cosine coefficients on [0,pi]. Every nonzero coefficient at even nonzero frequency is negative. S's Fourier coefficients are nonnegative, and even frequencies between 4L-L/2 and 4L+L/2 have coefficient >=1/4. There are Omega(L) such frequencies, each |sin|'s corresponding coefficient in magnitude >=c/L^2. The signed integral of |x| therefore has magnitude >=c/L. Its positive and negative parts have equal nonzero mass <=1/2; normalize the parts to probability measures, proving (2). For k=1,2 the same estimate holds adjusting the absolute constant. If finite atomic priors are wanted, Caratheodory on the finite vector (moments up to k, |x|) preserves all these values.

A nonaffine piecewise-affine continuous function g on the full simplex Delta(Z) has an interior straight line segment P_theta=P_0+theta V, theta in [-w_0,w_0], with all P_theta coordinates strictly positive, on which

    g(P_theta)=A+B theta+C |theta|, C!=0.                      (3)

Indeed restrict the finite affine-piece arrangement to the relative interior: nonaffinity implies distinct gradients in some adjacent full-dimensional cells. Cross a generic point of their shared facet transversely, shortening the line to avoid all other distinct hyperplanes. Continuity identifies both affine values at theta=0 and their different slopes give C!=0. If changes occurred only on the boundary, continuity would force affine values there as well. Choose coordinates of P_0 all positive, sum V=0, V nonzero. Scaling (2) to theta in [-w,w], w<=w_0, yields priors nu_+,nu_- on this segment with equal theta moments through k and difference in expected g of magnitude >=c_family w/k. Order them so the sign is positive if desired.

## 5. Lower for every nonaffine essential family

Take the nonaffine adjacent pair i,j of Section 2 and g=a_i-a_j. For any two priors nu_+,nu_- just constructed on the segment, choose a fixed sufficiently small eta>0 (depending on the facet neighborhood only). Choose Q_ref on that facet neighborhood's line segment so that

    (1-eta) E_{Q_ref} g = -eta (E_{nu_+}g + E_{nu_-}g)/2.

This is possible since g is bounded by 1, and that line segment spans a fixed open interval around zero for E g. Define actual realized meta laws Q_±=(1-eta)Q_ref+eta nu_±. Since eta is sufficiently small and every risk is in [0,1], all remaining essential indices stay separated above both i and j by at least g_*/2 for a fixed positive g_* (or none remain). The pair difference is equal and opposite in the two worlds, with magnitude eta/2 times the difference under nu_±, at least c_family w/k. Thus each world has the opposite unique essential minimizer and every wrong essential choice costs at least c'_family w/k (shrink overall constant also for finite small k). We will compare their actual observation laws, not simply the latent task priors.

If k=n and w=w_0, equality of moments through n implies equality of the complete n-observation distribution from a task: each atom of its conditional likelihood is a product of n factors affine in theta. The common mixture with Q_ref preserves equality. Observations from t tasks are therefore exactly identical in law under Q_+ and Q_-, for every t. This gives R(n,t)>=c_family/n.

For the other regime let k=ceil(C log(e t)), with a sufficiently large absolute constant C. If n<k the preceding lower c/n already implies c_family/sqrt(n log(e t)). Otherwise set w=c_family sqrt(k/n) with a fixed small constant c_family<=w_0. For a task with parameter theta, its full likelihood relative to P_0^n is L_theta=prod_{s=1}^n(1+theta V(Z_s)/P_0(Z_s)). Write lambda=sum_z V(z)^2/P_0(z)>0. Independence and zero mean of V/P_0 imply

    E_{P_0^n}[L_theta L_phi]=(1+lambda theta phi)^n.

Therefore for the mixture likelihoods L_±, equality of moments through k gives

    E_{P_0^n}(L_+-L_-)^2
       = sum_{j=k+1}^n binom(n,j) lambda^j
          ( E_{nu_+} theta^j - E_{nu_-} theta^j )^2
       <= 4 sum_{j>k} (e n lambda w^2/j)^j.

Choose w's constant so e n lambda w^2<= k/16. Then the final sum is <= C' 16^(-k), and by Cauchy-Schwarz TV of the two n-sample mixture laws <=C'' 4^(-k). Adding the same component (1-eta)Q_ref reduces TV by factor eta. For t iid tasks the product TV is at most t times the single-task TV, <=1/4 by the choice of k. Thus equal-prior decision error is >=3/8 with per-world excess at least c_family w/k, which is order 1/sqrt(n log(e t)). Together with the exact-moment lower and Section 3 this proves the required lower in (1). No learner may evade it by returning nonessential classes since those can be replaced without increasing expected regret.

## 6. Matching upper for every finite family: local polynomial compiler

We present a direct scalar-risk estimator; apply to each of the M fixed risks. Constants can depend on D=|Z|. Each a_i extends to all real vectors as the minimum of finitely many linear forms with coefficients in {0,1}; it is D-Lipschitz in sup norm. It is [0,1]-valued on the simplex. We use the following elementary polynomial fact: any D-Lipschitz function on [-1,1]^D bounded by D has a polynomial of total degree at most k, uniform error <=C_D/k, and sum of absolute monomial coefficients <=C_D^k, for k>=1. To see it, compose with the coordinate cosines, giving an even periodic Lipschitz function on the D-dimensional torus. Convolve in each coordinate with the normalized square of a Fejer kernel of index l=max(1,floor(k/(2D))+1). Its degree per coordinate <=2(l-1), total <=k, and its expected wrapped absolute angle is O(1/l). The latter follows from F_l<=l, F_l<=C/(l theta^2) for wrapped theta, and int F_l^2>=c l (restrict to |theta|<=1/l); integrating the square on |theta|<=1/l and its complement gives O(1/l). Tensor convolution therefore approximates with error O_D(1/k). It is separately even; replace each cosine harmonic by its Chebyshev polynomial in that coordinate. The absolute Fourier coefficients are bounded by D; there are (2k+1)^D terms, and the absolute monomial sum of a degree-j Chebyshev polynomial is <=3^j by its recurrence (bound separately j=0,1). Increasing C_D yields the asserted coefficient bound. Small k handled by a constant approximation. This proof also applies to the bounded difference functions below.

Set T=t, logT=log(e t). For n bounded (depending on D), the trivial risk bound 1 suffices for (1). Otherwise split the n samples per task into first n_1=floor(n/2) and second n_2=n-n_1. Choose

    k=max(1, floor(c_D min{n,logT})),   r=min{1, C_D' sqrt(logT/n)}.

Here c_D>0 is small enough that k<=n_2/2 and all constants raised to k in the bounds below grow no faster than a fixed small power of t, with harmless prefactors for t=1 or k=1. The constant C_D' is large. Let P_hat be empirical law of first half. With conditional probability at least 1-C_D t^-4 (for every task law P) the event G holds that ||P-P_hat||_infty<=r: if r=1 it holds surely; otherwise use Hoeffding for each D coordinate. For selected a_i define normalized function

    f(u)=[a_i(P_hat+r u)-a_i(P_hat)]/r,   u in [-1,1]^D.

It is D-Lipschitz and bounded by D, even when P_hat+r u is outside the simplex (use the affine-piece extension). Choose the polynomial p_i(u) of degree k above, with approximation and coefficient bounds uniform in P_hat. This choice can be made deterministically for each of the finitely many empirical first-half counts. No hidden task-law access.

Split the second-half into k disjoint blocks of size B=floor(n_2/k), ignore leftovers. For each monomial u_{j1}...u_{js} of degree s<=k, fix a canonical ordering of its coordinate factors and estimate it by

    prod_{l=1}^s [ (P_hat_l(j_l)-P_hat(j_l))/r ],

where P_hat_l is block l empirical law. Conditional on P,P_hat, disjoint blocks are independent, and each factor's mean is (P(j_l)-P_hat(j_l))/r. Thus the product is exactly unbiased, including repeated coordinate labels and arbitrary dependence of coordinate counts within a block (one coordinate per block). Let U be the corresponding polynomial estimator (constant term exact). On G, all factor squared means <=1 and variance <=1/(B r^2). This variance is bounded by an absolute constant depending on chosen c_D,C_D': when r<1, B r^2 >=c (n/k)*(logT/n) >=c', and otherwise B>=1. Independence of distinct blocks and the L2 triangle inequality across the polynomial's monomials imply

    E[U^2 | P,P_hat] <= A_D^k  on G,

for fixed A_D>=1 (increase it to absorb the coefficient bound). Moreover E[U|P,P_hat]=p_i((P-P_hat)/r) exactly. No independence across monomials is assumed.

Choose c_D so A_D^k<=A_D t^(1/8), and use the actual clipped estimator

    Z_i = a_i(P_hat) + r clip(U, -t^(1/4), t^(1/4)).

On G its conditional expected error (relative to a_i(P)) in absolute value is <= C_D r/k + r A_D^k/t^(1/4), since clipping changes expectation by at most E U^2 / threshold. This is O_D(r/k): t^-1/8 <= C/k since k<=C logT and t>=1. On G^c the absolute error is at most 1+r t^(1/4), and the bad probability bound yields at most C_D/sqrt(t) contribution to bias. Hence uniformly in P or Q,

    |E Z_i - E_Q a_i(P)| <= C_D(r/k + 1/sqrt t).

For its second moment, the baseline lies in [0,1]; on G the clipped term's second moment is <=r^2 A_D^k; on G^c at most r^2 t^(1/2) with probability <=C_D t^-4. Thus E Z_i^2 <= C_D(1+r^2 A_D^k). The t tasks are independent, including all within-task split data. Estimate each q_i(Q) by its sample mean Z_i across tasks, and return a minimizing index. By Cauchy-Schwarz and the finite union bound on expected absolute errors (e.g. maximum <=sum for fixed M), its expected excess risk is at most

    O_family( r/k + t^-1/2 + r A_D^(k/2)/sqrt t )
      = O_family( r/k + t^-1/2 ).

The last term is bounded by O(r/k) using k<=C logT and A_D^k<=A_D t^(1/8); small t and k are absorbed by constants. Finally r/k=O_D(max{1/n,1/sqrt(n logT)}): when n<=logT, k order n up to constants and r<=1; when n>=logT, k order logT and r<=C sqrt(logT/n), with rounded k and small n,t covered as stated. This proves the matching upper in (1). This is an existence/statistical algorithm, with potentially enormous constants and polynomial enumerations in a fixed alphabet; no efficient in growing D claim.

The proof is valid for any finite collection of continuous piecewise-affine [0,1]-valued risks of this form; the lower geometry also works for arbitrary such piecewise-affine risks. It separates the case of one-shot sufficient precisely by affine differences among essential classes, not by whether individual risks are affine or whether a particular empirical ERM happens to succeed.

## 7. Exact finite verification

The bundled deterministic Python verifier checks literal finite risk functions/domination, exact moment-matched priors on dyadic nodes, physical multinomial likelihood expansions, sign reversals with a common facet law, and exact independent-block monomial means and second moments. Finite checks complement, rather than replace, the proof. No practical speed or actual data/model claim.
