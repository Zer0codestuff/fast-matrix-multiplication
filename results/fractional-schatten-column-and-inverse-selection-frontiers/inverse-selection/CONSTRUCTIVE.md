# Deterministic constructive fractional inverse selection for arbitrary rational PSD matrices

December 26, 2026. Companion to the [complete nuclear and sharp oversampled inverse-Schatten theorem](README.md). The latter is a minimax theorem for isometric frames. This supplement turns its upper bounds into actual deterministic polynomial-bit selection algorithms for an ordinary rational input isometry, without the need for an irrational orthogonal complement. The fractional selection principle moreover holds for **every** ordinary rational positive semidefinite matrix, not just projections, with the exact average-polynomial risk upper as comparator. It does not claim polynomial approximation to the optimum for arbitrary data, near-linear arithmetic, or the real GTZ conjecture.

## 1. Conditional average-polynomial fractional-risk descent

Let P be any symmetric rational positive semidefinite n-square matrix with norm at most one, rank at least d>=1. Let S be a set of retained candidate indices, |S|>=d, write

    Q_S(x) = normalized (|S|-d)th derivative of det(xI - P[S,S]).

This is exactly the monic uniform average characteristic polynomial of all d-principal submatrices H_J, J subset S. Its roots are real in [0,1] by Rolle, because P[S,S] is PSD. It is eligible iff Q_S(0) is nonzero: its signed constant coefficient is the average nonnegative determinant of all H_J, and positivity means at least one full-rank completion. All eligible Q_S have positive roots.

Fix a rational z in (0,1) and define

    F_z(Q_S) = sum_(lambda root Q_S, counted with multiplicity) lambda^(-z).

For |S|>d the child average identity Q_S=|S|^-1 sum_i Q_(S minus i) follows from the principal-deletion derivative identity. Define w_i=Q_(S minus i)(0)/(|S| Q_S(0)) for eligible children and w_i=0 otherwise. These are nonnegative, sum to one. For every t>=0, the signs of all Q_i(-t) are the same, including ineligible children, since all roots are nonnegative. Hence

    sum_(i eligible) w_i Q_i(-t)/Q_i(0) <= Q_S(-t)/Q_S(0).

Taking logs by Jensen gives sum_i w_i log(Q_i(-t)/Q_i(0)) <= log(Q_S(-t)/Q_S(0)). Integrate with the positive kernel t^(-1-z) on (0,infinity). Every individual log factors into log(1+t/lambda), with finite integral c_z lambda^(-z) (scale t and integrate by parts). Thus

    sum_i w_i F_z(Q_i) <= F_z(Q_S).

This is an exactly computable **pessimistic potential**, not an assumption that the actual conditional expected fractional power has a simple cofactor quotient. Greedily choose an eligible child minimizing F_z. Repeat until |J|=d; at the leaf its actual inverse trace power is F_z(Q_J)=tr H_J^(-z). Therefore it is at most F_z(Q_[n]). More generally any finite nonnegative linear combination of fractional powers and the limit z=1 works, by the same weighted inequality. The new comparison is valid even when some candidate submatrices are singular; their numerator contributions are omitted, not spuriously evaluated at determinant zero.

For every fixed rational z, approximate each eligible child F_z with additive error <=eta/(2n) (eta>0). Choosing the smallest approximate value increases true potential at most eta/n per level. Final risk <=F_z(Q_[n])+eta. The algorithm uses <=n² explicit polynomial computations and approximation calls, never enumerates subsets. If P not norm-bounded, divide by a common rational scale >=norm beforehand, choose relative additive tolerance after scaling, and undo the known factor.

## 2. Ordinary rational bit implementation

Suppose P has entries of ordinary rational height at most B bits, not compact exponents. Each principal characteristic polynomial can be computed exactly via the first |S| traces of powers and Newton identities. This takes polynomially many rational operations of polynomial bit height: clear a common denominator of polynomial bits in n,B, powers of the resulting bounded integer matrix have ordinary bit sizes polynomial in n,B and power length <=n. Newton's identities use only divisions by integers <=n, or standard exact characteristic-polynomial arithmetic. The normalized derivative coefficients are rational with polynomial height. Eligibility is an exact sign/zero test. For a rational isometry U, simply construct P=I-UU^T exactly; there is no irrational complement computation.

For eligible Q of degree d, product of positive roots |Q(0)| is a nonzero rational of polynomial bit height. Since all roots <=1, each is >=|Q(0)| >=2^(-H) for polynomial H. The number of bits needed to approximate x^(-z) additively to eta/(2nd) on this interval is polynomial in n,B,log(2+eta^-1), because derivative <=z 2^((z+1)H). Classical exact polynomial gcd/square-free decomposition and rational real-root isolation (Sturm intervals) with multiplicities give dyadic enclosures of this accuracy; use ordinary polynomial-bit subresultant/standard real-root isolation algorithms, not naive exponential coefficient growth. For a fixed rational z=a/b, monotone bisection of y^b x^a=1 gives enclosing rational value bounds in polynomial bits. There is no need to compare sums of radicals *exactly*. Take eta=1/10; the additive cost is absorbed in all preceding order bounds because every nonempty selected inverse power sum is at least one after adding/subtracting the forced unit labels. For 0<p<2 use z=p/2. This obtains the main complete nuclear and all fractional upper orders constructively. For p=2 the reciprocal coefficient formula is exact rational (the z->1 limit).

## 3. Simultaneous spectral/Frobenius descent

In the isometry case, use the same Q_S, and the explicit rational t0, alpha0 >0 selected in the main proof. For any ell=m-r, d=n-m>0, s=n-r, Phi=d(m+1)/(ell+1), use

    alpha0=1/(4 Phi),
    t0=max(1/(2 Phi), ell²/(8(s m+r d))).

Both lower choices of t0 are valid half-minimum-root lower estimates by reciprocal trace and rationalized MSS root bound; take the larger. If ell=0 the second term is zero. Then Q_[n]+alpha0 Q'_[n] has every root >t0, as in the main proof. Every convex combination of sibling Q_S is real-rooted by principal deletion interlacing and derivatives, and f->f+alpha0 f' preserves real-rootedness. Thus an eligible child with transformed least root >t0 exists by the same interlacing argument. It can be found with ONLY integer/rational signs: for a degree-d monic real-rooted P(x), every root >t0 iff all coefficients of (-1)^d P(t0-x) are strictly positive. Forward implication is literal product of (x+positive), converse because a nonnegative real root (including zero) contradicts strict coefficients. Apply exact Taylor coefficient shifts to P=Q_i+alpha0 Q_i' and scan children. A transformed least root >t0 implies all roots of Q_i are >t0, so no child search through rank-deficient completions. Final J simultaneously satisfies lambda_min(H_J)>t0 and tr H_J^-1<=4 Phi, by the shifted barrier identity from the main proof. Return I=[n] minus J. This is a deterministic ordinary polynomial-bit algorithm attaining the simultaneous p>=2 orders in the main theorem, not an optimal-runtime claim.

## 4. Prior and reproduction scope

Direct [Li–Jegelka–Sra NeurIPS 2017, Theorem 2 and derandomization](https://proceedings.neurips.cc/paper/2017/file/18bb68e2b38e4a8ce7cf4f6b2625768c-Paper.pdf), and [Kozyrev–Osinsky 2610.08576v1 §4](https://arxiv.org/html/2610.08576v1) already use characteristic coefficient conditional expectations and deterministic reverse deletion for Frobenius selection. Their 2026 efficient algorithms are much faster than the polynomial upper bound here. [Cai–Xu–Xu 2303.07984v2](https://arxiv.org/abs/2303.07984) uses interlacing in a different column approximation spectral objective. We credit all these mechanisms, as well as MSS root methods cited in the main proof. The contribution here is deterministic fractional inverse trace risk bounded by the **average polynomial's fractional root sum** via positive log mixture, including actual polynomial bits; the complete worst-case nuclear result and ordered Gaussian lower do not derive from the prior Frobenius selection. Fresh direct searches December 26 for inverse nuclear/Schatten fractional selection and volume derandomization found no same objective and bound. The exact checker evaluates positive weight and singular-child omission, actual polynomial descent with certified nuclear root enclosures, repeated roots, and simultaneous spectral/Frobenius signs on rational PSD projections, plus arbitrary PSD inputs. Analytic Jensen/integral inequalities are proved above, not inferred from fixtures.
