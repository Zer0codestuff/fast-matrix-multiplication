# Dimension-resolved sharp least-squares failure under rank-matched OSI

26 December 2026. A separate companion to the [rank-matched OSI relative-accuracy proof](../rank-matched-accuracy-and-svd-obstruction/README.md). It uses the same real exact-arithmetic model, the same source definitions, and the same algorithms, not an altered sketch. New result resolves the least-squares tail at EVERY prescribed dimension r, not only after maximizing over r. Also strengthens the upper for rangefinder (no claimed matching all-r SVD lower).

Let alpha=1-epsilon>=1/2, delta<=epsilon and t∈(0,1]. For full-column-rank least squares with r unknowns and arbitrary RHS count, over (r,alpha,delta)-OSIs and fixed inputs, the worst-case probability of squared Frobenius residual ratio >1+t is

    Theta(min(1, epsilon min(1/t,sqrt(r/t)))).                 (A)

For a general delta, the upper is min(1,delta+C(epsilon+delta)min(1/t,sqrt(r/t))). The same upper holds for the ordinary rangefinder and the rank-r approximation inside its range. This companion does not claim matching rangefinder failure for all r. The LS lower is exact global injection (delta=0), with a single RHS. At fixed r and t of order epsilon, the failure is order sqrt(r epsilon) until r epsilon exceeds one, not O(epsilon). Together with the main SVD lower this completes the small-failure distinction after Workshop 5.1/5.2 at prescribed LS dimension.

## 0. Prior and scope

Same current primary comparison as the main proof: [Townsend–Wang, arXiv:2604.10215v2](https://arxiv.org/html/2604.10215v2) Theorem5 already proves rank-one global-injection counterexamples and their small-threshold parameter adaptation yields rank-one failure order epsilon/sqrt(t). Their Prop6/8 use augmented-space injection. The [Simons Workshop note, arXiv:2602.05394v3 §5.1](https://arxiv.org/html/2602.05394v3) asks about relative error and small failure. Today's precise rank-dependent upper below uses only rank-r injection and isotropy, and the matching interpolation for every r extends the rank-one construction without novelty claim for its already known endpoints. No new sparse embedding law, numerical precision implementation, or arithmetic exponent. Fresh 2025–26/GitHub searches in main gate found no equal-scope rank-resolved tail law.

## 1. Dimension-dependent upper from isotropy and scalar deficit

For every fixed unit x, E x^T S x=1 and Pr(x^T S x<alpha)<=delta, since x extends to a fixed rank-r space. Write X=x^T S x>=0. Then

    E|X-1| <= 2 E(1-X)_+ <= 2(epsilon+delta).

The first is equality by mean one; second separates X>=alpha from X<alpha. For fixed perpendicular unit vectors q,y, apply this to (q+y)/sqrt2 and (q-y)/sqrt2; exact polarization gives E|q^T S y|<=2(epsilon+delta). By homogeneity this bounds any fixed y perpendicular to the leading frame Q, scaled by ||y||. No bad-event conditioning.

On the same leading event E with M=Q^T S Q>=alpha I, the actual transfer g=Q^T S y obeys ||M^-1 g||<=||g||/alpha. For a uniform independent unit u∈R^r,

    E_u |u^T g| = c_r ||g||,             c_r >= c/sqrt(r).

For the last bound, E u_1²=1/r and E u_1^4=3/(r(r+2)) (elementary rotational sphere moment or normalized Gaussian), so the Paley-Zygmund inequality applied to u_1² yields an absolute probability above half its mean, and thus the asserted first moment. Apply the fixed-pair polarization expectation to q=Q u and integrate over u, obtaining

    E[1_E ||M^-1 Q^T S y||] <= C sqrt(r)(epsilon+delta)||y||.

This proof applies to arbitrary fixed y, not a trailing direction chosen from S.

For finitely many fixed perpendicular y_j and fixed nonnegative weights w_j with sum w_j||y_j||²=1, put Z=[sqrt(w_j) 1_E M^-1 Q^T S y_j]_j (set Z=0 off E). Let independent fair signs z_j form a combined vector y=sum z_j sqrt(w_j)y_j. Conditional on the entire sketch the Rademacher sum of columns of Z has

    E_sign ||Z z||²=||Z||_F²,
    E_sign ||Z z||^4 <=3||Z||_F^4.

Expand the square of the norm and use independence and |<Z_i,Z_j>|²<=||Z_i||²||Z_j||² for the fourth bound. Paley-Zygmund gives E_sign||Z z||>=c||Z||_F. Meanwhile E_sign||y||²=1 even if the original y_j are not orthogonal, so E_sign||y||<=1. Integrate the preceding fixed-y estimate, yielding E||Z||_F<=C sqrt(r)(epsilon+delta).

The exact LS residual identity and rangefinder analytical rank-r candidate from main §2 bound the relative squared excess by ||Z||_F² on E, with weights normalized by the optimal residual/tail energy. Markov at sqrt(t) gives failure <=delta+C sqrt(r)(epsilon+delta)/sqrt(t). Combining with the independent main upper delta+C(epsilon+delta)/t proves the asserted minimum. At zero optimum error, injection gives exact reconstruction as in the main. No union on the number of RHS or tail directions.

## 2. Matching lower at each r

Fix A=[I_r;0], b=e_(r+1), alpha=1-epsilon. Define P= min(1/4, c epsilon min(1/t,sqrt(r/t))) with sufficiently small absolute c>0. Choose scalar a>0 for top spike variance and d>0 for tail variance:

    z = min(1,sqrt(r t)),   a=alpha z,
    d=2t(alpha+a)^2/a.

On an event of probability P, pick j uniformly in [r] and a fair sign s, and add v v^T to alpha I, with v=(sqrt(a)e_j,s sqrt(d)). On the complement add the deterministic diagonal

    [epsilon I-P diag(a/r,...,a/r,d)]/(1-P).

This diagonal is PSD. Indeed if r t<=1, a/r<=sqrt(t/r) and d<=8 sqrt(t/r); if r t>=1, a/r<=t and d<=8t. In either case P times each diagonal mean <=epsilon/2 for small enough c. The Gram mixture has E S=I and S>=alpha I on every outcome. Choose Omega the PSD square root, so the exact-real sketch has zero injection failure at every dimension. All inputs are fixed beforehand; the Gram square root is only an existence witness.

On a bad event the true sketched LS coefficients have exactly one nonzero entry x_j=s sqrt(a d)/(alpha+a), with x_j²=2t. Hence squared true residual 1+2t>1+t for each such outcome; on the other event the exact minimizer is zero. Its failure probability P is of order the lower in (A). For delta<=epsilon and t<=1, the additive delta in the upper is dominated by the stated order, completing the equality. This sharp law contains the rank-one threshold obtained by tuning the earlier Townsend–Wang example and the high-r saturated example in the main proof. No claim that the analogous untruncated rangefinder has matching lower at every r.

## 3. Exact regression and limits

The finite rational controls verify polarization, fourth moment of literal sign sums incl nonorthogonal banks, exact Gram-mixture isotropy and actual sketched LS solutions across low-r and saturated regimes, and algebraic probability/positivity guards. They supplement the proof; do not certify every random law or numerical speed.
