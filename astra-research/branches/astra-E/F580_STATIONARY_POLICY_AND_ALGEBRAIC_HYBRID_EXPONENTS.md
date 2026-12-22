# F580. Simultaneous stationary optimum and algebraic rates for homothetic macros

Corollaries of exact homothetic threshold theory F579, with the same finite phase graph, integer microscopic base shifts k>=1, macro maps theta_child↦(P theta_child)^(1/m), and P≥C^(m−1) (volume-conserving or more expensive macros). Take rational B,C and rational/algebraic B^f, and algebraic bases for any exogenously known terminal/floor exponents; root of ordinary field algebraic operations, not an assumption of rational exponents. As always these are paid no-sharing exponents for specified exact inputs, not the unrestricted MM exponent.

## 1. One fixed policy attains every phase exponent simultaneously

An outcome p_s is the exponent, not necessarily an O(n^p_s) bound with uniform constant (a critical policy can carry a polylogarithmic factor). We show a policy with one action/stop per phase simultaneously has these exponents, so arbitrary adaptive mixing along sizes is no better **in this homothetic subclass**. Macro recursion is evaluated under the same policy in its child phases.

Let the true phase levels be p_1<...<p_r≤c. For each level p<c take the set S_p of all phases with p_s≤p. At that threshold use the macro prices evaluated with **true** target exponents. In F579's microscopic test, for every s∈S_p some closed reachable policy with rho≤1 exists. Scale all these row weights simultaneously by 1/lambda, lambda>1. Each such reachable policy then has rho<1; thus all s∈S_p are bounded coordinates of the same capped row polyhedron and finite in common value iteration. On the finite-limit subset choose minimizing rows simultaneously; they constitute a single closed policy with rho<lambda and including S_p. Let lambda↓1, passing to an identical finite subset and row policy by finite choice. The limiting policy remains closed and has rho≤1. Any phase in its subset is actually in S_p by F579 sufficiency, which evaluated all macro floors with true exponents (the preliminary proof can use optimal implementations for those outgoing groups). This proves existence of a single admissible row choice on all S_p achieving the threshold.

Now retain only the rows for the current equal-level class; previously chosen rows for strictly lower classes stay unchanged. A microscopic edge cannot point above the current level, by closure in S_p. Its within-level diagonal blocks still have rho≤1 at p. A macroscopic group whose floor is admissible at p<c can only read a phase with strictly lower exponent, since
```
p_child ≤ m p−log_B P ≤ c−m(c−p)<p.
```
Thus chosen implementations for macro targets are already valid at their true exponents. Induction over the levels, with the same (p+delta)-weighted upper bound used in F579, proves the fixed composite policy attains the level in every phase. The exponent cannot be lower than the unrestricted within-palette optimum. In the p=c class choose the classical stop; it attains its exact threshold and does not change any lower-class computation. Arbitrary anisotropic policies or upward macro threshold maps are not covered by this argument.

## 2. B^(p_s) is algebraic; finite symbolic candidates

Fix this common policy and any s with p_s<c. In its microscopic reachable graph, all macro targets have strictly lower exponent than their corresponding action's phase. There is a finite list of stationary rates at the current stage:
- positive critical bases from rho(M_C(theta))=1 for microscopic SCCs C reachable from s;
- explicit stop/floor bases;
- bases (P*theta_t)^(1/m) of macroscopic outgoing groups, with already known lower phase exponent base theta_t.

For a fixed policy validation by (p+delta)-weighted induction shows the exponent is at most the maximum of these rates (include B^f if needed). The same statement can be applied to all reachable SCCs simultaneously by the spectral radius of their block-triangular matrix and treating the macros/stops as already priced terms. Conversely if all these rates were strictly less than the true p_s, this upper proof for the very same fixed policy on reachable phases plus its already priced macro children would give a strictly smaller exponent, contradiction. Therefore theta_s=B^(p_s) is attained by one rate in this list. Characteristic roots come from
```
det(I−M_C(theta))=0,
```
where M entries are integer polynomials in 1/theta. This determinant is not identically zero because M(theta)→0 as theta→infinity. If K is the largest microscopic shift, clearing denominators gives an integer polynomial of degree at most K*|C|. Acyclic one-state empty SCC contributes no root. Macro inheritance has polynomial theta_s^m = P theta_t. Induction over at most number of phases h ordered levels proves algebraicity. A conservative degree bound if max m=M and all opaque stop/floor degrees≤D_0 is max(D_0,K h)*M^(h−1), also include degrees of C,B^f in D_0. This is a per-rate algebraic degree bound, not an efficient size bound for enumerating all values.

An in-principle exact symbolic algorithm therefore enumerates the finite list of positive roots in [B^f,C] for all microscopic policy principal block determinants (exponentially many is acceptable for this structural assertion), includes opaque stop/floor bases and C,B^f, and closes these candidate bases under all macro maps through h−1 iterations retaining only values in [B^f,C]. The resulting sorted finite list includes every theta_s. Pick rational test points between adjacent distinct candidates and use the exact F579 oracle to locate theta_s (monotonicity decides which interval endpoint must be its value; outer endpoints included). Algebraic equalities and isolating intervals can be checked with standard univariate root isolation. This is an upper complexity bound by enumeration, not a practical implementation beyond small portfolios. F579 itself avoids policy enumeration for any given rational threshold.

Example F578: solve B pure Strassen by theta_B−7=0; the one-way A exponent is the algebraic root theta_A²−56=0. In the feedback fixture no theta<c is feasible, and both theta=8. Both agree with all 422 exact threshold and finite physical fixture checks. This theorem concerns the exact base of the exponent: p_s=log_B(theta_s) itself need not be algebraic.
