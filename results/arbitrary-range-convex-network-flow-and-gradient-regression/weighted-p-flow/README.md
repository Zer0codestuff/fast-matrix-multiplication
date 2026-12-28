# A condition-independent range compiler for high-accuracy weighted p-norm flows

December 28, 2026. **Theorem.** On an arbitrarily oriented finite undirected graph, with m positive edge weights w_e, arbitrary real vertex demands b summing to zero on each component, and any fixed 1 <= p < infinity, one can produce a signed flow f with EXACT divergence B^T f=b and

    F(f)=sum_e |w_e f_e|^p <= (1+epsilon) min_{B^T h=b} F(h).

There is no dependence on the largest/smallest weight, demands, optimal nonzero edge flows, or condition number. The range compiler takes O_p(log(m/epsilon)) stages, each sorting/preprocessing or working on O(m) actual edge incidences, plus independent bounded-range ordinary weighted-power flow calls whose TOTAL unpadded size per stage is O(m). All their data are bounded by (m/epsilon)^{O_p(1)} except one positive regularizer coefficient of bit length O(log(m/epsilon)log m), and all accuracy targets have O_p(log(m/epsilon)) logarithmic size. Using Chen–Kyng–Liu–Peng–Probst Gutenberg–Sachdeva (CKLPS), JACM 2025 Theorem 8.14 (arXiv:2203.00671v2 Theorem 10.14), the resulting arithmetic work is m^{1+o(1)} with high probability for every fixed inverse-quasipolynomial accuracy regime log(1/epsilon)<=log^C(2m), C fixed. Isolated vertices cost linear input work. For every fixed p>1, the actual primal-dual certificate below makes the algorithm Las Vegas in the same regime. Exact-real elementary arithmetic and evaluation of the fixed scalar powers are meant; the small calls can use rounded short data. This is not a near-linear bit algorithm on arbitrary-spread exact input or a directed nonnegative/capacitated-flow assertion. The black-box reduction applies to any epsilon>0; the stated almost-linear instantiation uses precisely the accuracy range of the cited high-accuracy solver.

**Direct priority gate.** CKLPS [JACM 72(3), 2025](https://www.research-collection.ethz.ch/server/api/core/bitstreams/fde5f32f-4856-4bb7-b349-408834ef573a/content), Theorem 8.14, proves m^{1+o(1)} additive accuracy for bounded quasipolynomial demands and coefficients, including edgewise sums of powers of polylog order. [arXiv:2203.00671v2](https://arxiv.org/pdf/2203.00671v2), Theorem 10.14, is the preprint version. We use this theorem as a black box, not a new bounded-data solver. Bernstein–Probst Gutenberg–Saranurak [arXiv:2101.07149](https://arxiv.org/abs/2101.07149), FOCS 2021, already obtained weighted p-flow with approximate demand satisfaction and inverse-polylog accuracy, not the exact-demand high-relative arbitrary-range theorem here. Adil–Bullins–Kyng–Sachdeva [ICALP 2021](https://doi.org/10.4230/LIPIcs.ICALP.2021.9) give high-relative weighted p-solvers with m^{1+o(1)}+n^{4/3+o(1)} work for their stated p and accuracy regime; their graph sparsification/iterative refinement is credited. Végh [arXiv:1110.4882](https://arxiv.org/abs/1110.4882) gives strongly polynomial quadratic mincost flow, not near-input general powers. [arXiv:2612.21496](https://arxiv.org/pdf/2612.21496), December 2026, has near-linear integral maxflow/mincost with logarithmic magnitude dependence; its explicit piecewise-linear expansion is not a general smooth weighted-power arbitrary-range solver. Direct arXiv/GitHub/2025–26 searches did not locate an equal-scope range-free exact-demand relative result. Novelty is a bounded primary-literature assessment, not an absolute precedence guarantee. No ordinary MM exponent, finite-word matrix inversion or measured hardware claim.

## 1. One minimum spanning forest, and physical quotient windows

Delete isolated zero-demand vertices and handle loops separately (optimal loop flow is zero; quotient loops below are still allowed). If b=0, return zero. Otherwise the optimum is positive and attained by coercivity on the feasible affine space. Build a minimum spanning forest T using the weights w_e, orient its edges consistently, and initialize f^0 as the unique forest flow of demand b (zero off T). The bottleneck property is exact: every tree edge on the fundamental route of e has weight <=w_e, and T restricted to edges of weight <s spans every connected component of the graph restricted to those edges, for EVERY real threshold s. Equal weights use a fixed tie-breaking order. For any feasible comparator h, routing h_e on its tree path yields f^0; the triangle and Holder inequalities give

    ||W f^0||_p <= sum_e m^{1/p}|w_e h_e|
                 <= m ||W h||_p.                               (1)

Thus an initial objective ratio at most m^p is available without a magnitude search.

Fix 0<epsilon<=1/2, m>=2 (the finite smaller cases are immediate), C_p=p 2^p, zeta=epsilon/100, and Lambda=10^4(1+C_p)m^3/epsilon. Sort the weights. Greedily let sigma_k be the smallest unassigned weight and assign to band k all remaining weights in [sigma_k,Lambda sigma_k). Hence sigma_(k+1)>=Lambda sigma_k, with arbitrary large gaps permitted. Construct window E_k of original edges whose weights lie in [sigma_k/Lambda,Lambda sigma_k). The upper band lies in E_k; only the immediately preceding band can also occur. Same-parity windows are disjoint, and the total size is at most 2m. Let G_k be the graph obtained by contracting the components of edges of weight strictly below sigma_k/Lambda and retaining precisely E_k, with parallel edges and possible loops. Only the endpoints of E_k are represented. Compute all quotients by a sorted incremental union-find scan, adding cheap edges once; recording the labels of each retained incidence costs O(m log(2m)) operations. The underlying T and all windows are independent of iterates. No scanning through vacant logarithmic levels, no numerical exponent extraction, no search in the input weight range.

At a current feasible f put R=||W f||_p. For local window k use actual signed correction variables z_e, whose physical change is d^k_e=(R/sigma_k) z_e on E_k, zero elsewhere. Require z to be a circulation on G_k (zero net divergence including zero loop columns). Write C_k(z)=sum_{e in E_k}|a_e z_e+b_e|^p, where a_e=w_e/sigma_k in [1/Lambda,Lambda) and b_e=w_e f_e/R in [-1,1]. These are the ACTUAL normalized cost terms of the trial flow on those edges. We will solve, to small additive accuracy,

    min_{div_{G_k} z=0} C_k(z)+sum_{e in E_k}(|z_e|/(4m))^q,   (2)

where q>=2 is an integer with 2m 2^{-q}<=zeta; take the least such q by doubling. This is not a constraint on the real optimum, but a soft cap ensuring the returned physical correction can be repaired on cheap edges at tiny cost.

## 2. Why some parity gives a constant-fraction global improvement

Let f* be an exact optimum for analysis only and h=f*−f. Its original divergence is zero. Orient each nonzero h edge in its sign direction. The resulting nonnegative circulation decomposes into directed simple cycles with positive amplitudes gamma, each removal zeros at least one edge. All cycle contributions on an edge have the SAME sign and add to |h_e|. This standard decomposition is never computed by the algorithm.

Assign every cycle to the band k containing its maximum-weight edge, choosing one maximum edge for charging. Keep its contributions only on E_k (discard the edges of weight <sigma_k/Lambda). The projected contributions form a literal quotient circulation because discarded edges lie in the contracted components; retaining a loop causes no divergence. Let d_k^* be their sum on E_k. Summing them gives h minus an omitted vector e0. Charge each cycle's gamma*w_max to its chosen maximum edge; by sign-consistency the total is <=sum_e w_e |h_e|. Each omitted edge has weight <w_max/Lambda and each cycle length <=m, so

    ||W e0||_p <= m^{1/p}/Lambda * sum_e w_e |h_e|
                <= m/Lambda ||W h||_p <= 2m R/Lambda.          (3)

For any one band, the sum of its cycle amplitudes is at most sum of |h_e| on their chosen top edges, hence <=2m R/sigma_k. In particular every d_k^* has local normalized coordinates |z_e^*|<=2m. The total comparator penalty across all windows in (2) is therefore <=2m 2^{-q}<=zeta.

For a real convex scalar cost phi, increments v_1,...,v_l of the same sign satisfy
    sum_i [phi(x+v_i)-phi(x)] <= phi(x+sum_i v_i)-phi(x).
Indeed the increment of a fixed positive length is nondecreasing in the base point, and the negative direction follows by reflection. Apply coordinatewise using the sign-consistent cycle bank. With G=F(f)−F(f*) and the scalar bound (a+r)^p<=a^p+C_p r for 0<=a<=1,0<=r<=1, we obtain from (3)

    sum_k [F(f+d_k^*)−F(f)]
      <= F(f+h−e0)−F(f)
      <= −G + (2 C_p m/Lambda) F(f).                           (4)

The local solver below gives physical d_k, each with C_k(z)<=C_k(0) and the true primary cost no worse than (2)'s best plus additive errors (or takes zero if better); summing all these local errors plus comparator penalties costs <=2 zeta F(f). Thus

    sum_k [F(f+d_k)−F(f)] <= −G+(2zeta+2C_p m/Lambda) F(f).     (5)

Compute both parity sums of the actual local objective changes and choose the smaller one. Since windows in the same parity are disjoint, combining all selected d_k gives the actual vector g=f+sum d_k with
    F(g)<=F(f)−G/2+(zeta+C_p m/Lambda)F(f), and F(g)<=F(f).

This is a nontrivial use of sign-consistent cycle decomposition of the OPTIMAL CORRECTION, not of independent arbitrary tree cycles, whose cost may cancel.

## 3. Exact physical demand repair, only one global tree sweep

The computed local normalized coordinates satisfy |z_e|<=8m. A single d_k has divergence zero on each cheap component because its quotient circulation was exact. Therefore the unique global T flow t_k of divergence −B^T d_k is supported ONLY on T edges of weights strictly below sigma_k/Lambda, by the threshold bottleneck property. For any tree edge, its flow is the cut sum of that demand, so |(t_k)_e|<=sum_{a in E_k}|d^k_a|<=8m |E_k| R/sigma_k. Hence

    ||W t_k||_p <= 8m^{1+1/p}|E_k| R/Lambda.

The selected parity has sum |E_k|<=m. By linearity the sum of repairs is exactly the ONE tree flow t with divergence −B^T(g−f), computed by a single bottom-up sweep; there is no per-window scan of a large cheap component. Triangle inequality gives ||Wt||_p<=8m^3 R/Lambda. Actual f_new=g+t is feasible exactly, with

    F(f_new)−F(g) <= (8 C_p m^3/Lambda) F(f),
    G_new <= G/2+(zeta+ (C_p m+8 C_p m^3)/Lambda) F(f)
          <= G/2+(epsilon/50)F(f).                             (6)

If desired keep the old flow if it has lower actual cost. On all good local calls the same bound still holds because taking min cannot worsen the gap; on failures the actual check never increases cost or violates demand. Since F(f)=F*+G, (6) yields G_new <=0.51G+epsilon F*/50, for epsilon<=1/2. With (1), O(p log(2m)+log(2/epsilon)) iterations reach G<=epsilon F*. The stringent cost and feasibility claims include arbitrary input demand cancellations and arbitrarily large gaps between consecutive weight bands.

## 4. Small-data ordinary-flow implementation (no capacitated/nonsigned oracle needed)

Write c_e=b_e/a_e; |c_e|<=Lambda. In each window represent (2) by splitting every oriented quotient edge u->v into u->s_e->v. Give first segment flow z_e and cost (|z_e|/(4m))^q; second flow z_e+c_e and cost a_e^p |z_e+c_e|^p. Prescribe the divergence of the explicit feasible baseline pair (0,c_e) on each split edge, adding these demands over all edges. Under net outflow this means +c_e at s_e and −c_e at v. Subtracting the baseline leaves the same correction z_e on BOTH segments, with zero divergence, so its original quotient correction is exactly a circulation. The bijection remains valid on quotient loops, which become two opposite arcs with an intermediate vertex. This is precisely an ordinary signed edgewise power-flow instance. Its demands <=m Lambda, power q=O(log(m/epsilon)), positive coefficients no larger than Lambda^p; the regularizer is a known rational with logarithmic bit length O(q log m).

To avoid treating arbitrary real bank coefficients as small encodings, round c_e and u_e=a_e^p to short dyadic grids. The normalized input magnitudes are bounded by Lambda and Lambda^p. Choose the grid sufficiently fine that for every |z_e|<=8m, the true vs rounded primary cost per edge differs by <=zeta/(100m); for example the mean-value bound on |z+c|^p on |z|<=8m, |c|<=Lambda+1 allows a grid width <= zeta/[1000m(1+C_p)(10m+10Lambda)^{2p+2}]. This also allows the positive coefficient to remain nonnegative. Rounded values give the same physical correction constraint (div z=0) using their own exact baseline divergence. The rounded objective at zero is <=1+zeta/100. Invoke the cited bounded-range solver with additive accuracy <=zeta/(100m); any successful output has penalty per edge <=2, hence |z_e|<=4m*2^{1/q}<=8m. All checks on the true physical cost and cap are now valid. Compare with z=0 and keep the better true primary cost. For successful solves the primary cost is at most the unrounded comparator plus its penalty plus (2|E_k|+1)zeta/(100m) per solver. Each original edge occurs in at most two windows, so the aggregate rounding errors are <=4zeta/100, the additive solver errors <=zeta/100, and the total with comparator penalties <=2zeta, as used in (5).

The small call's exact quotient circulation follows from exact prescribed demands and the literal split-bank identities. One may enforce it in a rational readout by summing cycle corrections or correcting the tiny numerical divergence on a quotient spanning forest; if such a finite-word model is required, use a sufficiently fine polynomial grid and exact residual checks before accepting, with its extra accuracy allowance. The main theorem uses the exact-feasibility statement of CKLPS Theorem 8.14, no approximate demand promise. Repeat independent calls and take the best certified feasible bounded output (including zero) to make all successful-call guarantees simultaneous with high probability. No oracle output violating feasibility or |z|<=8m is used.

Data are short in the GLOBAL m and epsilon. For small local graphs, pad by a zero-demand hanging tree of L=ceil(exp(sqrt(log(2m)))) new edges of unit cost (forced zero), or disconnected zero-demand edges. This costs subpolynomial overhead and ensures log(2m)<=O(log^2(local padded size)). Every component may be treated independently, padding its nonempty edge set if needed. If epsilon>=exp(-log^C(2m)), all coefficients, demands, inverse regularizer coefficients and requested additive errors have quasipolynomial ranges in the padded local size, and q is polylogarithmic. CKLPS Theorem 8.14 therefore applies; additive target can be made smaller than exp(-log^{C'}(local size)) for a fixed sufficiently large C'. Summed padded sizes <=O(m L) and summed work m^{1+o(1)}, including logarithmic repetitions to make each call failure polynomially small in GLOBAL m. Preprocessing, exact repairs and objective evaluation take O(m polylog(m/epsilon)) arithmetic operations. This is a true sparsity-bound range compiler, not a factor proportional to the number of bits in the original positive weights or demands.

## 5. Optional verified dual certificate for every fixed p>1

Use the conventional primal objective P(f)=F(f)/p and let r=p/(p−1). At its minimizer f*, u*=Wf*, v*=sign(u*)|u*|^{p−1}; stationarity on the affine feasible space gives Wv*=B x* for real vertex potentials x*. Put v=sign(Wf)|Wf|^{p−1}. If F(f)−F*<=tau F(f), the Fenchel–Legendre Bregman identity and the standard scalar power uniform convexity inequality give

    ||v−v*||_r <= A_p R^{p−1} tau^{1/max(2,r)}.                (7)

For completeness, write phi_s(y)=sum|y_i|^s/s. D_{phi_r}(v*,v)=D_{phi_p}(u,u*)=(F(f)−F*)/p by stationarity. For r>=2, the scalar Bregman gap controls c_r |x−y|^r by integrating the second derivative on the segment (minimum over the starting base on a fixed unit-length segment is positive). For 1<r<2 it controls (r−1)|x−y|^2/[2(|x|+|y|)^{2−r}], with the zero-cell convention. Holder sums this last lower bound into c_r ||v−v*||_r^2/(||v||_r+||v*||_r)^{2−r}. Both norms are <=R^{p−1}, proving (7). No assumption on minimum coordinate or singularity.

Integrate the ACTUAL edge values (Wv)_T on the same minimum-weight forest to get x, so B_T x=(Wv)_T (one potential root zero per component). Let vhat=W^{-1}Bx. On any non-tree edge, vhat−v* is a signed sum of (w_t/w_e)(v_t−v*_t) along its tree path. The bottleneck and Holder bounds give ||vhat−v*||_r<=m||v−v*||_r, exactly as (1). For small enough tau, these norms are all O_p(R^{p−1}). The explicit dual function is

    D(x)=b^T x − ||W^{-1} Bx||_r^r/r.

It always certifies D(x)<=P*. Since b^T x=<u*,vhat>, the true dual gap P*−D(x)=D_{phi_r}(vhat,v*) is bounded above by A'_p m R^p tau^{1/max(2,r)} using the mean-value gradient bound on this fixed-radius r-ball. Choose tau=(epsilon/(C'_p m))^{max(2,r)} with sufficiently large fixed C'_p. The preceding theorem at accuracy tau makes P(f)−D(x)<=epsilon P(f)/2 on its success event. Check exact feasibility and the aggregate dual inequality P(f)<= (1+epsilon)D(x) (which follows from that stronger bound for epsilon<=1/2). On success this is an actual valid certificate for the requested relative objective, not a check of a surrogate cost. Restart otherwise. Good runs occur with probability at least 1/2, so expected work is the same almost-linear bound, even though no local call's optimality was itself tested. The tightened tau remains inverse-quasipolynomial for fixed p>1. No p=1 Las Vegas or exact symbolic optimum claim.

## Reproducible scope

The exact verifier exercises actual rational oriented graphs, literal thresholds, minimum spanning forest routes, signed-cycle comparator partition, physical quotient incidence and repairs, shifted split-edge flows, soft caps, the scalar descent inequality and actual primal/dual certificates. These are finite algebraic controls; the uniform theorem is the proof above, not statistical simulation or a benchmark of the cited flow implementation.
