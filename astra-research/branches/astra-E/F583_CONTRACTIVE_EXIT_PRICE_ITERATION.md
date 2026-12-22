# F583. Contractive macro-exit price iteration with certified convergence

A constructive consequence of the micro/macro pressure theory: freeze all macro exit prices, solve only the microscopic routing, then update the exit prices. For uniform geometric contraction this is a genuine contraction on the whole exponent profile. It works for upward and cyclic price-threshold feedback that invalidates F579's recursive threshold descent. In the homothetic rational-base case each inner solve uses exact finite row LPs and bisection; the number of outer sweeps to prescribed error is explicit. Still a result for a specified paid exact stencil catalogue, not an unrestricted new matrix multiplication exponent.

## 1. Exact finite homothetic price operator

Fix a finite homogeneous ray model as in F581 with macro shrink alpha_e≤alpha_bar<1, unknown target exponent vector p. For any proposed vector v, give each macro group e a **frozen opaque price** b_e(v)=beta_e+alpha_e v_target. The microscopic model then becomes a pure paid-recursion graph with phase-specific known exits. Define T(v) as its optimal phase exponent vector; it can be computed without recursing on macro thresholds.

For any stationary microscopic row policy, its frozen price at s is the maximum of all reachable microscopic SCC critical prices, known stop/floor prices, and the exposed macro prices b_e(v) on reachable rows. This follows either from F581 with the macros treated as known costs, or from Perron comparison/weighted induction on the fixed policy. The minimum over these policies for each s is exactly T_s(v), with a policy simultaneously attaining all minima (F581/F582 without unknown macros). Thus the finite maxima and minima give
```
v≤w  => T(v)≤T(w);
||T(v)−T(w)||_infty ≤ alpha_bar ||v−w||_infty.
```
The map sends the interval [f,c] (face lower versus classical upper) into itself: opaque prices come from exact paid group products, and replacing only each group child's cost by a surrogate at least its max-face remains a valid flattening lower bound for the whole traversal. Equivalently all true stencil identities have sum of constituent max-face bounds at least the root max-face; prices above that bound do not invalidate it.

The true price p is T(p). One route is the exact characterization F581. For every policy, freezing at its actual macro-target prices gives the same state exponents by the log-linear LP, and the globally optimal stationary policy has price p. If a different microscopic policy had T(p) strictly smaller somewhere, its own frozen map T_pi satisfies T_pi(p)≤p and yields a true coupled price equal to the fixed point of T_pi (same log-LP or the contractive argument), no higher than T_pi(p). That contradicts global optimality. Alternatively use the surrogate lower/upper induction without already knowing stationarity: insert the true exponent p as the actual macro prices, and compare the paid approximate macro cost with n^(b_e(p) ± epsilon) on all large sizes, shrinking rounding errors by the weighted microscopic induction. Homothetic p can thus be characterized as the unique fixed point.

**Certified numerical algorithm and actual policies.** Set L_0=f, U_0=c. Iterate L_{j+1}=T(L_j), U_{j+1}=T(U_j). Then L_j≤p≤U_j and
```
||U_j−L_j||_infty ≤ alpha_bar^j ||c−f||_infty.
```
When only brackets for each frozen LP solve are produced with coordinate error ≤eta, round L down and U up, and optionally clip each to the previous bracket. The next width is at most alpha_bar times the previous width plus 2 eta; the residual bound is 2 eta/(1−alpha_bar). For fixed micro ratios B^k, rational threshold bases and frozen integer/rational/algebraic macro bases (alpha rational, B^beta algebraic), comparison to a rational test base is exact. Use F579's **local** spectral-radius/row LP regularization at each bisection threshold, without its descendant threshold recursion. Inputs to the next iteration can remain rational bases by directed rounding. This gives O(log(1/epsilon)/(1−alpha_bar)) outer sweeps (and bisection/controlled inner work per sweep), not an unconditional polynomial bit-complexity claim about arbitrary algebraic data.

A policy optimized for frozen prices U_j has actual coupled profile no greater than T(U_j), by monotone policy-specific iteration (it starts with T_pi(U_j)≤U_j and is contractive). Thus it is a useful near-optimal constructive algorithm, not just an exponent number. If current upper profile is inexact and rounded, maintain the supersolution inequality T(U_j)≤U_j by rounding up and clipping to its already valid previous upper bound. An exact common frozen policy may be recovered using the F581/F582 micro-only method, or an epsilon-optimal one via a strict LP bound and associated rows. F582 with a no-improving-block certificate can verify actual exact optimality in finite cases; the rate here does not assert a polynomial number of exact policy changes.

## 2. Arbitrary anisotropic homogeneous profiles: weighted norm contraction

Assume F578's geometric data are positively homogeneous: d_e(x,a) scale-degree 0, group maps T_e scale-degree 1, beta_e scale-degree 1, all stop and known opaque prices degree 1. On the compact section Q=q·x=1 assume the **uniform normalized shrink** Q(T_e(x,a))≤alpha_bar Q(x) for all macro groups. This is stronger than merely strict interior shrink. Continuous homogeneous profiles W with f≤W≤S, restricted to this section, form a complete closed metric set in
```
||W−V||_Q = sup_{Q(x)=1} max_s |W_s(x)−V_s(x)|.
```
Freeze the macro floors beta_e(x,a)+W_t(T_e(x,a)) and solve the microscopic F574/F577 model. These floors are continuous, including when children hit a face. A synthetic cost for every actual external child can be exp(L W(log child/L)), which is ≥ its exact flattening floor; tensor composition then preserves the root face estimate. The resulting frozen micro profile lies in the same complete set and is homogeneous by the scale consistency. Monotonicity follows by comparing those synthetic prices.

**Weighted stability of the microscopic solve.** Compare two systems with identical labelled micro actions and weights, same stops, differing only in known external paid floors, such that |b_a(x)−b'_a(x)|≤E Q(x) uniformly. If u,v are their profiles, then ||u−v||_Q≤E. For one direction suppose there is a positive gap after subtracting E Q, and apply the F574 comparison to upper u perturbed by (E+eps)Q+tau/(R−Q), with tau>0. At its positive doubled gap, any selected lower-admissible outside price b_a(y)≤z satisfies b'_a(x)≤b_a(y)+E Q(x)+o(1), strictly below u_s(x) by the gap and perturbation. Micro children outside the extracted tie block are treated as before. If microscopic shifts vary with x, their weight mismatch is o(1) from F577's doubled estimate. Slope tilt by c q with c>=eps still makes the upper block strictly subcritical under the same positive Lyapunov condition. This contradicts the upper test. Take the small perturbations away and reverse systems. The proof works with group floors individually; a max of them satisfies the same bound. The Q norm is on homogeneous shapes; no claim of nonexpansiveness in an unrestricted unweighted norm on an unbounded domain.

Now |W_t(T_e x)−V_t(T_e x)|≤||W−V||_Q Q(T_e x)≤alpha_bar ||W−V||_Q Q(x), including T_e x=0 by homogeneous zero value. Weighted stability gives
```
||T(W)−T(V)||_Q ≤ alpha_bar ||W−V||_Q.
```
Banach contraction gives a unique fixed profile, equal to F578’s true profile because plugging that profile into its nonlocal floors makes its joint tests exactly those of the frozen microscopic problem. Monotone iteration provides certified geometric brackets on the shape simplex, conditional on solving each frozen microscopic profile (this theorem does not itself give the numerical discretization of those PDE solves). It is a useful separation of the macro coupling from the micro shape problem.

The local theorem F578 still permits strict interior shrink with supremum 1 near faces; this uniform fixed-point rate is not then automatic. Absent macros one solves only one frozen instance. Arbitrarily shaped macro children within a group or general common-subproduct sharing are still outside the model.

## 3. Reproduction

`F583_verify_contraction.py` iterates rational lower/upper frozen prices on generated homogeneous 3-state macro-feedback menus, tests their exact contraction/brackets against 6,912 exhaustive policy LPs, and validates the closed-form physical F581 feedback fixture algebraically in log-price coordinates. These are exact rational tests of the procedure, not finite-size profile extrapolations. Prior scope: standard discounted fixed point is not new (e.g. [Bertsekas and Yu's abstract dynamic-programming methods](https://arxiv.org/abs/1308.3814)); candidate new content is the frozen microscopic **shape** envelope's weighted stability in the branching tensor recursion model and resulting separation/algorithm for nonlinear macro exits.
