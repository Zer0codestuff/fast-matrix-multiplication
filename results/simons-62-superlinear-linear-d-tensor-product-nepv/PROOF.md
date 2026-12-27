# A globally convergent, locally superlinear, linear-in-d Newton method for product-state NEPvs

**Target.** Problem 6.2 of *Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop*, arXiv:2602.05394v3, Section 6.2, equations (18)-(20).

**Companion.** `verify.py` (standard library only) checks the identities, constants and behaviour stated here. It illustrates the proofs and is not used by them.

---

## 0. Results and scope

The problem asks for an efficient algorithm, for the NEPv (20) or an equivalent one, with superlinear local convergence and iteration complexity linear in d.

1. **Formulation (Section 1).** Equation (20) as printed is not equivalent to (19). There are four separate defects, each with an explicit counterexample. Theorem 1 gives a corrected nd x nd Hermitian block-diagonal NEPv A(z)z = lambda z. Its nonzero-block solutions are exactly the critical points of (19), and its eigenvalue is exactly f.
2. **Geometry (Section 2).** On M = (CP^{n-1})^d the Hessian is H = D + O. D is block diagonal and complex linear. Every off-diagonal block is a sum of two real rank-one matrices per ordered pair of terms. The norm and Lipschitz constants of H depend on the interaction degree and not on d.
3. **Algorithm (Sections 3-5).** Algorithm 1 is Newton with a block-diagonally preconditioned CG solver or a structured direct solver, plus a one-line acceptance test.
   * From any start, at most 4 L_1^2 (2a+Delta) d / (d_- eps^2) iterations have gradient norm above eps. This is linear in d.
   * Near a nondegenerate local minimizer it is Q-superlinear, or Q-quadratic, with explicit radius and constants. In a site-wise norm the radius does not shrink with d for uniformly well-conditioned families.
   * The switch between the two regimes is automatic and uses no unknown constant.
4. **Cost (Sections 5-6).** For T interaction terms, one outer iteration costs O(T n^2 + d n^3) plus q_k inner steps of O(T n + d n^2). This is linear in d when T = O(d). With bounded treewidth, or with all pairs coupled through a tensor of bounded rank, the Newton system is solved exactly in O(d poly(n)). The method is then quadratic, with a per-iteration cost independent of k and of conditioning.
5. **Limits (Section 7).** For d^2 arbitrary unstructured pairs, no method whose iteration count is bounded independently of d can have o(d^2) cost in every iteration. Linear cost in d therefore requires O(d) terms or structure. It cannot be achieved uniformly for dense unstructured data.

**What is not claimed.**

* No global minimization. That problem is NP-hard already for n = 2, since it contains Ising spin glasses.
* On sparse graphs of unbounded treewidth, the inner count q_k must grow to infinity for our superlinear rate. It may grow arbitrarily slowly. We do not have a k-independent O(d) bound for that class.
* The PCG count depends on conditioning, which can itself deteriorate with d for particular families.
* Convergence theorems are in exact arithmetic (Section 8).

**Novelty.** Riemannian Newton, truncated CG, sparse elimination and Dembo-Eisenstat-Steihaug forcing are classical. What is specific here is the corrected NEPv, the d-uniform constants, the parameter-free acceptance test with its linear-in-d global count, the colouring bound for the preconditioned spectrum, the structured exact solvers, and the lower bound. We found no published solution of Problem 6.2 in a literature search in December 2026. That is evidence of absence only to the extent of the search.

---

## 1. Audit of (18)-(20) and an exact NEPv

### 1.1 Notation

Normalize |x_i| = 1 and write <A>_i = x_i^H A x_i / x_i^H x_i. Let

  F^_i = F_i + (G_ii K_ii + K_ii G_ii)/2,  E = {(i,j) : i != j, G_ij and K_ij both nonzero},  T = |E|.

F^_i is Hermitian with norm at most 2 (at most 1 if there is no diagonal term). Then

  f(x) = sum_i <F^_i>_i + sum_{(i,j) in E} <G_ij>_i <K_ij>_j.      (1.1)

The **mean-field (Fock) operator** of site i is

  M_i(x) = F^_i + sum_{j:(i,j) in E} <K_ij>_j G_ij + sum_{j:(j,i) in E} <G_ji>_j K_ji.      (1.2)

M_i does not depend on x_i, and mu_i := <M_i>_i. With rho_i = x_i x_i^H, f is multi-affine in (rho_1,...,rho_d) and M_i is its partial derivative in rho_i. Hence for all product states x, y, with Delta rho_i = rho_i(y) - rho_i(x),

  f(y) - f(x) = sum_i tr(M_i(x) Delta rho_i) + sum_{(i,j) in E} tr(G_ij Delta rho_i) tr(K_ij Delta rho_j).      (1.3)

This holds exactly, because each term of f is affine or bilinear.

**Weights.** Let a = max_i ||F^_i|| and Delta = max_i of the sum of ||G|| ||K|| over all terms of E touching site i. Under the hypotheses of the problem, a <= 2 and Delta is at most the number of terms touching a site. For dense couplings scaled like 1/d, Delta stays O(1).

### 1.2 Diagonal terms

**Lemma 1.** H is Hermitian if and only if [G_ii, K_ii] = 0 for every i.

*Proof.* For i != j, G_ij^{<i>} K_ij^{<j>} is a product of commuting Hermitian matrices, so it is Hermitian. Hence H - H^H = sum_i [G_ii,K_ii]^{<i>}. Commutators have trace zero, and X^{<i>}, Y^{<j>} with tr X = tr Y = 0 and i != j are orthogonal in the Hilbert-Schmidt inner product. The sum therefore vanishes only if each term does. QED

If some commutator is nonzero, f in (19) is not real-valued and the minimum is undefined. Definition (1.1) then uses the Hermitian part of H, which equals Re f. If all commutators vanish, (1.1) is exactly (19).

### 1.3 Four defects of (20) as printed

Equation (20) sets A_i = (|z|^2/|x_i|^2) (F_i + sum_j G_ij <K_ij>_j).

* **(D1) Diagonal terms.** For j = i it uses <G_ii>_i <K_ii>_i, whereas (19) contains <G_ii K_ii>_i. With G = K = sigma_x and x = e_1 these are 0 and 1. So z^H A z / z^H z = f fails in general when diagonal terms are present.
* **(D2) Missing reaction terms.** Stationarity involves (1.2), but (20) omits K_ji <G_ji>_j. Take n = d = 2 and H = sigma_z tensor sigma_z, one ordered pair (1,2). The minimizer x = (e_1, e_2) has f = -1. In (20), A_1 = -2 sigma_z and A_2 = 0, so block 1 forces lambda = -2 and block 2 forces lambda = 0. The minimizer is not a solution of (20).
* **(D3) Symmetrizing the pair list does not help.** If each pair is listed twice (G_ij = K_ji), then (1.2) carries a factor 2 that (20) lacks. Take F_1 = F_2 = -sigma_x, G_12 = K_21 = sigma_z and K_12 = G_21 = -(5/6) sigma_z. Then f = -X_1 - X_2 - (5/3) Z_1 Z_2 with X_i = <sigma_x>_i and Z_i = <sigma_z>_i. Since Z_1 Z_2 <= (Z_1^2+Z_2^2)/2 and X_i <= (1-Z_i^2)^{1/2}, f is minimized at Bloch vectors (3/5, 0, 4/5), that is x_1 = x_2 proportional to (3,1). There M_i = -sigma_x - (4/3) sigma_z has x_i as eigenvector, but the operator in (20) is proportional to -sigma_x - (2/3) sigma_z and does not.
* **(D4) One eigenvalue for all blocks.** Suppose the correct M_i is inserted in (20). Then M_i x_i = mu_i x_i and A_i x_i = lambda x_i force lambda |x_i|^2/|z|^2 = mu_i for all i, so lambda = sum_i mu_i. If the mu_i have mixed signs, or some but not all vanish, no nonzero-block solution exists. The Rayleigh quotient also becomes sum_i mu_i, which counts pair energies twice.

The display after (20) also has x_n where x_d is meant.

### 1.4 The corrected NEPv

For z = [x_1;...;x_d] with all x_i nonzero, define

  **A(z) = diag(A_1,...,A_d),  A_i(z) = M_i(x) + ( f(x) - mu_i(x) ) I_n.**      (1.4)

A(z) is Hermitian and invariant under independent rescaling x_i -> c_i x_i, with c_i nonzero complex.

**Theorem 1 (exact equivalence).**
1. z^H A(z) z = f(x) z^H z for every z with nonzero blocks.
2. z with nonzero blocks solves A(z) z = lambda z if and only if x is a critical point of (19). In that case lambda = f(x).
3. The minimum of (19) is the smallest eigenvalue lambda over nonzero-block solutions of the NEPv, and it is attained exactly at global minimizers.
4. At a global minimizer, and at any point minimal in each block separately, x_i is an eigenvector for the smallest eigenvalue of M_i(x), and hence of A_i(z).

*Proof.* (1) x_i^H A_i x_i = |x_i|^2 (mu_i + f - mu_i) = f |x_i|^2. Sum over i. (2) A_i x_i - f x_i = M_i x_i - mu_i x_i. If A(z)z = lambda z, multiplying block i by x_i^H gives lambda = f, so M_i x_i = mu_i x_i for all i. The converse is immediate. Since M_i does not depend on x_i, the derivative of f in direction u_i orthogonal to x_i (with |x_i| = 1) is 2 Re u_i^H M_i x_i. It vanishes for all such u_i iff M_i x_i = mu_i x_i. (3) follows from (2), since minimizers exist by compactness and are critical. (4) With the other blocks fixed, f = <M_i>_i + const. QED

---

## 2. Riemannian geometry with d-uniform constants

### 2.1 Quotient

f is invariant under x_i -> c_i x_i, so it is a function on **M = (CP^{n-1})^d**, of real dimension N = d(2n-2). We represent points by unit vectors and tangent vectors by horizontal lifts u = (u_1,...,u_d), x_i^H u_i = 0, with metric <u,v> = sum_i Re u_i^H v_i. Geodesics are

  exp_x(tu)_i = cos(t|u_i|) x_i + sin(t|u_i|) u_i/|u_i|.

Parallel transport acts site by site and is isometric. The site distance is arccos |x_i^H y_i|, at most pi/2, and minimizing geodesics exist. For p in {2, inf} let ||u||_p be the l_p norm of (|u_1|,...,|u_d|), dist_p the matching distance, and use the same symbol for induced operator norms. All real-linear operators below act on horizontal spaces.

**Why the quotient is needed.** On the lifted space the Hessian of f at a critical point annihilates the directions x_i and sqrt(-1) x_i for every i, a kernel of real dimension at least 2d. Positive definiteness can hold only on M. It also matters for [BLV18]: write (19) as g(z)/|z|^2 with g(z) = f(z)|z|^2. At a critical point (1/2) Hess g - f I = (1/2)|z|^2 Hess f, which annihilates all d block directions. For d >= 2 the target eigenvalue of the second-order NEPv is therefore at least d-fold, even over the reals. Theorem 4.2 of [BLV18] assumes a simple eigenvalue, so it does not apply verbatim. This gap disappears on M.

### 2.2 Gradient and Hessian

Let P_i = I - x_i x_i^H, g_e = P_i G_ij x_i and k_e = P_j K_ij x_j for e = (i,j) in E.

**Theorem 2.** At every x in M, critical or not,

  grad f(x)_i = 2 P_i M_i x_i,      (2.1)

  H(x) := Hess f(x) = D + O,  D_i = 2 P_i (M_i - mu_i I) P_i,      (2.2)

  <u, O v> = 4 sum_{e=(i,j) in E} [ Re(u_i^H g_e) Re(k_e^H v_j) + Re(u_j^H k_e) Re(g_e^H v_i) ].      (2.3)

Consequently:

* D_i is complex linear on x_i^perp, of complex size n-1.
* If at most one term is listed for each ordered pair, the block O_ij (i != j) is 4 (g_(i,j) k_(i,j)^T + k_(j,i) g_(j,i)^T) in real coordinates. It has real rank at most 2, and rank 2 occurs. In general the rank is at most the number of terms joining i and j.
* (O v)_i = 2 P_i (d M_i(x)[v]) x_i. One product with O is one linearized mean-field evaluation, and costs O(Tn) once the g_e, k_e are stored.

*Proof.* For Hermitian A put phi_A(x) = <A>_x. Along the unit-speed geodesic cos t x + sin t v,

  phi_A = cos^2 t x^H A x + sin^2 t v^H A v + sin 2t Re v^H A x.

So d phi_A[v] = 2 Re v^H A x and Hess phi_A[v,v] = 2 (v^H A v - phi_A |v|^2). Polarization gives the bilinear form. On a Riemannian product, Hess(phi_G(x_i) phi_K(x_j))[u,u] = phi_K Hess phi_G[u_i,u_i] + phi_G Hess phi_K[u_j,u_j] + 2 d phi_G[u_i] d phi_K[u_j]. Summing over (1.1), the first two types assemble to D by (1.2) and the last to O. For the final bullet, d M_i[v] = sum G_ij d phi_{K_ij}[v_j] + sum K_ji d phi_{G_ji}[v_j]. QED

### 2.3 Uniform bounds

**Theorem 3.** Set

  **L_1 = 4a + 8 Delta,  L = 8a + 32 Delta.**

For all x in M, p in {2, inf} and tangent u, v:

1. ||H(x)||_p <= L_1.
2. ||(nabla_v H)(x)||_p <= L ||v||_inf.
3. If gamma is the geodesic exp_x(tu) and P_t is parallel transport along it, then
   ||P_t^{-1} H(gamma(t)) P_t - H(x)||_p <= t L ||u||_inf,
   ||P_1^{-1} grad f(exp_x u) - grad f(x) - H(x)u||_p <= (L/2) ||u||_inf ||u||_p,
   f(exp_x u) <= f(x) + <grad f,u> + (1/2)<u,Hu> + (L/6) ||u||_inf ||u||_2^2.

The constants do not involve d, and ||v||_inf <= ||v||_2 on the right-hand side.

*Proof.* *One site.* For |v| = |u| = |w| = 1:

* |d phi_A[v]| <= 2||A||.
* |Hess phi_A[u,w]| <= 2 ||P(A - phi_A)P|| <= 4 ||A||.
* For the covariant derivative, transport u along x(t) = cos t x + sin t v. Write u = alpha v + u' with alpha = v^H u and u' orthogonal to x and v. Then u(t) = alpha x'(t) + u' is horizontal, and its derivative -alpha x(t) has zero horizontal part, so it is the parallel transport. Differentiating 2(u^H A w) - 2(u^H w) phi_A at t = 0 with u-dot = -alpha_u x and w-dot = -alpha_w x gives

  (nabla_v Hess phi_A)[u,w] = -2 Re(conj(alpha_u) x^H A w) - 2 Re(conj(alpha_w) x^H A u) - 4 Re(u^H w) Re(v^H A x),

  which is at most 8 ||A|| in modulus.

*Assembly.* Every operator here is self-adjoint. For such an operator the l_inf norm is bounded by its largest row bound: test vector w supported at one site i, all other arguments with site norms at most 1 (at most ||v||_inf for v). The 2-norm is the spectral radius and is at most any induced norm, in particular the inf-norm. So it suffices to bound rows.

(1) Row i of D is at most 4a + 4 Delta: the one-body part contributes at most 4a, and each pair term contributes phi_K Hess phi_G, at most 4||G|| ||K||. Row i of O is at most 4 Delta. The total is L_1.

(2) A one-body term contributes 8a. For a pair term phi_G(x_i) phi_K(x_j) with ||G|| ||K|| = 1 and w at site i (site j is symmetric), the derivative along v of the form has the four parts

  phi_K (nabla_{v_i} Hess phi_G)[u_i,w] (at most 8),  d phi_K[v_j] Hess phi_G[u_i,w] (at most 2*4 = 8),
  Hess phi_G[v_i,w] d phi_K[u_j] (at most 4*2 = 8),  d phi_G[w] Hess phi_K[v_j,u_j] (at most 2*4 = 8),

each times ||v||_inf. The total is 32 per unit weight, so the row is at most (8a + 32 Delta)||v||_inf.

(3) Integrate (2) along the geodesic, whose velocity has constant site norms |u_i|. Integrate once more for the gradient, and use the third derivative (nabla_u H)[u,u] <= L ||u||_inf ||u||_2^2 for f. QED

### 2.4 Nondegenerate minimizers

Call a local minimizer x* **nondegenerate** if m_* := lambda_min(H(x*)) > 0.

**Lemma 2.** At a nondegenerate local minimizer D_i >= m_* I for every i. So mu_i is a *simple* lowest eigenvalue of M_i(x*), with gap at least m_*/2.

*Proof.* D_i is a principal compression of H, and D_i = 2 P_i (M_i - mu_i) P_i. QED

**Proposition 1 (nondegeneracy is generic).** Fix all G_ij, K_ij. For Lebesgue almost every (F_1,...,F_d) in (Herm_n)^d, f has finitely many critical points on M and all are nondegenerate.

*Proof.* The map Phi(x,F) = grad f_F(x) is smooth. For fixed x its derivative in F is (dF_i) -> (2 P_i dF_i x_i), which is onto the horizontal space: dF_i = (u x_i^H + x_i u^H)/2 maps to u. So Phi is transverse to the zero section. By the parametric transversality theorem, grad f_F is transverse to the zero section for almost every F. That means every critical point is nondegenerate, hence isolated, and M is compact. QED

Nondegeneracy fails when H has a *continuous* symmetry not fixing x*, for example SU(2)-invariant Heisenberg models. Such cases need a further quotient or a symmetry-breaking field and are outside the local theorems.

---

## 3. Algorithm

Choose a floor 0 < d_- <= L_1, for example d_- = 10^{-2} L_1. For each i take an eigendecomposition of D_i = V diag(w) V^H on x_i^perp and set D~_i = V diag(max(|w|, d_-)) V^H. Then d_- I <= D~ <= L_1 I.

**Algorithm 1.** Given x_0. For k = 0, 1, 2, ...

1. **Mean field.** Compute all <G_ij>_i, <K_ij>_j, M_i, mu_i, g_k = grad f(x_k), D_i, and the vectors g_e, k_e. Stop if g_k = 0 or a tolerance is met.
2. **Newton direction.** Solve H(x_k) u = -g_k by one of
   * **(PCG)** conjugate gradients from u = 0 with preconditioner D~, stopped at the first iterate with ||H u + g_k||_p <= eta_k ||g_k||_p, or just before a direction with <s,Hs> <= 0 is used, or after at most Q_k steps; or
   * **(DIRECT)** a structured exact solve (Section 6). A breakdown counts as failure in step 3.
3. **Test.** Set y = exp_{x_k}(u). If u is nonzero and

     **f(x_k) - f(y) >= (d_-/(4 L_1^2)) ||g_k||_2^2,**      (3.1)

   set x_{k+1} = y. Otherwise set x_{k+1} = exp_{x_k}(-g_k/L_1).

*Options that change no theorem below.* Before the fallback, try finitely many damped candidates exp(2^{-h}u), or PCG after a failed direct solve, and accept the first one passing (3.1). In step 3 evaluate f(y)-f(x) by (1.3), which avoids subtracting two nearly equal energies.

*Parameters.* L_1 and d_- are known: under the normalization of the problem, a <= 2 and Delta is a term count. No spectral gap, Lipschitz constant or basin radius is needed. The default forcing is eta_k = min{1/2, ||g_k||_p/L_1}.

---

## 4. Convergence

### 4.1 Global phase

**Theorem 4 (global convergence, linear in d).** For every x_0 and every choice of inner solver, tolerance and cap, f(x_k) is nonincreasing and

  f(x_k) - f(x_{k+1}) >= (d_-/(4L_1^2)) ||g_k||_2^2.      (4.1)

Consequently g_k -> 0, every accumulation point is a critical point (a solution of the NEPv (1.4)), and for every eps > 0

  **#{k : ||g_k||_2 > eps} <= 4 L_1^2 (2a + Delta) d / (d_- eps^2).**      (4.2)

*Proof.* An accepted step satisfies (4.1) by (3.1). For the fallback, Theorem 3(1) along the geodesic gives a decrease of at least ||g||^2/L_1 - ||g||^2/(2L_1) = ||g||^2/(2L_1), which is at least d_- ||g||^2/(4L_1^2) since d_- <= L_1. By (1.1), max f - min f <= 2da + 2 sum_E ||G|| ||K|| <= d(2a + Delta), because summing site weights counts each term twice. Sum (4.1). Accumulation points are critical because grad f is continuous. QED

**Remark (per-site accuracy).** For root-mean-square accuracy ||g||_2 <= sqrt(d) eps_s, (4.2) becomes 4L_1^2(2a+Delta)/(d_- eps_s^2), which is *independent of d*.

### 4.2 Local phase

Fix a nondegenerate local minimizer x*, and p in {2, inf}. Define

  beta_* = ||H(x*)^{-1}||_p,  beta = 2 beta_*,  r = 1/(beta L).

For p = 2, beta_* = 1/m_*. For either p, beta_* >= 1/m_*, because the 2-norm is at most the inf-norm for self-adjoint operators.

**Lemma 3.** If dist_p(x,x*) <= r, then
(i) H(x) >= (1/beta) I in the Loewner order and ||H(x)^{-1}||_p <= beta;
(ii) dist_p(x,x*) <= beta ||grad f(x)||_p, and ||grad f(x)||_p <= L_1 dist_p(x,x*).

*Proof.* Let xi be the initial velocity of the minimizing geodesic from x* to x, so ||xi||_inf <= ||xi||_p = dist_p <= r. Let H_t be the Hessian at time t transported back to x*. Theorem 3(3) gives ||H_t - H(x*)||_q <= tLr = t/(2 beta_*) for both q = 2 and q = p.
(i) With q = 2: lambda_min(H_1) >= m_* - 1/(2beta_*) >= 1/(2 beta_*) = 1/beta. With q = p: a Neumann series gives ||H_1^{-1}||_p <= beta_*/(1 - 1/2) = beta.
(ii) The transported gradient is h xi with h = int_0^1 H_t dt and ||h - H(x*)||_p <= 1/(4beta_*). So ||h^{-1}||_p <= (4/3) beta_* <= beta, and ||h||_p <= L_1. QED

**Theorem 5 (local convergence with explicit constants).** Suppose dist_p(x_0,x*) <= r and

  ||g_0||_p <= 1/(4 beta^2 L).      (4.3)

Both conditions hold if dist_p(x_0,x*) <= 1/(4 beta^2 L L_1). Suppose the inner solver is exact (eta_k = 0), or is PCG with eta_k <= 1/2 and a cap that is not reached. Then for all k:

1. Every Newton step passes (3.1) and is accepted with unit length. No negative curvature is met.
2. dist_p(x_k,x*) <= beta ||g_k||_p <= r/4, and
   **||g_{k+1}||_p <= ( eta_k + (9/8) beta^2 L ||g_k||_p ) ||g_k||_p <= (25/32) ||g_k||_p.**      (4.4)
3. If eta_k -> 0, then ||g_k||_p and dist_p(x_k,x*) converge to 0 Q-superlinearly. If eta_k <= c||g_k||_p^theta with 0 < theta <= 1, then ||g_{k+1}||_p = O(||g_k||_p^{1+theta}), and likewise for the distance.
4. With eta_k = 0 or eta_k = min{1/2, ||g_k||_p/L_1}, put gamma = (5/4) beta^2 L. Then ||g_{k+1}||_p <= gamma ||g_k||_p^2 and ||g_k||_p <= gamma^{-1} (5/16)^{2^k}. So ||g_k||_p <= eps as soon as
   **k >= log_2( ln(1/(gamma eps)) / ln(16/5) ).**      (4.5)

*Proof.* Since beta >= 2/m_* >= 2/L_1, we have beta L_1 >= 2, so 1/(4beta^2 L L_1) <= r/8. Lemma 3(ii) then gives the sufficient condition.

Induct on: dist_p(x_k,x*) <= r and ||g_k||_p <= 1/(4beta^2L). Drop k. By Lemma 3, dist_p <= beta||g||_p <= r/4, H is positive definite with H >= 1/beta, and ||H^{-1}||_p <= beta.

*Step size.* From Hu = -g + s with ||s||_p <= eta||g||_p, ||u||_p <= beta(1+eta)||g||_p <= (3/2)(r/4) = 3r/8. So dist_p(x_+,x*) <= r/4 + 3r/8 < r, where x_+ = exp_x(u).

*Recursion.* By Theorem 3(3), ||g_+||_p <= ||g + Hu||_p + (L/2)||u||_p^2 <= eta||g||_p + (L/2)beta^2(9/4)||g||_p^2. With (4.3) the bracket in (4.4) is at most 1/2 + 9/32 = 25/32. So ||g_+||_p <= ||g||_p and the induction closes, provided the step is accepted.

*Acceptance.* For PCG started at 0, the residual s is orthogonal to the Krylov space containing u, so <g,u> = -<u,Hu>. For the exact solve this is trivial. By Theorem 3(3),

  f(x) - f(x_+) >= (1/2)<u,Hu> - (L/6)||u||_inf ||u||_2^2 >= (1/2 - beta L ||u||_inf/6) <u,Hu> >= (7/16) <u,Hu>,

using ||u||_2^2 <= beta<u,Hu> and beta L||u||_inf <= 3/8. It remains to bound <u,Hu> = -<g,u> from below.

PCG performs at least one step, because eta < 1 and g != 0. With conjugate directions s_i, -<g,u> = sum_i <g,s_i>^2/<s_i,Hs_i> is at least its first term. There s_0 = -y with y = D~^{-1}g, and that term is

  <g,y>^2/<y,Hy> >= <y,D~y>^2/(L_1||y||^2) >= (d_-/L_1) <g,D~^{-1}g> >= (d_-/L_1^2)||g||_2^2.

For the exact solve, <g,H^{-1}g> >= ||g||_2^2/L_1 >= (d_-/L_1^2)||g||_2^2. Since 7/16 > 1/4, (3.1) holds. This proves 1 and 2.

*3.* (4.4) gives the gradient statement. By Lemma 3(ii), dist_p(x_{k+1},x*)/dist_p(x_k,x*) <= beta L_1 ||g_{k+1}||_p/||g_k||_p, and the order statement follows the same way.

*4.* L >= 2L_1 and beta L_1 >= 2 give beta^2 L >= (2/L_1)(2 beta L_1) >= 8/L_1. So eta_k <= ||g_k||_p/L_1 <= beta^2 L||g_k||_p/8 and the bracket in (4.4) is at most (5/4)beta^2L||g_k||_p. Also gamma||g_0||_p <= 5/16. Iterate. QED

**Theorem 6 (automatic transition).** Let x* be a nondegenerate local minimizer that is an accumulation point of Algorithm 1, run with the direct solver, or with PCG whose tolerances satisfy eta_k <= 1/2 and eta_k -> 0 and whose caps are not reached near x*. Then the whole sequence converges to x*, all but finitely many steps are unit Newton steps, and convergence is Q-superlinear (Q-quadratic for the choices in Theorem 5(4)). In particular, for almost every (F_i), either no accumulation point of (x_k) is a local minimizer, or the whole sequence converges superlinearly to one.

*Proof.* Some iterate satisfies dist_2(x_k,x*) <= 1/(4beta^2LL_1). Theorem 5 applies from there. The last sentence uses Proposition 1. QED

Convergence to a saddle point is not excluded, as for any method that uses first-order descent tests.

### 4.3 The basin does not shrink with d in the site-wise norm

With p = 2 the radius is d-independent as an l_2 radius. Since dist_2 can be sqrt(d) times the typical per-site error, the p = inf version is the meaningful one for large d.

**Corollary 1.** Suppose x* is site-wise block diagonally dominant: for all i, lambda_min(D_i) - sum_{j != i} ||O_ij|| >= m_inf > 0 at x*. Then ||H(x*)^{-1}||_inf <= 1/m_inf. Theorem 5 with p = inf then has radius, contraction constants and iteration count (4.5) depending only on (a, Delta, m_inf), not on d or n.

*Proof.* If Hv = w and |v_i| = ||v||_inf, then |w_i| >= |D_i v_i| - sum_j||O_ij|| |v_j| >= m_inf||v||_inf. QED

Dominance is sufficient, not necessary. Any family with sup_d ||H(x*)^{-1}||_inf < infinity has the same property.

---

## 5. Cost of the general method and comparison with SCF

### 5.1 Preconditioned spectrum

Let Gamma be the interaction graph (i ~ j if (i,j) or (j,i) is in E), chi its chromatic number, and chi <= 1 + maxdeg(Gamma).

**Lemma 4.** If H(x) >= m I with m > 0, the eigenvalues of D~^{-1}H lie in [m/L_1, chi]. If also D~ = D, they lie in [nu, chi] with nu = lambda_min(D^{-1/2} H D^{-1/2}) in (0,1], and in [nu, 2-nu] when Gamma is bipartite.

*Proof.* D~ <= L_1 gives the lower bound. Since D_i >= m > 0, D~ >= D. Colour Gamma properly and split u = sum_c u_c by colour. The Cauchy-Schwarz inequality in the H-norm gives <u,Hu> <= chi sum_c <u_c,Hu_c>. No two sites of one colour interact, so <u_c,Hu_c> = <u_c,Du_c>. Hence H <= chi D <= chi D~. The matrix D^{-1/2}HD^{-1/2} = I + D^{-1/2}OD^{-1/2} has unit diagonal, so nu <= 1. If Gamma is bipartite, flipping the sign on one class maps O to -O, so the spectrum is symmetric about 1. QED

**Theorem 7 (inner iterations and total work).** In the setting of Theorem 5 with p = 2, let kappa be the condition number of D~^{-1/2}HD~^{-1/2}. Then kappa <= 2 chi L_1/m_*, and PCG meets the tolerance eta_k after at most

  **q_k <= ceil( (1/2) sqrt(kappa) ln( 2 sqrt(2L_1/m_*) / eta_k ) )**      (5.1)

steps. For p = inf add (1/4) sqrt(kappa) ln d inside the ceiling. One outer iteration costs

  **C_k = O( T n^2 + d n^3 + q_k (T n + d n^2) ),**      (5.2)

which for T <= c d is O( d ( n^3 + c n^2 + q_k (n^2 + c n) ) ). With eta_k = min{1/2, ||g_k||/L_1}, reaching ||g|| <= eps from (4.3) takes K = O(log log(1/(gamma eps))) outer iterations and at most

  sum_k q_k <= K + sqrt(kappa) ln(1/(gamma eps)) + (K/2) sqrt(kappa) ln( 2 gamma L_1 sqrt(2L_1/m_*) )      (5.3)

inner steps in total.

*Proof.* On the ball H >= m_*/2, so Lemma 4 gives the bound on kappa. The standard CG estimate is ||e_q||_H <= 2 exp(-2q/sqrt(kappa)) ||e_0||_H. Here ||e_0||_H <= ||g||(2/m_*)^{1/2} and the residual is at most L_1^{1/2}||e_q||_H, which gives (5.1). For p = inf use ||s||_inf <= ||s||_2 and ||g||_2 <= sqrt(d)||g||_inf, so eta is replaced by eta/sqrt(d).

*Cost.* Matrix-vector products and expectations for all terms: O(Tn^2). Forming the M_i: O(Tn^2). Bases, D_i and eigendecompositions: O(dn^3). Each PCG step uses one product with D, one with D~^{-1} and one with O, plus vector work: O(dn^2 + Tn). The test uses the moments at y, which the next iteration reuses.

*Total.* Since eta_k = ||g_k||/L_1 here (||g_k|| <= 1/(4beta^2L) <= L_1/32), put y_k = ln(1/(gamma||g_k||)) > 0. Then y_{k+1} >= 2y_k. If K is the first index with ||g_K|| <= eps, sum_{k<K} y_k <= 2y_{K-1} <= 2 ln(1/(gamma eps)). Also ln(1/eta_k) = y_k + ln(gamma L_1). Insert into (5.1) and sum. QED

**Corollary 2 (inner work may grow arbitrarily slowly).** Let omega(k) be any integer sequence tending to infinity, and run PCG with exactly min(omega(k), steps to zero residual) steps. If a nondegenerate local minimizer x* is an accumulation point, then x_k -> x* Q-superlinearly. The cost of iteration k is O(Tn^2 + dn^3 + omega(k)(Tn + dn^2)).

*Proof.* Let eta_k denote the relative residual actually reached. The proof of Theorem 5 uses only that this ratio is at most 1/2, that at least one CG step is taken, and the orthogonality <s,u> = 0, so it applies to a fixed number of steps. On the 2-ball of Lemma 3, omega(k) steps give a relative residual at most 2(2L_1/m_*)^{1/2} exp(-2 omega(k)/sqrt(kappa)), which tends to 0 and is at most 1/2 for large k. Theorem 4 holds regardless of the inner solver, so an iterate with large k enters the region (4.3), and Theorem 5 applies from there. QED

**On "linear in d".** By (5.2) the linear algebra beyond mean-field evaluation is O(d n^3 + q_k d n^2) plus q_k linearized mean-field evaluations. If T = O(d), everything is linear in d for every k. The factor q_k is d-independent across a family if m_* is bounded below, since L_1 and chi are. If m_* -> 0 along the family, as for soft collective modes near a mean-field phase transition, q_k grows like m_*^{-1/2} at worst, up to logarithms. The solvers of Section 6 do not have this dependence.

### 5.2 Plain SCF is linear at best and can diverge

Jacobi SCF maps x to S(x), where S(x)_i is a lowest eigenvector of M_i(x).

**Theorem 8.** Let x* be a nondegenerate local minimizer. S is smooth near x*, S(x*) = x* and dS(x*) = -D^{-1}O, whose spectrum is real and equals 1 - spec(D^{-1}H), a subset of [1-chi, 1-nu].
1. If rho = rho(D^{-1}O) < 1, SCF converges locally with asymptotic linear factor rho. dS(x*) = 0 only if O = 0 at x*, so rho > 0 whenever some coupling is active at first order.
2. If Gamma is bipartite, rho = 1 - nu < 1. The PCG error factor per product is (sqrt(kappa)-1)/(sqrt(kappa)+1) = rho/(1 + sqrt(1-rho^2)) < rho for rho > 0.
3. If rho > 1, x* is a linearly unstable fixed point of SCF. This occurs at unique, nondegenerate *global* minimizers with bounded couplings.

*Proof.* By Lemma 2 the lowest eigenvalue of M_i is simple near x*, so S is smooth. First-order perturbation theory gives dS_i[v] = -(P_i(M_i-mu_i)P_i)^{-1} P_i dM_i[v] x_i = -D_i^{-1}(Ov)_i by Theorem 2. D^{-1}O is similar to the symmetric D^{-1/2}OD^{-1/2}, so rho = 0 iff O = 0. Lemma 4 gives the spectral range and the bipartite case, with kappa = (1+rho)/(1-rho).

For (3), take n = 2, F_i = -sigma_x and interaction J sum_{i<j} Z_i Z_j with 0 < J < 1, where Z_i = <sigma_z>_i. Using <sigma_x>_i <= (1-Z_i^2)^{1/2} <= 1 - Z_i^2/2,

  f >= -d + (1/2) sum_i Z_i^2 + (J/2)( (sum_i Z_i)^2 - sum_i Z_i^2 ) >= -d + ((1-J)/2) sum_i Z_i^2.

So |+>^d is the unique global minimizer. There D = 4I. O acts as 4J(11^T - I) on the real tangent directions and as 0 on the imaginary ones. The Hessian eigenvalues are 4, 4(1-J) and 4(1+(d-1)J), all positive. The SCF derivative has eigenvalue -(d-1)J, of modulus above 1 when J > 1/(d-1). Three sites with J in (1/2,1) already suffice, and disjoint triangles give bounded-degree examples for every d divisible by 3. QED

At this example D^{-1}H has at most three distinct eigenvalues, so PCG at x* terminates in at most three steps for every d. Cyclic (Gauss-Seidel) SCF, that is ALS, decreases f monotonically, and its linearization is convergent because H is positive definite (Ostrowski-Reich), but it is again a linear method in general.

---

## 6. Exact Newton in O(d poly(n)): quadratic with fixed per-iteration cost

The inner solver may be direct. Theorems 4-6 then hold with eta_k = 0, and the cost has no factor depending on k, eps or conditioning.

**Theorem 9.**

**(a) Bounded treewidth.** Suppose a tree decomposition of Gamma of width w is given. Then H(x)u = -g is solved exactly in O(d (1+w)^2 n^3) operations whenever H(x) is positive definite. An iteration of Algorithm 1 costs **O(T n^2 + d (1+w)^2 n^3)**. Chains and trees have w = 1, ladders w = 2, and strips of width s have w <= s.

**(b) All pairs coupled, bounded coupling rank.** Suppose the two-body part is

  sum_{l=1}^R s_l sum_{i<j} A_i^l tensor A_j^l,  s_l real, A_i^l Hermitian n x n.      (6.1)

Then an iteration of Algorithm 1 with the exact Newton solve costs **O( d (n+R)^3 + d R n^2 )**, although all d(d-1)/2 pairs interact.

*Form (6.1).* If the couplings are sum_{i<j} sum_{a,b} C_{(i,a),(j,b)} O_i^a tensor O_j^b, and the off-diagonal blocks of C agree with those of a real symmetric matrix of rank R with spectral decomposition sum_l s_l z_l z_l^T, then A_i^l = sum_a z_l(i,a) O_i^a. This covers mean-field, star, Hopfield and factorizable long-range couplings.

*Proof of (a).* Use real blocks of size N = 2n-2. Eliminate sites in a perfect elimination order of the chordal completion, so each site has at most w later neighbours. Each elimination factors one N x N pivot and updates at most w^2 blocks, at O((1+w)^2 N^3). Pivots are Schur complements of a positive definite matrix, hence positive definite. If H is not positive definite and a pivot fails, step 3 uses the fallback.

*Proof of (b).* *Mean field.* Put o_il = <A_i^l>_i and T_l = sum_i o_il. Then M_i = F^_i + sum_l s_l (T_l - o_il) A_i^l, and all energies and fields cost O(dRn^2).

*Newton system.* Let W_i be the real N x R matrix with columns P_i A_i^l x_i, S = diag(s_l), and t = sum_j W_j^T u_j. By (2.3), row i of Hu = -g reads

  (D_i - 4 W_i S W_i^T) u_i + 4 W_i S t = -g_i.

Introduce running sums c_i and copies t_i of t, all in R^R:

  c_i - c_{i-1} - W_i^T u_i = 0 (c_0 = 0),  t_i - t_{i+1} = 0 (i < d),  t_d - c_d = 0,

and use t_i in row i. Order the unknowns as (u_1,c_1,t_1,u_2,c_2,t_2,...). The matrix has order d(N+2R) and bandwidth at most 2(N+2R). Eliminating the c_i and t_i shows that its kernel is trivial iff H is nonsingular. No invertibility of D_i - 4W_iSW_i^T is needed, which a Woodbury formula would require. Banded Gaussian elimination with partial pivoting solves it in O(d(N+2R)^3). QED

If the weights in (6.1) are normalized so that a and Delta stay bounded (couplings of size 1/d), the constants of Theorem 3 are d-uniform. Without normalization the per-iteration cost is unchanged, but L_1 and L grow with d.

---

## 7. Why arbitrary dense couplings are excluded

An outer iteration of Algorithm 1 on d(d-1) unstructured pairs costs Theta(d^2 n^2) for the mean field, that is, linear in the input size, plus O(dn^3 + q_k(d^2 n + dn^2)). The quadratic dependence on d cannot be removed.

**Theorem 10.** There are absolute constants theta, eps_0 > 0 and a family {H_0} union {H_p : p = (i,j), i != j} satisfying the norm hypotheses of Problem 6.2, with Delta <= 1, for each d >= 2, n >= 2, such that:

* each member has a unique global minimizer, nondegenerate with m_* >= 2, and the common point x_0 = e_1^{tensor d} lies in the region where Theorem 5 guarantees quadratic convergence, for both p = 2 and p = inf;
* any randomized algorithm that learns pairs (G_ij,K_ij) only by querying them one at a time, and outputs with probability at least 2/3 a point within dist_inf at most eps_0 of the minimizer for every member, makes at least d(d-1)/3 queries in expectation on H_0. A deterministic correct algorithm queries all d(d-1) pairs.

So a method that reaches accuracy eps_0 from x_0 in at most K iterations, with K independent of d, performs at least d(d-1)/(3K) expected queries in some iteration.

*Proof.* Let E_ab be the matrix units. Take F_i = -E_11 and all pairs zero for H_0. For H_p with p = (i,j) set G_ij = theta(E_12+E_21) and K_ij = E_11, with theta = 1/200. For H_0 the minimizer is x_0 and H = D = 2I.

For H_p, the coefficient of |(x_j)_1|^2 in f is -1 + <G_ij>_i <= -1 + theta < 0, so x_j = e_1 at a minimizer, and the same holds for all sites other than i. Site i is then the lowest eigenvector of -E_11 + theta(E_12+E_21). It is unique, with gap at least 1, and makes the angle phi = (1/2) arctan(2 theta) with e_1. At site j, M_j = -(1 + |<G_ij>_i|)E_11 also has gap at least 1. Since x_j = e_1 is an eigenvector of K_ij, k_e = 0, so O = 0 and H(x*) = D >= 2I. Thus beta_* <= 1/2 for p = 2 and p = inf. With a = 1 and Delta = theta, 1/(4beta^2LL_1) >= 1/(4(8+32theta)(4+8theta)) > theta >= phi = dist_p(x_0,x*).

Put eps_0 = theta/3. Since phi > 2theta/3, the eps_0-balls about the minimizers of H_0 and H_p are disjoint. Run the algorithm with the same random bits on H_0 and H_p. If pair p is not queried on H_0, the runs coincide and at most one output is correct. Hence 2/3 + 2/3 <= 1 + Pr[p queried on H_0], so each pair is queried with probability at least 1/3. Sum over pairs. In the deterministic case an unqueried pair gives an outright contradiction. QED

**Reading of the problem.** Theorem 10 shows that "iteration complexity linear in d" must be read as linear in d for O(d) *given* interaction terms or a compressed coupling format. The sparse family above has one nonzero pair, so the list of nonzero pairs must be part of the input. Within that reading, Theorems 4-9 answer the question affirmatively. Without a uniform iteration count the literal request is degenerate: any method can be cut into slices of O(d) work.

**Global minimization.** For n = 2, F_i = 0, G_ij = J_ij sigma_z and K_ij = sigma_z with J_ij in {-1,0,1}, f = sum J_ij Z_i Z_j is multi-affine on [-1,1]^d. Its minimum is attained at a vertex and is the ground energy of an Ising spin glass, which is NP-hard (Barahona 1982). So only local and first-order guarantees can be expected of an efficient method.

---

## 8. Comparison, finite precision, numerical evidence

| Method | Local rate | Cost per iteration | Remarks |
|---|---|---|---|
| Jacobi SCF | linear, factor rho(D^{-1}O) | O(Tn^2 + dn^3) | diverges if rho > 1, even at a unique global minimizer (Theorem 8) |
| Cyclic SCF / ALS | linear in general | O(Tn^2 + dn^3) | monotone |
| Second-order NEPv of [BLV18] | quadratic if the eigenvalue is simple | O(n^2d^2) memory, O(n^3d^3) time (dense) | on lifted variables the eigenvalue is at least d-fold here (Section 2.1) |
| Algorithm 1, PCG | Q-superlinear, up to quadratic | O(Tn^2 + dn^3 + q_k(Tn + dn^2)) | any sparse graph; global by Theorem 4 |
| Algorithm 1, treewidth w | Q-quadratic | O(Tn^2 + d(1+w)^2n^3) | no dependence on conditioning |
| Algorithm 1, coupling rank R | Q-quadratic | O(d(n+R)^3 + dRn^2) | all pairs may interact |

**Alternatives considered.**

* Full-memory Riemannian BFGS uses one gradient per iteration and is superlinear, but iteration k stores and applies k pairs at O(kdn). The known explicit rates become superlinear only after a number of steps proportional to the dimension d(2n-2), so the memory in the superlinear regime is of order d^2n^2.
* Anderson acceleration of SCF improves constants, but we know of no superlinear theorem for fixed depth in this setting.

Newton with structure dominates both in provable guarantees.

**Relation to recent work.**

* Lu, Werner and Bai (arXiv:2611.22819) prove local quadratic convergence of a basis-aligned Newton correction for unitarily invariant NEPvs. That invariance is one common right unitary factor, whereas here there are d independent phases.
* Riemannian Newton methods for multicomponent Bose-Einstein condensates are studied in arXiv:2411.09617. Phase degeneracy for inverse iteration is treated in arXiv:2601.08990.
* Riemannian truncated Newton-CG with global and local superlinear convergence is known in general (for example arXiv:2308.00213).

We consulted 2611.22819 and 2308.00213 selectively and the other two only through their abstracts. In what we read, we found no treatment of dependence on the number of sites d.

**Finite precision.** The theorems assume exact arithmetic. In floating point, the computed gradient has an error floor of the order of the unit roundoff times (a + Delta), and accuracy below that level is not claimed. The one delicate operation is the test (3.1), since f(x)-f(y) = O(||g||^2) falls below the roundoff of f when ||g|| is near the square root of the unit roundoff. Formula (1.3) removes this cancellation, and `verify.py` uses it. We give no rounding error analysis.

**Numerical evidence (`verify.py`).**

* *Exact rational arithmetic.* (2.1)-(2.3) at noncritical points against truncated power series of the energy, rank 2 of off-diagonal blocks, Theorem 1(1), and the counterexamples of Section 1.3.
* *Constants.* L_1, L, recursion (4.4), Lemma 4 and count (5.1) on random instances. The bounds hold and are conservative: observed ratios are 0.11 for L_1 and 0.03 for L.
* *Order.* In 400-digit arithmetic, exact Newton gives log10||g|| = -2.6, -6.7, -15.1, -31.6, -64.7, -130.8, -263.0, that is order 2. Forcing exponent 1/2 gives order 1.5.
* *Scaling.* Modelled multiply-add counts per site are flat for random cubic graphs with d = 8,...,128 (PCG), ladders with d = 8,...,64, and all-to-all rank-2 couplings with d = 8,...,64. These counts come from counters placed in the kernels according to their loop sizes. They are not hardware measurements.
* *Random starts.* The number of outer iterations from random starts varies irregularly (8 to 111 in these runs), because the globalized phase passes near saddle points.
* *SCF.* Divergence at |+>^d for (d-1)J > 1 with Newton-PCG converging from the same points in 3 iterations, and the observed Jacobi rate 0.5600 against rho(D^{-1}O) = 0.5598.

---

## 9. Open points

1. A method with Q-superlinear convergence and O(d poly(n)) work per iteration, uniformly in k, on bounded-degree graphs of unbounded treewidth such as expanders.
2. Convergence to second-order points with a linear-in-d count, and removal of saddle accumulation points in Theorem 6.
3. Minimizers degenerate because of continuous physical symmetries.
4. A rounding error analysis.

## References

* [BLV18] Z. Bai, D. Lu, B. Vandereycken, *Robust Rayleigh quotient minimization and nonlinear eigenvalue problems*, SIAM J. Sci. Comput. 40(5), A3495-A3522, 2018.
* *Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop*, arXiv:2602.05394v3, Section 6.2.
* D. Lu, T. Werner, Z. Bai, *Anderson Acceleration of SCF Iteration and Newton's Method for Solving Nonlinear Eigenvector Problems*, arXiv:2611.22819.
* *Riemannian optimisation methods for ground states of multicomponent Bose-Einstein condensates*, arXiv:2411.09617.
* *Inverse Iterations for Phase-Invariant Nonlinear Eigenvalue Problems*, arXiv:2601.08990.
* *An increasing rank Riemannian method* (generalized Lyapunov equations; Riemannian truncated Newton), arXiv:2308.00213.
* R. Dembo, S. Eisenstat, T. Steihaug, *Inexact Newton methods*, SIAM J. Numer. Anal. 19, 400-408, 1982.
* F. Barahona, *On the computational complexity of Ising spin glass models*, J. Phys. A 15, 3241-3253, 1982.
* P.-A. Absil, R. Mahony, R. Sepulchre, *Optimization Algorithms on Matrix Manifolds*, Princeton, 2008.
