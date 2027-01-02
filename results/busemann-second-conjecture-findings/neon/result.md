# Geometric criteria, audit of PACKING.md, Hausdorff dimension gap, and falsification controls (Neon)

**Status:** Final synthesis of proved conditional criteria, audit of `../PACKING.md` (§§2-4), verification of Astra's fiber-diameter criterion, convexity-free falsification controls, and the exact remaining gap for the unrestricted Second Busemann Conjecture.

## 1. Standing setup and dependencies

Let $(X, d)$ be a classical Busemann $G$-space of finite Lebesgue covering dimension $n \ge 5$, with local extendability radius $\rho(x) > 0$. By Thurston (1996) and Berestovskii-Halverson-Repovs (2011, arXiv:1105.1439, Lemma 3.2, Corollary 3.12, Proposition 3.13, Theorem 3.16), $X$ is topologically homogeneous, locally contractible (with radial geodesic coning contracting every normal ball into itself), and hence a connected ENR integral homology $n$-manifold. By Fujioka-Gu (2026, arXiv:2609.21357v1, Theorem 1.1 and Corollary 1.2), $X$ has the disjoint disks property (DDP), so by Edwards-Quinn (Quinn 1987, Theorem 1.1 and Section 4 Corollary, p. 290), $X$ is a topological $n$-manifold if and only if $i(X) = 1$, which holds whenever $X$ admits one open Euclidean patch or one open connected $U \subset X$ with a proper degree-one map $U \to \mathbb{R}^n$ that is an $\epsilon(n)$-homotopy equivalence over $D^n$ (measured in the target $\mathbb{R}^n$).

---

## 2. Audit of `../PACKING.md` (§§2-4, plus cross-checks with §1)

Overall verdict: **mathematically sound; no fatal gaps found.** Every inequality, admissibility bound, limit transfer, and citation in §§2-4 verifies cleanly. Below are the exact verification details and five minor exposition/precision polishes worth fixing in the final draft.

### Verified elements in §§2-4
- **§2 (Coning displacement and nerve factorization):** For a cover of $B(x, R)$ of multiplicity $\le n$ and mesh $m < R/(4n)$, the subcomplex $K_\partial$ of simplices whose cover sets share a point on $\partial B$ contains $p(\partial B)$, maps into $X \setminus \{x\}$ under $q$, and has $H_n(N, K_\partial; \mathbb{Z}) = 0$. All geodesics stay in $B(x, 3R/2)$, which lies inside $U(x, \rho(x)/2)$ under $10 R < \rho(x)$ (and hence under admissibility $100 R < \rho(x)$).
- **§2 (Cover width vs. polyhedral width and LLNR citation):** The compactness + refinement proof of $w(B) \le UW_{n-1}(B)$ is valid, and Liokumovich-Lishak-Nabutovsky-Rotman (arXiv:1905.06522v2, Theorem 1.5) literally states $UW_{m-1}(K) \le c(m) HC_m(K)^{1/m}$ for every compact metric space $K$ (equivalently Papasoglu, arXiv:1909.03738v2, Theorem 2.3).
- **§3 (Scale propagation, precompactness, and finite $\mathcal{H}^n(Y)$):** For $Y_j = B(x_j, 1/2)$ and $0 < s < 1/2$ with $t_j < s/10$, every $B(z, s/5)$ ($z \in Y_j$) is admissible ($\rho(z) > 99.5 > 20s$) and lies in $B(x_j, 1)$. Any $t_j$-ball meeting $B(z, s/5)$ has center within $3s/10 < s/3$ of $z$, so the center subsets for $s$-separated points in $Y_j$ are disjoint. Finitely many early $j$ with $t_j \ge s/10$ are compact, so $\sup_{j \ge 1} P(Y_j, s) < \infty$ for all $s > 0$, giving Gromov precompactness. Transferring $s$-separated sets in $Y$ to $(s/2)$-separated sets in $Y_j$ for large $j$ gives $P(Y, s) \le 2^n C' s^{-n}$ for all $0 < s < 1/2$, hence $\mathcal{H}^n(Y) < \infty$.
- **§3 (Boundary-safe width lower bound on $Y$):** Moving $y_j \in Y_j$ toward $x_j$ by $\min(d(y_j, x_j), s/4)$ places $B(z_j, s/8) \subset Y_j$ within $3s/8$ of $y_j$, so any Hausdorff subsequential limit $K \subset Y$ lies in $B_Y(y, 3s/8) \subset B_Y(y, s)$. The finite-cover shrinking (e.g., via Lebesgue number $\lambda$ and $F_i = \{p \in K : d(p, K \setminus U_i) \ge \lambda/2\}$) plus ambient thickening preserves strict mesh $< W$ and multiplicity $\le n$ by compactness of the $F_i$, yielding $w(B_Y(y, s)) \ge w(K) \ge s/(32n)$ for every $y \in Y$ (including boundary points) and $0 < s < 1/4$. Thus $\dim Y = n$ and $\Theta_*^n(Y, y) \ge c''_n > 0$ everywhere, matching David-Le Donne (arXiv:1807.02664v1, Theorem 1.1) and Kirchheim (1994, Lemma 4) without Csörnyei-Jones.
- **§4 (Cantor iteration and mass distribution):** Applying the contrapositive of §3 to the admissible half-radius ball $B(x, R/2)$ with $C = 2 \cdot 8^n$ and $\lambda = t_*/8 < 1/32$ gives $M = \lceil 2 \lambda^{-n} \rceil$ centers separated by $4\lambda R$, whose $\lambda R$-balls lie in $B(x, R)$, are admissible ($\rho(y_i) > 99.5 R > 100 \lambda R$), and have pairwise separation $\ge 2\lambda R$. Any ball of radius $r < \lambda^k R$ has diameter $< 2\lambda^k R$ and meets at most one level-$k$ ball, establishing both $P(B(x, R), t) \ge (4\lambda)^{n+\delta} (R/t)^{n+\delta}$ for all $0 < t < R$ and $\dim_{\rm H}(B(x, R)) \ge n + \delta(n)$ with $\delta(n) = \log(2)/\log(1/\lambda) > 0$.

### Five minor defects / precision fixes recommended for `../PACKING.md`
1. **Coning induction invariant in §1 and §2:** In §1 (line 22), stating the induction directly on `"within (k+1) D of every vertex"` loses a factor of $2$ unless one first inducts on distance to the **least (cone-apex) vertex** $v_0$: $d(q(z), v_0) \le k D$, from which $d(q(z), v_i) \le (k+1) D$ follows by one triangle inequality. Explicitly recording the least-vertex bound $A_k \le k D$ also makes the tight §2 bound $d(q(z), y) \le A_{n-1} + m \le (2n - 1) m < R/2$ (for $D = 2m$, $k \le n - 1$) completely transparent (whereas applying the looser $(k+1)D$ bound to $D = 2m$ would give $(2n+1)m$, exceeding $R/2$ at $m = R/(4n)$).
2. **Recentering covering balls inside $B(z, s/5)$ in §3 (line 59):** LLNR Theorem 1.5 bounds $HC_n(K)$ for $K = B(z, s/5)$ using balls centered in $K$. Because centers of the maximal $t_j$-separated set $A_j \subset B(x_j, 1)$ may lie outside $B(z, s/5)$ (up to distance $t_j$ past its boundary), note one sentence: each $B(a, t_j)$ meeting $K$ is contained in a ball of radius $2 t_j$ centered in $K$, which is absorbed into $c'_n$.
3. **Domain matching between §1 and §3 (lines 20 and 69):** If §1 triangulates a cube containing $D$, then §3 should state that $(E - z)/s$ becomes uniformly dense in that cube (equally true at a Lebesgue density point $z \in E$, using a larger Euclidean ball around $z$), rather than only in $D$.
4. **Variable reuse in §4 (lines 8 and 73):** The Claim uses $t \in (0, R)$ for the arbitrary packing scale, while §4 reuses $t$ for the fixed scale $t_* < \min(t_0(n, C), 1/4)$. Rename the fixed scale in §4 to $t_*$ (or $\tau$) and state explicitly that $c(n) = (4\lambda)^{n+\delta}$ handles both $t \ge 4\lambda R$ and $4\lambda^{k+1} R \le t < 4\lambda^k R$.
5. **§1 excision / support wording (line 32):** Note explicitly that $Z_K = (h|_K)^{-1}(0) = g((h \circ g)^{-1}(0))$ is compact in $K$, giving a class in $H^n_{Z_K}(K; \mathbb{Z}) \to H^n_c(K; \mathbb{Z})$ whose pullback along the proper map $V \to K$ and extension by zero to $\operatorname{int}(D)$ equals $(h \circ g)^*$ on $H^n_{Z_V}(\operatorname{int} D; \mathbb{Z}) \to H^n_c(\operatorname{int} D; \mathbb{Z}) \cong \mathbb{Z}$.

---

## 3. Strongest proved conditional theorems (including corrected cube-parametrization Hölder theorem)

### Theorem 1 (Universal Hausdorff dimension and packing gap)
For every $n \ge 5$, there exist $\delta(n) > 0$ and $c(n) > 0$ depending only on $n$ such that any non-manifold Busemann $G$-space $X$ of covering dimension $n$ satisfies $P(\bar{B}(x, R), t) \ge c(n) (R/t)^{n + \delta(n)}$ on every admissible ball ($100 R < \rho(x)$) and every $0 < t < R$, and $\dim_{\rm H}(U) \ge n + \delta(n)$ on every nonempty open subset $U \subset X$. Equivalently, if $X$ has one nonempty open subset with $\dim_{\rm H}(U) < n + \delta(n)$ (e.g., $\dim_{\rm H}(U) = n$ or $\mathcal{H}^n(U) < \infty$), or one sequence of admissible balls with $P(\bar{B}(x_k, R_k), \epsilon_k R_k) \le C \epsilon_k^{-n}$ ($\epsilon_k \to 0$), or one positive-measure $n$-rectifiable subset, then $X$ is a topological $n$-manifold.

### Theorem 2 (Anisotropic Hölder / Lipschitz radial geodesic coning via cube parametrizations)
Let $X$ be a Busemann $G$-space of covering dimension $n \ge 5$, and let $\delta(n) > 0$ be the universal constant of Theorem 1. Suppose there exist an admissible ball $B(o, R)$ ($100 R < \rho(o)$) and constants $C < \infty$, $\alpha \in (0, 1]$ such that for every $v, y, y' \in B(o, R)$ and every $s \in [0, 1]$, the radial geodesic contraction $J(v, y; s)$ satisfies
$$d\bigl(J(v, y; s),\, J(v, y'; s)\bigr) \;\le\; C \, d(y, y')^\alpha,$$
with
$$\sum_{j=0}^{n-1} \alpha^{-j} \;<\; n + \delta(n)$$
(in particular, any Lipschitz constant $C < \infty$ with $\alpha = 1$ suffices, with no $s$-factor required). Then $X$ is a topological $n$-manifold.

#### Proof
Cover $\bar{B}(o, R/4)$ by finitely many open sets of multiplicity $\le n+1$ and mesh $m < \frac{R}{16(n+1)}$, with finite nerve $N$ ($\dim N \le n$) and partition-of-unity map $p: \bar{B}(o, R/4) \to N$. Choose a fixed total ordering of the vertices of $N$ and build $q: N \to B(o, R/2)$ by geodesic coning each $k$-simplex $\Delta^k = [v_0, \dots, v_k]$ ($v_0 < \dots < v_k$) from $v_0$. By the least-vertex coning induction ($D = 2m$, $k \le n$), $d(q(p(z)), z) \le (2n+1)m < R/8$ on $\bar{B}(o, R/4)$. Thus the geodesic homotopy from inclusion to $q \circ p$ keeps $S(o, R/4)$ outside $B(o, R/8)$, so $(q \circ p)_*: H_n(\bar{B}(o, R/4), S(o, R/4)) \to H_n(X, X \setminus \{y\}) \cong \mathbb{Z}$ is an isomorphism for every $y \in B(o, R/8)$. Hence $B(o, R/8) \subset q(N)$.

To avoid the barycentric singularity near cone apices, parametrize each $k$-simplex image $q(\Delta^k)$ ($1 \le k \le n$) by the cube $[0, 1]^k$ via the surjective map
$$\Phi_0 = v_0, \qquad \Phi_k(s_1, \dots, s_k) := J\bigl(v_0,\, \Phi_{k-1}(s_2, \dots, s_k);\, s_1\bigr),$$
where $\Phi_{k-1}$ is the cube parametrization of the opposite face $[v_1, \dots, v_k]$. By construction $\Phi_k([0, 1]^k) = q(\Delta^k)$ and all intermediate points stay in $B(o, R/2)$. Because $s \mapsto J(v, w; s)$ is $R$-Lipschitz and $w \mapsto J(v, w; s)$ is $(C, \alpha)$-Hölder, induction on $k$ shows that varying coordinate $s_j$ alone ($1 \le j \le k$) changes $\Phi_k$ by at most $C_j |s_j - s'_j|^{\alpha^{j-1}}$, so
$$d\bigl(\Phi_k(s),\, \Phi_k(s')\bigr) \;\le\; \sum_{j=1}^k C_j \, |s_j - s'_j|^{\alpha^{j-1}} \qquad \forall s, s' \in [0, 1]^k.$$
For any $\epsilon \in (0, 1)$, subdividing coordinate $j$ of $[0, 1]^k$ into $\lceil \epsilon^{-1/\alpha^{j-1}} \rceil$ equal subintervals covers $\Phi_k([0, 1]^k)$ by $O(\epsilon^{-\sum_{j=0}^{k-1} \alpha^{-j}})$ sets of diameter $O(\epsilon)$. Summing over the finitely many simplices of $N$ (with $k \le n$) yields
$$\dim_{\rm H}\bigl(B(o, R/8)\bigr) \;\le\; \dim_{\rm H}\bigl(q(N)\bigr) \;\le\; \sum_{j=0}^{n-1} \alpha^{-j} \;<\; n + \delta(n)$$
(and $\mathcal{H}^n(B(o, R/8)) < \infty$ when $\alpha = 1$). Theorem 1 concludes that $X$ is a topological $n$-manifold. QED.

*Note on sharpness:* Using the cube parametrization $\Phi_k$ instead of barycentric simplex coordinates is essential: in barycentric coordinates $\lambda \in \Delta^k$, the base projection $\frac{1}{1-\lambda_0}(\lambda_1, \dots, \lambda_k)$ blows up as $\lambda_0 \to 1$, which would require an extra factor of $s$ in the contraction estimate. Cube parametrizations eliminate that requirement and also sharpen the exponent bound from $n/\alpha^{n-1}$ to $\sum_{j=0}^{n-1} \alpha^{-j}$.

---

### Theorem 3 (Verification of Astra's pure-topological fiber-diameter criterion and Secant-Avoidance Reduction)

1. **(Pure-topological fiber-diameter criterion, formalizing Astra's target in `../astra/ideas.md`):**
   For every $n \ge 5$, there exists $\delta_*(n) > 0$ depending only on $n$ such that if a Busemann $G$-space $X$ of covering dimension $n$ admits a continuous map $g: D^n \to B(o, R)$ (into a contractible normal ball, with **no** Lipschitz, Hölder, packing, or metric distortion hypothesis) satisfying $\operatorname{diam}_{D^n}(g^{-1}(x)) < \delta_*(n)$ for all $x \in X$, then $i(X) = 1$ and $X$ is a topological $n$-manifold.
   - *Proof outline (key topological lemma verified):* Compactness of $D^n$ and a partition of unity on $g(D^n)$ yield a continuous $h: X \to D^n$ with $\|h \circ g - \mathrm{id}_{D^n}\|_\infty < 1.5\delta$. Let $W$ be the component of $X \setminus g(\partial D^n)$ containing $g(D_{1/2})$. The compactly supported Čech cohomology argument gives $W \subset g(D^n)$ and properness + degree $\pm 1$ of $h|_{W \cap h^{-1}(B(0, 1/2))}$. For any ball $B(a, r) \subset B(0, 1/2)$, set $V_0 = W \cap h^{-1}(B(a, r))$ and $V_1 = W \cap h^{-1}(B(a, r + 3\delta))$. Since $g|_{g^{-1}(V_0)}: g^{-1}(V_0) \to V_0$ is proper of degree $\pm 1$ and factors through the contractible disk $B(a, r + 1.5\delta) \to V_1$:
     - Lifting $g|_{B(a, r+1.5\delta)}$ to the universal cover $\widetilde{V_1}$ forces $\pi_1(V_0) \to \pi_1(V_1)$ to be trivial (multiplicativity of proper degree forbids any nontrivial cover of $V_0$ inside $\widetilde{V_1}$).
     - Poincaré duality / Umkehr map $p^!$ on $\widetilde{V_1}$ forces $\tilde{H}_*(V_0; \mathbb{Z}) \to \tilde{H}_*(\widetilde{V_1}; \mathbb{Z})$ to vanish in all degrees.
     - **Postnikov / Whitehead tower induction for $\pi_k$ ($k \le n$):** If $Y_0 \to Y_1 \to \dots \to Y_M$ is a sequence of simply connected spaces where each step kills $\pi_j$ ($j \le k-1$), then composing $k-1$ steps makes $P_{k-1}(Y_0) \to P_{k-1}(Y_{k-1})$ nullhomotopic (stage-by-stage lifting into Eilenberg-MacLane fibers $K(\pi_j, j)$). Hence $Y_0 \to Y_{k-1}$ lifts to the $(k-1)$-connected cover $Y_{k-1}\langle k-1 \rangle$. Composing with another $(k-1)$-step map $F: Y_{k-1} \to Y_{2k-2}$ with $P_{k-1}(F) \simeq *$ factors $F \circ p: Y_{k-1}\langle k-1 \rangle \to Y_{2k-2}\langle k-1 \rangle$ through $Y_{k-1}$, and since $p_*: \pi_k(Y_{2k-2}\langle k-1 \rangle) \xrightarrow{\cong} \pi_k(Y_{2k-2})$, the map $\pi_k(Y_0) \to \pi_k(Y_{2k-2})$ factors through $H_k(Y_0) \to H_k(Y_{k-1}) = 0$.
     - Thus in $M(n)$ enlargements of radius $3\delta$ (total radius shift $3 M(n) \delta$), every inclusion $V_0 \hookrightarrow V_{M(n)}$ kills $\pi_j$ for all $j \le n$, whence nerve factorization on $h^{-1}(D_{1/4})$ and skeleton-by-skeleton homotopy extension make $h$ an $O_n(\delta)$-homotopy equivalence over $D^n$ (measured in $\mathbb{R}^n$). Choosing $\delta_*(n)$ so $O_n(\delta_*(n)) < \epsilon_{\rm Quinn}(n)$ yields $i(X) = 1$.

2. **(Secant-avoidance reduction for iterated radial flows):**
   Set $\delta = \frac{1}{2\sqrt{n}} \delta_*(n)$. Starting with $g_1(u_1) = H_{p_1}^{T_1 u_1}(x_0)$ and $g_2(u_1, u_2) = H_{p_2}^{T_2 u_2}(g_1(u_1))$ (which is unconditionally a topological embedding for any non-collinear $x_0, p_1, p_2$), define inductively $g_k(u, u_k) = H_{p_k}^{T_k u_k}(g_{k-1}(u))$ with growing scale $T_k = \frac{2}{\delta} \operatorname{diam}_X(g_{k-1}([-1, 1]^{k-1}))$. Then $|T_k(u_k - v_k)| = |d(p_k, g_{k-1}(u)) - d(p_k, g_{k-1}(v))| \le \operatorname{diam}(g_{k-1}) = \frac{\delta}{2} T_k$, so $|u_k - v_k| < \delta$ automatically at every collision. Therefore $g_k$ has $\ell^\infty$-fiber diameter $< \delta$ whenever $p_k \in S(x_0, R)$ avoids the compact macroscopic secant set
   $$\operatorname{Sec}_\delta(g_{k-1}) := \bigl\{H_{g_{k-1}(u)}^\tau(g_{k-1}(v)) : \|u - v\|_\infty \ge \delta,\; \tau \in [-2R, 2R]\bigr\}.$$
   Consequently, any non-manifold $G$-space of dimension $n \ge 5$ must exhibit **secant saturation**: at some stage $k \in \{3, \dots, n\}$, $\operatorname{Sec}_\delta(g_{k-1}) \supset S(x_0, R)$ for all admissible choices of tiny scales $T_1, \dots, T_{k-1}$.

---

### Proposition 4 (Exact packing bounds in dimension 2 and projective Crofton spaces)
1. Every $2$-dimensional Busemann $G$-space satisfies $P(T, \epsilon) \le C (\operatorname{perim}(T)/\epsilon)^2$ on every small geodesic triangle $T$ (hence $\mathcal{H}^2(B) < \infty$ and $\dim_{\rm H} = 2$), via strict convexity of small geodesic triangles, the Ambartzumian-Alexander positive Crofton measure on geodesics, and Haussler's VC-packing lemma (1995).
2. Every straight-line positive Crofton hyperplane metric on $\mathbb{R}^n$ (including all $\ell^1$ sums $|x - y| + \sum_k c_k |\phi_k(\langle x, e_k \rangle) - \phi_k(\langle y, e_k \rangle)|$ such as Fujioka-Gu `2608.20800v2` Appendix A) satisfies $P(B, \epsilon) \le C_n (M/\epsilon)^n$ and $\mathcal{H}^n(B) < \infty$.

---

## 4. Serious falsification controls (obstructions to naive proofs)

1. **Failure of Lipschitz and even Hölder geodesic contraction on straight 2D $G$-spaces (disproves universal applicability of Theorem 2's hypothesis):**
   On $\mathbb{R}^2$, consider the straight-line positive Crofton $G$-space metric $d(a, b) = |a - b| + W |f(a \cdot n) - f(b \cdot n)|$, where $n = (-3\epsilon, 1)/\sqrt{1 + 9\epsilon^2}$ is normal to the line $y = 3\epsilon(x - 0.4)$ and $f$ is a smooth ramp from $0$ to $1$ of half-width $0.05\epsilon$ centered on that line, with $W = 0.5$. For $p = (0, 0)$, $y = (1, 0)$, $z = (1, \epsilon)$: $d(y, z) = \epsilon$ (the strip misses segment $yz$), while the midpoints satisfy $m(p, y) \approx (0.4063, 0)$ and $m(p, z) \approx (0.5909, 0.5909\epsilon)$, giving $d(m(p, y), m(p, z)) \approx 0.3693$ and Lipschitz ratio $\approx 0.3693/\epsilon \to +\infty$ (verified numerically for $\epsilon = 10^{-2}, 10^{-4}, 10^{-6}$). The exact same blowup occurs for fixed-distance radial maps $H_p^t$. Summing strips with weights $W_k = 2^{-k}$ and $\epsilon_k = 2^{-2^k}$ densely in $\mathbb{R}^2$ produces a straight-line Busemann $G$-space with $\mathcal{H}^2(B) < \infty$ on which $y \mapsto J(p, y; 1/2)$ and $y \mapsto H_p^t(y)$ fail to be locally Hölder of **any** positive exponent $\alpha > 0$ on every open set.
2. **Correction after cross-review.** The earlier assertion that two sufficiently small closed balls can have disconnected intersection was false. A radial projection contracts the intersection, as proved in [the corrected note](../THREE-BALLS.md). The failure starts at three balls in the examples there. The examples on regularity in this section are exploratory and are not inputs to the packing theorem.
3. **Degeneration of iterated Krakus-Thurston radial motions:**
   - In $(\mathbb{R}^2, d_\phi)$, the level-changing motion $T(z, t)$ of `2609.21357v1` Lemma 2.2 has $\liminf_{t \to 0} (h(T(z, t)) - h(z))/t = 0$ on a comeager set.
   - In $(\mathbb{R}^3, d_{\phi, \psi})$ with distinct Hölder exponents $\alpha_1 > \alpha_2$, the $2 \times 2$ increment matrix of two level-changing motions $(T_2, T_3)$ on $S(p_1, r_1)$ degenerates to rank $1$ at cusp points.
4. **Pareto-antichain decoupling:**
   - Full oriented separation $d(p_i, y) > d(p_i, x)$ holds unconditionally for a countable dense $\{p_i\}$ in a surrounding annulus (no convexity needed), and the embedding step (Lemma 3.5 of `2608.20800v2`) is purely order-theoretic. Even in $(\mathbb{R}^2, d_\phi)$ with dense cusps, 3 distance functions still form an exact local Pareto antichain on an open ball. However, reducing countable separation to $|I| = n+1$ on a set of nonempty interior remains open without ball convexity.
5. **Failure of naive Fubini slice packing bounds (rook-tent obstruction):**
   - On $[0, 1]^2$, placing $\ell^\infty$ tent bumps of height $2^{-\alpha k}$ on $2^k$ rook-placed dyadic squares (at most one per row and column) yields finite length on every horizontal and vertical line yet $\dim_{\rm H} \ge 1/\alpha$ arbitrarily large. Thus slicing bounds alone do not yield an upper packing bound; unique geodesic extendability must enter essentially.

---

## 5. Exact remaining gap for the unrestricted Second Busemann Conjecture

No unrestricted proof of the Second Busemann Conjecture for $n \ge 5$ was established. The gap is now sharply localized to any one of three equivalent or sufficient missing geometric lemmas for an arbitrary $n$-dimensional Busemann $G$-space ($n \ge 5$):

1. **Missing Lemma G1 (Single-scale upper packing bound / dimension bound):** Produce one sequence of admissible balls $B(x_k, R_k)$ and scales $\epsilon_k \to 0$ with $P(\bar{B}(x_k, R_k), \epsilon_k R_k) \le C \epsilon_k^{-n}$ (or one nonempty open set with $\dim_{\rm H}(U) < n + \delta(n)$). Even for convex-ball $G$-spaces in dimensions $n \ge 3$ (already known to be manifolds by `2608.20800v2`), it remains open whether $\dim_{\rm H}(X) = n$ always holds; on the other hand, no Busemann $G$-space of any dimension $n$ with $\dim_{\rm H}(X) > n$ is known.
2. **Missing Lemma G2 (Secant avoidance / pure-topological small-fiber $D^n$-map):** Construct one continuous map $g: D^n \to B(o, R)$ with $\operatorname{diam}_{D^n}(g^{-1}(x)) < \delta_*(n)$ (for instance, rule out secant saturation $\operatorname{Sec}_\delta(g_{k-1}) \supset S(x_0, R)$ for $k = 3, \dots, n$).
3. **Missing Lemma G3 (Convexity-free Pareto reduction or $(n-2)$-regularity):** Extract either an $(n+1)$-tuple of distance functions with nonempty interior for the local Pareto-minimal set $H_{I, \delta}$, or an $(n-2)$-regular map $U \to \mathbb{R}^{n-2}$ in Opus's sense.

## References

- V. N. Berestovskii, D. M. Halverson, D. Repovs, *Locally G-homogeneous Busemann G-spaces*, Differential Geom. Appl. 29 (2011), 299-318, arXiv:1105.1439.
- G. E. Bredon, *Sheaf Theory*, 2nd ed., Springer GTM 170, 1997.
- G. C. David, E. Le Donne, *A note on topological dimension, Hausdorff measure, and rectifiability*, arXiv:1807.02664v1 (2018); citing D. Bate (arXiv:1712.07139) and B. Kirchheim (1994).
- T. Fujioka, S. Gu, *Busemann G-spaces with convex balls*, arXiv:2608.20800v2 (2026).
- T. Fujioka, S. Gu, *The disjoint disks property for Busemann G-spaces*, arXiv:2609.21357v1 (2026).
- D. Haussler, *Sphere packing numbers for subsets of the Boolean n-cube with bounded Vapnik-Chervonenkis dimension*, J. Combin. Theory Ser. A 69 (1995), 217-232.
- S. Ivanov, *On Helly's theorem in geodesic spaces*, Electron. Res. Announc. Math. Sci. 21 (2014), 109-112, arXiv:1401.6654v3.
- Y. Liokumovich, B. Lishak, A. Nabutovsky, R. Rotman, *Filling metric spaces*, Duke Math. J. (2022), arXiv:1905.06522v2.
- P. Papasoglu, *Uryson width and volume*, GAFA 30 (2020), arXiv:1909.03738v2.
- F. Quinn, *An obstruction to the resolution of homology manifolds*, Michigan Math. J. 34 (1987), 285-291.
- P. Thurston, *4-dimensional Busemann G-spaces are 4-manifolds*, Differential Geom. Appl. 6 (1996), 245-270.
