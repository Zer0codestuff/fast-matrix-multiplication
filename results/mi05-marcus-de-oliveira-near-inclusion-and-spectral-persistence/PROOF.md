# MI-05 (Marcus-de Oliveira): a dimension-free near-inclusion and persistence of the inclusion off the circle

**Status.** MI-05 is not resolved here. No counterexample was found and no unrestricted proof is given. This note proves two theorems valid in every order `n`:

1. **Theorem 1 (dimension-free near-inclusion).** For all normal `A, B` of any order, the distance from `det(A+B)` to the permutation polygon is at most `8 * diam^2 / max|P_sigma|`, and `det(A+B)` lies within `5 max_sigma |P_sigma - P_sigma0|` of every permutation product `P_sigma0`. The constants do not depend on `n`.
2. **Theorem 2 (spectral persistence).** If the inclusion holds for a list `a0` and all `b` near a generic `b0`, then it holds on an open set of pairs `(a, b)` in `C^n x C^n` adjacent to `(a0, b0)`: a full neighbourhood when `a0` is simple, and an open cone of splitting directions when `a0` has multiplicities.

With Huang's circle theorem, Theorem 2 answers, for generic partners, the perturbation question posed at the end of Huang's December 2026 preprint. A self-contained corollary gives explicit families of base points in every order without using that preprint.

## 0. Frontier, checked 27 December 2026

The baseline in the task brief (open for `n = 4`, structured cases only) is out of date. What I found:

| Source | Claim | How it is used here |
| --- | --- | --- |
| Drury, LAA 199 (1994) 329-338, [doi](https://doi.org/10.1016/0024-3795(94)90356-5) | `abs(det(X o U)) <= max_sigma prod abs(x_{i,sigma(i)})`, hence the modulus bound for normal sums | Lemma 1. Not new. Full text was not accessible to me; the statement is taken from the abstract and the repository below. A proof is included. |
| Holden, September 2026, in OpenProblemsInNLA | signed 14-term identity for `U(4)`, special classes of `U` | not used |
| Zheng, October 2026, [doi](https://doi.org/10.13140/RG.2.2.36790.25923) | proof for all complex normal pairs, `n = 4` | not used. A [public audit](https://github.com/g4nesh/math-commons/pull/67) (26 November 2026) had completed a first pass on 37 of 90 cases, found no false step, and stated that the theorem was not yet established. |
| Huang, December 2026, [arXiv:2612.30246](https://arxiv.org/abs/2612.30246) | all `n`, one spectrum on a circle or line, other spectrum arbitrary | used only in Corollary 2.2. Preprint; I read the argument but did not referee it. |
| Asiryan, December 2026, [arXiv:2612.28466](https://arxiv.org/abs/2612.28466) | real normal pairs, `n = 4` | not used |
| [ascendnoosphere/MOC](https://github.com/ascendnoosphere/MOC), November 2026 | many Lean and paper results, including the inclusion for `(a, tb)` with generic `a, b` and small `t`, and tiny explicit open spectral sets for `n = 4, 5` | prior art for the case "`a0` constant" of Theorem 2, which is **not** claimed here |

Huang's closing section says: "The stability estimate also suggests asking whether convex inclusion persists under perturbations of the spectrum on the generalized circle. The estimates proved here ... do not by themselves establish such a perturbation theorem, in particular when spectral multiplicities split." Theorem 2 addresses this.

I found neither Theorem 1(a)-(c) nor Theorem 2 in these sources or in web searches. That is a bounded search, not a proof of priority.

**Notation.** `X o U` is the entrywise product. For lists `a, b in C^n` and `V in U(n)`,

    D_V(a,b) = det(V diag(a) V* + diag(b)),    P_sigma(a,b) = prod_i (a_{sigma(i)} + b_i).

Rows index `b`, columns index `a`. With `X_ij = a_j + b_i` one has `X o V = V diag(a) + diag(b) V`, so

    D_V(a,b) = det(X o V) / det V,    P_sigma = prod_i X_{i,sigma(i)}.                     (0.1)

The permutation matrix `Pi_sigma` has ones at `(i, sigma(i))`. `T` is the group of diagonal unitaries. MI-05 asks whether `D_V(a,b)` lies in `conv{P_sigma}`.

---

## 1. The dimension-free near-inclusion

Let `X` be **any** complex `n x n` matrix, `U` unitary, and put

    D = det(X o U)/det U,   P_sigma = prod_i X_{i,sigma(i)},   H = conv{P_sigma},
    R = max_sigma |P_sigma|,   Delta = diam H.

### Lemma 1 (Drury). `|D| <= R`.

*Proof.* If `R = 0`, then every term of the Leibniz expansion of `det(X o U)` vanishes. Let `R > 0`. By linear programming duality for the assignment problem with weights `log|X_ij|` (pairs with `X_ij = 0` are forbidden) there are real `u_i, v_j` with `log|X_ij| <= u_i + v_j` and `sum u_i + sum v_j = log R`. Write `X_ij = e^{u_i} Y_ij e^{v_j}`, `|Y_ij| <= 1`. Then `|det(X o U)| = R |det(Y o U)|`. Each row of `Y o U` has Euclidean norm at most `1`, so Hadamard's inequality gives the claim. QED

### Theorem 1

For every `n`, every `X`, every unitary `U` and every `sigma0`:

* **(a)** `|D - P_sigma0| <= 5 max_sigma |P_sigma - P_sigma0|`.
* **(b)** Let `P_sigma0 != 0` and `delta = max_sigma |P_sigma/P_sigma0 - 1| <= 1/2`. For **every** decomposition `(|U_ij|^2) = sum_sigma lambda_sigma Pi_sigma` with `lambda >= 0`, `sum lambda = 1`,

      |D - sum_sigma lambda_sigma P_sigma| <= (25/4) delta^2 |P_sigma0|.

* **(c)** If `R > 0`, then `dist(D, H) <= 8 Delta^2 / R`.

By (0.1) all three statements hold for `D = det(A+B)` with `A, B` normal of any order.

MI-05 would give the constant `1` in (a) and the constant `0` in (c). Note that (c) is stronger than any bound by a multiple of `Delta` when the polygon is small compared with its distance from the origin.

### 1.1 A branch lemma

Permuting the columns of `X` and `U` together changes `det(X o U)` and `det U` by the same sign, so take `sigma0 = id`. Assume `P_id != 0` and `delta <= 1/2`. Dividing rows by `X_ii` (which divides `D` and every `P_sigma` by `P_id`), take `X_ii = 1`, `P_id = 1`. All `P_sigma` lie in the disc `|z-1| <= delta`, so `Log P_sigma` (principal) satisfies

    |Log P_sigma| <= rho := -log(1-delta),    |arg P_sigma| <= theta := arcsin(delta) <= pi/6.

Applied to transpositions this shows `X_ij X_ji != 0`. Replace `X` by `X_ij X_j1 / X_i1`, a diagonal similarity, which changes neither `D` nor any `P_sigma` nor the diagonal. Now `X_i1 = 1` for all `i`. Write `c2(i) = X_1i` (`= X_1i X_i1`, a transposition product, `i != 1`). For distinct `i, j, 1`, the product along the 3-cycle `i -> j -> 1 -> i` is `c3(i,j) = X_ij X_j1 X_1i = X_ij c2(i)`. Define

    l_ii = l_i1 = 0,   l_1j = Log c2(j),   l_ij = Log c3(i,j) - Log c2(i)   (i, j, 1 distinct).

Then `e^{l_ij} = X_ij` and `|Im l_ij| <= 2 theta`.

**Lemma 2.** `L_sigma := sum_i l_{i,sigma(i)} = Log P_sigma` for every `sigma`.

*Proof.* `e^{L_sigma} = P_sigma`, so `Im L_sigma` lies within `theta` of `2 pi Z`. If `|Im L_sigma| < 2 pi - theta`, then `L_sigma` is the principal logarithm. *Cycles.* For a transposition `(i j)`, `|Im(l_ij + l_ji)| <= 4 theta <= 2pi/3`. For a cycle `i_1 -> ... -> i_k -> i_1` with `k >= 3`, its sum equals the sum for `i_1 -> ... -> i_{k-1} -> i_1` plus `l_{i_{k-1} i_k} + l_{i_k i_1} - l_{i_{k-1} i_1}`. By induction the first is principal, with imaginary part at most `theta` in modulus, and the correction has imaginary part at most `6 theta`. The total is at most `7 theta <= 7pi/6 < 11pi/6 <= 2 pi - theta`. *Products of disjoint cycles.* Adding one cycle at a time adds two principal logarithms, with imaginary part at most `2 theta`. QED

### 1.2 Hadamard powers

Define the entire function

    F(lambda) = det( (e^{lambda l_ij})_{ij} o U ) / det U.

Then `F(0) = 1` and `F(1) = D` (in the normalisation `P_id = 1`). Lemma 1 applies to the matrix `(e^{lambda l_ij})` for each complex `lambda`. Since `max_sigma |e^{lambda L_sigma}| <= e^{rho |lambda|}` by Lemma 2,

    |F(lambda)| <= e^{rho |lambda|}   for all lambda in C.                                  (1.1)

This is the step that removes the dimension. Write `F = sum f_k lambda^k`. Cauchy's estimate on `|lambda| = k/rho` gives

    |f_k| <= (e rho / k)^k,  k >= 1.                                                         (1.2)

By Jacobi's formula `f_1 = tr((l o U)U*) = sum_ij |U_ij|^2 l_ij = sum_sigma lambda_sigma L_sigma` for every decomposition as in (b). Hence `|f_1| <= rho`.

### 1.3 Proof of Theorem 1

Put `S(rho) = sum_{k>=2} (e rho/k)^k`.

**(b)** By (1.2), `|D - 1 - f_1| <= S(rho)`. Also `|P_sigma - 1 - L_sigma| <= e^rho - 1 - rho`, because `P_sigma = e^{L_sigma}`. Averaging with `lambda`,

    |D - sum lambda_sigma P_sigma| <= S(rho) + e^rho - 1 - rho.

As a function of `delta`, `rho = sum delta^m/m` has nonnegative Taylor coefficients, so the right side is a power series in `delta` with nonnegative coefficients starting at `delta^2`. Its quotient by `delta^2` is nondecreasing, hence at most its value at `delta = 1/2` (`rho = log 2`), which is at most `6.0002 < 25/4` (exact rational bound in `verify.py`).

**(a)** If `P_sigma0 = 0`, this is Lemma 1. Otherwise normalise as above. If `delta <= 1/2`, then `|D-1| <= rho + S(rho) <= 3.78 delta`, by the same monotonicity argument for the quotient by `delta`. If `delta > 1/2`, then `|D| <= R <= 1 + delta` gives `|D-1| <= 2 + delta < 5 delta`.

**(c)** Choose `sigma0` with `|P_sigma0| = R`. Then `delta R <= Delta`. If `Delta <= R/2`, (b) gives `dist(D,H) <= (25/4) Delta^2/R`. If `Delta > R/2`, Lemma 1 gives `dist(D,H) <= |D - P_sigma0| <= 2R < 8 Delta^2/R`. QED

### 1.4 Consequences and limits

* **Certified inclusion.** Under the hypothesis of (b), if some Birkhoff average `sum lambda_sigma P_sigma` is the centre of a disc of radius `(25/4) delta^2 |P_sigma0|` contained in `H`, then `D in H`. For a complex Hadamard matrix `U` of any order (`|U_ij|^2 = 1/n`), `lambda` may be uniform, so `D` is within `(25/4) delta^2 |P_sigma0|` of the centroid of the `n!` products.
* **The quadratic order is optimal for general `X`.** Let `U = (I-K)(I+K)^{-1}` with `K = [[0,1,1],[-1,0,i],[-1,i,0]]` and `X = 1 + E/N` entrywise, where `E` has nonzero entries `E_12 = 1`, `E_23 = 2`, `E_31 = 1`. All `P_sigma` are positive reals, so `H` is a real segment of length `O(1/N)`, while `Im D = -(2/5) N^{-2} + O(N^{-3})`. Hence the inclusion itself **fails** for general `X`, and no argument that uses only Hadamard products can prove MI-05. Any improvement of (c) must use that `X_ij = a_j + b_i`. This is not a counterexample to MI-05: that `X` is not of this form.

---

## 2. Persistence of the inclusion under spectral perturbation

### 2.1 Statement

Let `n >= 3` and let `a0 in C^n` be nonconstant. An *assignment* is a rearrangement `p` of the list `a0`; `P_p(b) = prod(p_i + b_i)`. The class `[p]` is the set of `sigma in S_n` with `a0_{sigma(i)} = p_i` for all `i`. If `a0` is simple, each class has one element. Consider `b0 in C^n` with

* **(L)** the inclusion holds for `(a0, b)`, all `V in U(n)` and all `b` in a neighbourhood of `b0`;
* **(H)** the entries of `b0` are distinct; `conv{P_p(b0)}` has nonempty interior; each of its edges contains the products of exactly two assignments, its endpoints; no vertex is `0`.

**Lemma 3.** For each nonconstant `a0`, (H) is an open condition and holds on a dense set of `b0`.

*Proof.* Openness is clear. If three distinct assignments had collinear products on an open set, then `(P_q-P_p)/(P_w-P_p)` would be a real constant `x`. Comparing coefficients of `prod_{l != i} b_l` gives `q - p = x(w - p)`. But `p, q, w` are distinct vectors of equal Euclidean norm, and a real line meets a sphere in at most two points. The same coefficients show that distinct assignments have distinct products. As there are at least three assignments, the products are generically distinct and in general position. The conditions `P_p != 0` and `b_i != b_j` are generic. QED (This is Huang's Lemma on condition (H), with two extra conditions.)

For a vertex `p` let `tau^p_i = prod_{l != i}(p_l + b0_l)` and, for `sigma in [p]` and `c in C^n`, `Lambda_sigma(c) = sum_i c_{sigma(i)} tau^p_i`. Then

    P_sigma(a0 + t c, b0) = P_p(b0) + t Lambda_sigma(c) + O(t^2).

Let `w_1, w_2` be the outer unit normals of the two edges at `p`. We call `c` *generic* if for each vertex `p`:

* **(G1)** the numbers `Lambda_sigma(c)`, `sigma in [p]`, are distinct and no three are collinear;
* **(G2)** `Re w_i(Lambda_sigma - Lambda_sigma') != 0` for distinct `sigma, sigma' in [p]`, `i = 1, 2`.

(Directions act by `z -> Re(w z)`.) This is an open condition on `(c, b0)`. It is dense in `c`: the coefficient vector of `Lambda_sigma` is a rearrangement of `tau^p`, these rearrangements are distinct for distinct `sigma in [p]` since the `tau^p_i = P_p/(p_i + b0_i)` are distinct within each group of equal `p_i`, and the equal-norm argument of Lemma 3 applies. If `a0` is simple, every `c` is generic.

> **Theorem 2.** Assume (L) and (H).
> 1. If `a0` is simple, the inclusion holds for all `(a, b)` in a neighbourhood of `(a0, b0)` in `C^n x C^n`.
> 2. In general, let `c` be generic. There are `r > 0` and neighbourhoods `N_c`, `N_b` of `c`, `b0` such that the inclusion holds for `(a0 + t c', b)` for all `0 < t < r`, `c' in N_c`, `b in N_b`.
>
> In both cases the inclusion holds on a nonempty open subset of `C^n x C^n` whose closure contains `(a0, b0)`.

**Corollary 2.1 (self-contained).** Let `n >= 4` and let `a0` have exactly two distinct values, with any multiplicities. For all `b0` in an open dense set and all `c` in an open dense set, the inclusion holds for all pairs near `(a0 + tc, b0)`, for all small `t > 0`. For generic choices neither `a` nor `b` is concyclic or collinear.

*Proof.* We need (L) for all `b`. This is classical; here is a short proof. Let `V diag(a0) V* = beta I + (alpha - beta) Q`, `Q` a projection of rank `r`. For a subset `J` of rows, Cauchy-Binet gives `det Q_JJ = sum_{R contains J, |R| = r} det Q_RR`, and `sum_{|R|=r} det Q_RR = 1`. Expanding in principal minors,

    D_V(a0,b) = sum_{|R|=r} det(Q_RR) prod_{i in R}(alpha + b_i) prod_{i not in R}(beta + b_i),

a convex combination of permutation products. Apply Theorem 2 and Lemma 3. Lists with four concyclic or collinear entries lie in a proper real algebraic subset. QED

**Corollary 2.2 (uses Huang, arXiv:2612.30246, Theorem 1.1).** Let `M_n` be the closed set of pairs `(a, b)` for which MI-05 holds for all `V`. For every `n` the closure of the interior of `M_n` contains every pair with one spectrum on a circle or a line. If `a0` is a simple list on a circle or line, then for all `b0` in an open dense set the inclusion holds in a full neighbourhood of `(a0, b0)`.

*Proof.* (L) holds for every `b` by Huang's theorem; use Lemma 3, Theorem 2 and density. Constant `a0` are limits of nonconstant ones. The roles of `a` and `b` are symmetric. QED

So for generic partners the answer to Huang's question is yes, for simple spectra in every direction and for split multiplicities in generic directions.

### 2.2 The cascade lemma

`d` denotes distance; submanifolds may have components of different dimension.

**Lemma 4.** Let `M` be a compact Riemannian manifold, `Z subset C subset M` compact submanifolds, `Y` a compact parameter set, and `h(x,t,y)` smooth on `M x [0,t0]`, with all derivatives in `(x,t)` continuous in `(x,t,y)`. Suppose that for some `k > 0` and all `y`:

1. `h(x,0,y) >= k d(x,C)^2`;
2. `h_1(x,y) := d/dt h(x,0,y) >= k d(x,Z)^2` for `x in C`;
3. `h` and its `x`-differential vanish on `Z` for all `t`.

Then there is `r > 0` with `h >= 0` for `0 <= t <= r`.

*Proof.* Write `h = h(x,0) + t h_1 + t^2 g`. By 3, `h_1` and `g` vanish to second order on `Z`, so `|g| <= K d(x,Z)^2` and `|dh_1| <= K d(x,Z)`. Let `xbar` be a nearest point of `C` to `x`, `u = d(x,C)`, `v = d(xbar,Z)`. Along a shortest geodesic from `xbar` to `x` the distance to `Z` is at most `u + v`, so `h_1(x) >= k v^2 - K(u+v)u`. Therefore

    h >= k u^2 + t k v^2 - tK u^2 - tK uv - 2 t^2 K (u^2 + v^2).

Since `K u v <= (k/4) v^2 + (K^2/k) u^2`, this is at least `u^2 (k - O(t)) + t v^2 (3k/4 - O(t))`. QED

### 2.3 The critical set at `t = 0`

Let `G` be the group of unitaries commuting with `diag(a0)`; `T subset G`. For an assignment `p` fix `sigma_p in [p]` and `Pi_p = Pi_{sigma_p}`. Then `V diag(a0) V* = diag(p)` if and only if `V in Pi_p G`. If `p, q` differ exactly in positions `j, k` (an *exchange*), let `U_jk` be the copy of `U(2)` acting on coordinates `j, k`, and

    C_pq = U_jk Pi_p G  (exchange),      C_pq = Pi_p G  u  Pi_q G  (otherwise).

These are orbits, or a union of two orbits, of compact groups, hence compact submanifolds.

**Lemma 5.** Assume (L), (H). Let `[P_p, P_q]` be an edge at `b0` with outer normal `w`, and `h_0(V) = Re w(P_p(b0) - D_V(a0,b0)) >= 0`. The zero set of `h_0` is `C_pq`, and `h_0(V) >= k d(V, C_pq)^2` for some `k > 0`.

*Proof.* *Zero set* (Huang's argument for extremal bases, repeated for completeness). For `b` near `b0` put `Psi_V(b) = (D_V(a0,b) - P_p(b))/(P_q(b) - P_p(b))`. The edge persists for `b` near `b0`, so by (L) the holomorphic function `Psi_V` has imaginary part of a constant sign, say `>= 0`, and `h_0(V) = |P_q - P_p| Im Psi_V(b0)`. If this is zero, the minimum principle makes `Psi_V` a real constant `gamma`, and `gamma in [0,1]` because `D_V` lies in the polygon. So `D_V = (1-gamma)P_p + gamma P_q` for all `b`. Let `S = V diag(a0) V*`, `e_i = q_i - p_i`, `s = gamma(1-gamma)`. Comparing the coefficients of degree `n-1` and `n-2` in `b`,

    S_ii = p_i + gamma e_i,      S_il S_li = -s e_i e_l   (i != l).                         (2.1)

Put `A = sum|e_i|`, `B = sum|e_i|^2`. As `||S||_F^2 = sum|p_i|^2 = sum|q_i|^2`, (2.1) gives `sum_{i != l}|S_il|^2 = sB`, while the inequality `|x|^2 + |y|^2 >= 2|xy|` gives `sum_{i != l}|S_il|^2 >= |s|(A^2 - B)`. Since `sum e_i = 0`, every `|e_i| <= A/2`, so `A^2 >= 2B`, with equality only if exactly two `e_i` are nonzero, that is, for an exchange. If `s = 0`, then `S` is `diag(p)` or `diag(q)`. If `s > 0`, then `p, q` form an exchange, `|S_il| = |S_li|`, and all off-diagonal entries outside `{j,k}` vanish. Thus `S = W diag(p) W*` with `W in U_jk`, and `V in C_pq`. Conversely, for `W in U_jk` and `gamma = |W_jk|^2`, expanding the `2 x 2` block gives

    D_{W Pi_p g}(a0,b) = (1-gamma) P_p(b) + gamma P_q(b),                                   (2.2)

so `h_0 = 0` on `C_pq`.

*Nondegeneracy.* Let `V_0 in C_pq`, `K` skew-Hermitian, `V_s = e^{sK}V_0`. Expand `Im Psi_{V_s}(b) = s u_1(b) + s^2 u_2(b) + O(s^3)`, locally uniformly in `b`, with `u_1, u_2` pluriharmonic. Nonnegativity for both signs of `s` gives `u_1 = 0`, then `u_2 >= 0`. Suppose `u_2(b0) = 0`. The minimum principle gives `u_2 = 0`. A holomorphic function with zero imaginary part is constant, so `Psi_{V_s} = gamma_s + O(s^3)` with `gamma_s` real and independent of `b`. Consequently (2.1) holds for `S(s) = V_s diag(a0) V_s*` with `gamma_s` up to `O(s^3)`, and with `s_* = gamma_s(1-gamma_s)`

    |s_*|(A^2 - B) - O(s^3) <= sum_{i != l}|S_il(s)|^2 = s_* B + O(s^3).

If `p, q` are not an exchange, `A^2 > 2B` forces `s_* = O(s^3)`, so all off-diagonal entries of `S(s)` are `O(|s|^{3/2})`. In the exchange case `A^2 = 2B`, the two entries at `{j,k}` already contribute at least `|s_*|B - O(s^3)`, so all other off-diagonal entries are `O(|s|^{3/2})`. Since `S(s) = S(0) + s[K,S(0)] + O(s^2)`, the matrix `[K, S(0)]` vanishes off the diagonal in the first case, and outside the `{j,k}` block in the second. (Its diagonal entries outside the block vanish because `S(0)` is diagonal there.) In the first case `K` commutes with `diag(p)` (or `diag(q)`), so it is tangent to `Pi_p G` (or `Pi_q G`). In the second let `K'` be the `{j,k}` block of `K`. As `S(0)` is block diagonal, `[K - K', S(0)] = 0`. The curves `e^{sK'}V_0` and `e^{sK''}V_0` with `K''` commuting with `S(0)` stay in `C_pq`, so `K` is tangent to `C_pq`.

Hence the Hessian of `h_0` along `C_pq` is positive on normal directions. By compactness `h_0 >= k d^2` near `C_pq`, and `h_0` is bounded below by a positive constant elsewhere. QED

**Lemma 6.** Let `p` be a vertex and `w_0` strictly between the normals `w_1, w_2` of its edges. Then `Re w_0(P_p - D_V(a0,b0)) >= k d(V, Pi_p G)^2`.

*Proof.* `w_0` is a positive combination of `w_1, w_2`, so the left side is a positive combination of the two functions `h_0` of Lemma 5. Their common zeros satisfy `D_V = P_p`, that is `gamma = 0`, so `V in Pi_p G`. A tangent vector `K` at such a point annihilated by both Hessians has `K_il = 0` whenever `p_i != p_l`, except possibly for `{i,l}` equal to the exchange pair of the first edge and also of the second. The two edges end at different assignments, so the pairs differ, `K` commutes with `diag(p)`, and `K` is tangent to `Pi_p G`. QED

### 2.4 Exact edge families for perturbed spectra

**Lemma 7.** Let `sigma` be a permutation, `s = (j k)`, `rho = sigma o s`, and `Z = U_jk Pi_sigma T`. For **all** `(a,b)` and `V = W Pi_sigma g in Z`, `D_V(a,b) = (1-gamma)P_sigma + gamma P_rho` with `gamma = |W_jk|^2`. If `Re w P_sigma = Re w P_rho`, then `Re w D_V` has zero differential in `V` along `Z`. Also `D_V` has zero differential in `V` along `Pi_sigma T`, for every `sigma`.

*Proof.* The formula is (2.2). `D_V` is invariant under left and right multiplication of `V` by diagonal unitaries. Let `V_0 = W Pi_sigma g in Z` and let `K` be skew-Hermitian with nonzero entries only at `(i,l), (l,i)`, `{i,l} != {j,k}`, `i != l`. Choose a diagonal unitary `Theta` with equal entries at `j, k` and with `Theta K Theta* = -K`. This is possible because `{i,l} != {j,k}`. `Theta` commutes with `W`, so `Theta* V_0 = V_0 g'` with `g' in T`, and `D_{exp(-sK)V_0} = D_{Theta exp(sK) Theta* V_0} = D_{exp(sK)V_0}`. The derivative along `K` is zero. For `K` diagonal or supported on the block `{j,k}`, the curve stays in `Z`, where `Re w D_V` is constant. On `Pi_sigma T` the same argument works for every pair `i != l`. QED

### 2.5 First-order splitting on the critical set

Let `m_sigma(Q) = sum_i (1 - |Q_{i,sigma(i)}|^2)`. Replacing the entries at `(i,sigma(i))` by their phases and all others by zero gives

    d(Q, Pi_sigma T)^2 <= 2 m_sigma(Q)   (Frobenius distance).                              (2.3)

For `V in Pi_p G`, `(|V_ij|^2)` is a convex combination of `Pi_sigma`, `sigma in [p]` (Birkhoff inside each group), and

    d/dt D_V(a0+tc, b)|_{t=0} = psi_p(V) := sum_{i,j} |V_ij|^2 c_j tau^p_i = sum_{sigma in [p]} lambda_sigma Lambda_sigma.

For an exchange `p, q` at `j, k`, `V = WQ` with `W in U_jk`, `Q in Pi_p G`, `gamma = |W_jk|^2`,

    d/dt D_V(a0+tc, b)|_{t=0} = (1-gamma) psi_p(Q) + gamma psi_q(sQ),                      (2.4)

where `sQ` is `Q` with rows `j, k` interchanged. Indeed the derivative is `tr(L' Q diag(c) Q*)` with `L' = W* adj(S_0 + diag b) W`. `Q diag(c) Q*` is multiplied only against entries `L'_{ii'}`. Those with `p_i = p_{i'}`, `i != i'`, vanish: `L'` is block diagonal with one block on `{j,k}`, and `p_j != p_k`. For `p_i != p_{i'}` the entry `(Q diag(c) Q*)_{ii'}` vanishes. For `i` outside `{j,k}`, `L'_ii = (1-gamma)tau^p_i + gamma tau^q_i`. `L'_jj` is the derivative of the block determinant `(1-gamma)(x+b_j)(y+b_k) + gamma(y+b_j)(x+b_k)` in `x` at `(p_j,p_k)`, times the other factors, which is `(1-gamma)tau^p_j + gamma tau^q_k`. Likewise for `k`.

### 2.6 Proof of Theorem 2

Suppose the theorem fails. In case 2 there are `t_v -> 0+`, `c_v -> c`, `b_v -> b0` and `V_v` with `D_v = D_{V_v}(a_v, b_v)` outside the polygon `Q_v` of `(a_v, b_v)`, `a_v = a0 + t_v c_v`. In case 1 there are `(a_v,b_v) -> (a0,b0)` with this property. By (L) `a_v != a0`, and we put `t_v = |a_v - a0|`, `c_v = (a_v - a0)/t_v`, and pass to a subsequence with `c_v -> c`. The limit polygon has interior, so `Q_v` has interior for large `v`. Hence some edge of `Q_v`, with outer normal `w_v` and endpoints `P_sigma != P_sigma'`, satisfies

    Re w_v D_v > Re w_v P_sigma = Re w_v P_sigma' = max over all products.                 (2.5)

Pass to a subsequence with `sigma, sigma'` fixed and `w_v -> w_0`. Let `sigma in [p]`, `sigma' in [p']`. In the limit `P_p(b0)`, `P_p'(b0)` are both extreme in direction `w_0`. By (H), either `p = p'`, or `[P_p, P_p']` is an edge with normal `w_0`.

In both cases dividing `Re w_v(P_{sigma''} - P_sigma) <= 0` by `t_v` for `sigma'' in [p]` gives

    Re w_0 Lambda_{sigma''}(c) <= Re w_0 Lambda_sigma(c),   sigma'' in [p],                (2.6)

and similarly for `sigma'` in `[p']`.

**Case A: `p = p'`.** (Impossible if `a0` is simple.) Equality holds in (2.6) for `sigma''= sigma'`, so by (G2) `w_0` is not an edge normal at `p`, and by (G1) all other `sigma'' in [p]` satisfy (2.6) strictly, with gap at least `g > 0`. The vector `(P_sigma' - P_sigma)(a0 + tc', b)/t` is smooth in `(t,c',b)` and nonzero near `(0,c,b0)`. Let `w = w(t,c',b)` be the unit normal to it that is close to `w_0`; then `w_v = w(t_v,c_v,b_v)`. Put

    h(V,t,y) = Re w (P_sigma(a0+tc',b) - D_V(a0+tc',b)),    y = (c',b).

Apply Lemma 4 with `C = Pi_p G`.

*Hypothesis 1.* At `y_0 = (c,b0)` this is Lemma 6. For `y` near `y_0`, (L) and (H) still hold, `w(0,y)` stays strictly between the edge normals, and `h(.,0,y)` vanishes to second order on `C`. It is `C^2`-close to `h(.,0,y_0)`, so `|h(V,0,y) - h(V,0,y_0)| <= o(1) d(V,C)^2`.

*The set Z.* `sigma` and `sigma'` differ by a single cycle. Otherwise let `sigma_1` agree with `sigma'` on one cycle support and with `sigma` elsewhere, and `sigma_2` conversely off that support. Both lie in `[p]`, and `Lambda_{sigma_1} + Lambda_{sigma_2} = Lambda_sigma + Lambda_sigma'`, so both attain equality in (2.6), a contradiction. If the cycle is a transposition `(j k)`, put `Z = U_jk Pi_sigma T`. Otherwise put `Z = Pi_sigma T u Pi_sigma' T`. In both cases `Z subset C`.

*Hypothesis 3* is Lemma 7.

*Hypothesis 2.* On `C`, `D_V(a0,b) = P_p(b)`, so the derivative of `w` does not contribute and

    h_1 = Re w_0 (Lambda_sigma - sum lambda_{sigma''} Lambda_{sigma''}) >= g (1 - lambda_sigma - lambda_sigma') >= (g/n) m,

where `m` is the mass of `(|V_ij|^2)` outside the union of the supports of `Pi_sigma, Pi_sigma'`, and `m_i` is the part of it in row `i`. It remains to bound `d(V,Z)^2` by a constant times `m`.

* *Transposition.* Replace the entries `(i,sigma(i))`, `i != j,k`, by phases, and the `2 x 2` block on rows `j,k` by its unitary polar factor. If its singular values are `x_1, x_2 <= 1`, the cost is `sum(1-x_r)^2 <= sum(1-x_r^2) = m_j + m_k`. So `d(V,Z)^2 <= 2m`.
* *Cycle of length at least 3.* On the cycle write `sigma'(i) = sigma(kappa(i))`, `x_i = V_{i,sigma(i)}`, `y_i = V_{i,sigma'(i)}`. Rows `i` and `kappa(i)` have only the column `sigma(kappa(i))` in common in the two supports, because `kappa^2(i) != i`. Orthogonality of these rows and the Cauchy-Schwarz inequality give `|y_i||x_{kappa(i)}| <= sqrt(m_i) + sqrt(m_{kappa(i)})`, so `|y_i|^2 |x_{kappa(i)}|^2 <= 2m`. The column gives `1 - m <= |y_i|^2 + |x_{kappa(i)}|^2 <= 1`. Let `m <= 1/100` and `eta = |y_i|^2`. Then `eta(1-m-eta) <= 2m`. The left side is concave in `eta` and exceeds `2m` at `4m` and at `1-4m`, so `eta < 4m` or `eta > 1-4m`. Since `|y_{kappa(i)}|^2` differs from `eta` by at most `m`, the same alternative holds along the whole cycle. In the first case `m_sigma(V) <= m + 4nm`. In the second `|x_{kappa(i)}|^2 < 4m`, and `m_sigma'(V) <= m + 4nm`. By (2.3), `d(V,Z)^2 <= 2(1+4n)m`. If `m > 1/100`, then `d(V,Z)^2 <= 4n <= 400nm`.

All bounds hold for `y` near `y_0` with `g` replaced by `g/2`. Lemma 4 gives `h >= 0` for small `t` and `y` near `y_0`, which contradicts (2.5).

**Case B: `[P_p,P_q]`, `q = p'`, is an edge.** Write `rho = sigma'`. By (2.6) and (G2), `sigma` and `rho` are the unique maximisers of `Re w_0 Lambda` in `[p]` and `[q]`, with gap at least `g > 0` (no condition if a class has one element). Let `w(t,y)` be the outer unit normal to `P_rho - P_sigma`, smooth near `(0,y_0)`, and define `h` as in Case A. Apply Lemma 4 with `C = C_pq`. Hypothesis 1 is Lemma 5, uniformly near `y_0` as before.

*Derivative on C.* Let `h_p = Re w_0 Lambda_sigma`, `h_q = Re w_0 Lambda_rho`. Differentiating `Re w(P_sigma - P_rho) = 0` at `t = 0` gives `Re w'(P_p - P_q) = -(h_p - h_q)`. For an exchange and `V = WQ` as in (2.4), `D_V(a0,b) = (1-gamma)P_p + gamma P_q`, hence

    h_1 = (1-gamma)[h_p - Re w_0 psi_p(Q)] + gamma [h_q - Re w_0 psi_q(sQ)]
        >= (g/n) [ (1-gamma) m_sigma(Q) + gamma m_rho(sQ) ].                                (2.7)

If `p, q` are not an exchange, then on `Pi_p G` one has `h_1 >= (g/n) m_sigma(V)`, and on `Pi_q G` one has `h_1 >= (g/n) m_rho(V)`.

*(B1) Exchange with `rho = sigma o s`.* Put `Z = U_jk Pi_sigma T`. Now `m_rho(sQ) = m_sigma(Q)`, so `h_1 >= (g/n)m_sigma(Q)`, and `d(V,Z)^2 <= 2 m_sigma(Q)` by (2.3). Hypothesis 3 is Lemma 7. If `a0` is simple, then `[p]` and `[q]` are singletons, every exchange edge is of this type, `Z = C`, and `h_1 = 0` on `C`.

*(B2) Exchange with `rho != sigma o s`.* Put `Z = Pi_sigma T u Pi_rho T subset C`. Hypothesis 3 is Lemma 7. For hypothesis 2 let `gamma <= 1/2`; the case `gamma > 1/2` follows by exchanging `p` and `q` and writing `V = (Ws)(sQ)`. Let `m = m_sigma(Q)`. Some row `i` has `sigma(i) != rho(s(i))`, so `m_rho(sQ) >= |Q_{i,sigma(i)}|^2 >= 1 - m`. Thus `h_1 >= (g/n)[m/2 + gamma(1-m)]`. If `m <= 1/2`, this is at least `(g/2n)(m + gamma)`. Moreover `W` is within squared distance `4 gamma` of `T`, so `d(V, Pi_sigma T)^2 <= 2(4 gamma + 2m)`. If `m > 1/2`, then `h_1 >= g/(4n)` while `d(V,Z)^2 <= 4n`.

*(B3) No exchange.* Put `Z = Pi_sigma T u Pi_rho T`, use (2.3) on each component of `C`, and Lemma 7. If `a0` is simple, `Z = C` and `h_1 = 0` on `C`.

In each case Lemma 4 gives `h >= 0` for small `t` and `y` near `y_0`, contradicting (2.5). In case 1 the genericity conditions are empty, so every limit direction `c` is allowed and the argument covers a full neighbourhood of `(a0,b0)`. The final assertion of the theorem is immediate: in case 2 the set of all `(a0 + tc', b)` with `0 < t < r`, `c' in N_c`, `b in N_b` is open. QED

---

## 3. Counterexample search (numerical, proves nothing)

All runs used double precision and exact enumeration of the `n!` products. "Excess" is `Re(w D) - max_sigma Re(w P_sigma)` divided by the size of the polygon.

| Search | Volume | Largest excess |
| --- | --- | --- |
| joint gradient ascent over `(a, b, U)`, `n = 4` / `n = 5` | 2600 / 800 runs | `6e-16` / `5e-15` |
| the same for the first-order limit at Hermitian pairs, `n = 4` / `5` | 1800 / 700 runs | `2e-15` / `3e-15` |
| the same for a quadratic limit functional of small spectra, `n = 4` / `5` | 2200 / 800 runs | `6e-16` / `4e-16` |
| fixed structured spectra (hexagonal, triangular, pentagonal, square lattice, near-collinear, two circles, Gaussian), ascent over `U` in edge directions, `n = 4` / `5` / `6` | 32128 / 23936 / 9792 ascents | `3e-15` / `2e-15` / `1e-15` |
| test of Theorem 2, `n = 4`, `t = 0.001, 0.01, 0.05`, simple and split `a0`, 48 ascents per edge | 6 configurations | `7e-16` |
| Theorem 1, general random `X`, `n = 3..6` | 163982 samples | ratio in (a) at most `1.030`; second-order ratio in (b) at most `0.63` |
| Theorem 1, normal-pair form `X = 1 + xy^T` up to scaling, `n = 3..6` | 165957 samples | ratio in (a) at most `0.990`; second-order ratio in (b) at most `0.66` |

In the first five rows the excess is at rounding level. Most joint-ascent runs end at generalized permutation matrices, so that search is weak evidence. The fixed-spectra search is more informative: about 28 percent of its ascents ended at unitaries with more than `n + 2` nonzero entries (partly because many of these spectra have repeated eigenvalues), again without excess above rounding error. A ratio above `1` in (a) for a normal pair would violate MI-05. The value `1.030` occurs only for general `X`, where the inclusion is false (Section 1.4); in the normal-pair class the ratio stayed below `1`.

## 4. Scope and open gaps

* MI-05 remains open for all `n >= 5`. For `n = 4` it rests on Zheng's preprint, which I did not verify.
* Theorem 1 gives near-inclusion, not inclusion. The constants `5` and `8` are not optimal. Whether the bound in (c) can be improved to a higher power of `Delta` for actual normal pairs is open here.
* Theorem 2 is qualitative. The radius depends on `(a0, b0, c)` through compactness and is not computed. It gives no uniform neighbourhood of the circle locus, and says nothing at partners `b0` violating (H), or for nongeneric splitting directions when `a0` has multiplicities.
* Corollary 2.2 depends on a recent preprint. Corollary 2.1 does not.
* No external review or formal verification has been done.

## 5. Verification

`verify.py` uses only the Python standard library, is deterministic, and exits with status 2 under `-O` or `-OO`, where assertions would be disabled. It checks in exact Gaussian-rational arithmetic: identity (0.1) and the squared-minor expansion; the constants of Theorem 1; Theorem 1 on rational instances with exact Birkhoff weights; the example of Section 1.4; (2.2), Lemma 7 and the second variation at a permutation matrix; formula (2.4); the two-value convex identity; hypothesis (H) at two explicit base points for `n = 4`, and that their perturbations are not concyclic. Items marked `[NUMERIC]` are floating-point sanity checks. The script checks instances and constants. The proofs are the ones written above.
