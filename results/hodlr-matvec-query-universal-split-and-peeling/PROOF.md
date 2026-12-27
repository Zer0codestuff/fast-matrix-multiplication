# RE-03: the accuracy dependence of HODLR matvec complexity

Date: 2026-12-27.

**Status.** The upper bound `kL lg L + kL/eps + k/eps^2` is proved. Together with Holden's lower bound it determines the query complexity up to a universal constant whenever `eps <= 1/lg L`. For larger `eps` one gap remains, a factor of at most `1 + eps lg L`, and it comes only from the constant-accuracy problem. **RE-03 is therefore not closed for constant `eps`.** No new lower bound is proved. This note was checked by its author and by the accompanying verifier only: no external review, no formal verification.

## 0. Results

Let `n = 2^L k`, `L >= 2`, `0 < eps < 1/2`, `h = L-1`, `lg = log_2`, and let `q_*(n,k,eps)` be the RE-03 complexity: the least number of queries `x -> Ax`, `y -> A'y` with which a randomized algorithm outputs `B` in `H_{n,k}` such that `||A-B||_F <= (1+eps) OPT(A)` with probability at least 0.99.

**Theorem 1.** There is a nonadaptive algorithm with proper HODLR output that satisfies the RE-03 guarantee, and

    q_*(n,k,eps) <= 10^16 min{ n, k L lg L + k L/eps + k/eps^2 }.

**Corollary 2.** Holden [H] proves `q_* >= c min{n, kL/eps + k/eps^2}`. Given that bound:

* if `eps <= 1/lg L`, then `q_*(n,k,eps) = Theta( min{n, kL/eps + k/eps^2} )` with universal constants, and adaptivity helps by at most a constant factor;
* for every `eps`, the ratio of the two bounds is at most `C (1 + eps lg L)`.

The bounds in [P] leave a ratio of order `min{L,1/eps} + eps lg L`.

**Theorem 3 (reduction to constant accuracy).** For `0 < eps <= 1/4`,

    q_*(n,k,eps) <= 3 q_*(n,k,1/4) + C ( kL/eps + k/eps^2 ).

Hence, given [H], `q_*(n,k,eps) = Theta( min{n, q_*(n,k,1/4) + kL/eps + k/eps^2} )` for all `eps <= 1/4`. The dependence on `eps` is settled. The only open quantity in RE-03 is `q_*(n,k,1/4)`, which lies between `c min{n,kL}` and `C min{n, kL lg L}`.

### Inputs

* [P] The package `results/hodlr-matvec-query-two-sided-estimator/PROOF.md` in this repository. Two statements are used, quoted in Section 1.
* [H] S. Holden, *Sharper bounds for RE-03*, 2026-09-13, OpenProblemsInNLA. Used only for the lower bound in Corollary 2 and in the second sentence of Theorem 3. It is cited, not reproved. According to [P], the repository describes it as audited informally by an AI agent, not peer reviewed.
* [C] T. Chen, F. Duman Keles, D. Halikias, C. Musco, C. Musco, D. Persson, SODA 2025, arXiv:2407.04686: the problem.
* Standard facts: Sion's minimax theorem, Haynsworth inertia, Weyl's inequality, and `||y||_4 <= 3 ||y||_2` for Gaussian polynomials `y` of degree at most 2 (hypercontractivity).

No new literature search was made for this note. Novelty is not claimed beyond the comparison with [P] and [H].

### Idea

In [P] the last stage uses a sketch of width `N`, and on every level the noise in the relevant directions is bounded by the whole residual energy over `N`. Summing over `L` levels costs the factor `L`. Three observations remove it.

1. *Few directions matter.* After `O(kL/eps)` queries, a block `b` can only lose energy to noise inside known subspaces `U_b, V_b` of dimension `D_b <= 4k/eps`, and `D_b >> k` forces a proportionally large tail (Section 2).
2. *The critical directions of all levels are almost independent.* An entry `u'Rv` can be read from the row `u'R` (right queries), from the column `Rv` (left queries), or by splitting `uv'` between the two. In the coordinate case, a set of `r` rows and columns contains fewer than `2r` critical entries **over all levels together**, because two siblings contribute an entry only when both are nonempty. So the entries can be oriented such that each row and column pays `O(1)` times instead of `L` times. For general directions the same count, together with a minimax argument, gives **one split that is good for every residual `R`** (Section 3).
3. *No loss of `lg(1/eps)`.* When the `D_b` have many different sizes, Frobenius norms over `D_b x D_b` lose `lg(1/eps)`. Only the top `k` singular values of the noise matter, and a recursive peeling recovers this factor (Sections 4 and 5).

## 1. Notation and quoted facts

`||.||` is the operator norm, `[X]_k` a best rank-`k` truncation, `tau_k(X) = ||X-[X]_k||_F`, and

    ||X||_(k)^2 = sum_{i<=k} sigma_i(X)^2.

This is a norm. It satisfies `<X,W> <= ||X||_(k) ||W||_F` for `rank W <= k`, and by Cauchy-Schwarz

    ||X||_(k)^2 <= sqrt(k) ||X||_4^2,       ||X||_4^4 = sum sigma_i^4.                 (1.1)

Level-`l` nodes are the `2^l` index intervals of length `n/2^l`. A block `b = (I_b,J_b)` is an ordered pair of siblings and `C_b = A[I_b,J_b]`. Truncation concerns levels `1..h`, whose blocks have order at least `2k`. Diagonal blocks of order `2k` are unrestricted. Put

    O = OPT(A)^2 = sum_b tau_b^2,     tau_b = tau_k(C_b).

Subspaces of `R^{I_b}` are regarded as subspaces of `R^n` by extension with zeros. A *sketch of width* `N` of `R` means `R Omega` and `R'Psi` with independent standard Gaussian `n x N` matrices, which costs `2N` queries. We write

    D^F = (R Omega) Omega'/N,       D^B = Psi (R'Psi)'/N,      E D^F = E D^B = R.

If `H` is known, a sketch of `R = A-H` is obtained from one of `A` by subtraction.

**(P1)** [P, Prop. 6.1, Section 7] With `Q_0 = 2740kh + 1.17e10 k h ceil(lg h) + 4k + 1` nonadaptive queries one obtains a matrix `H`, not necessarily in `H_{n,k}`, such that `E||A-H||_F^2 <= 18 O`.

**(P2)** [P, Prop. 3.1] For fixed `R` and `N >= 16`, two sketches of width `N` (`4N` queries, shared by all blocks) give `X_b` with `E||X_b - R[I_b,J_b]||^2 <= C2 (||R[I_b,:]||_F^2 + ||R[:,J_b]||_F^2)/N`, where `C2 = 183000`.

## 2. Deterministic lemmas

**Lemma 2.1.** Let `G, Z` have equal size, `z = ||Z||_(k)` and `v_0 = min( tau_k(G), sqrt(k) sigma_{k+1}(G) )`. Then

    ||G - [G+Z]_k||_F^2 <= tau_k(G)^2 + 7 z^2 + 5 z v_0.

*Proof.* If `k` is at least the smaller dimension, the left side is `||Z||_F^2 = z^2`. Otherwise let `T = G-[G]_k`, and let `Q, Q_0` be projectors on top-`k` right singular spaces of `G+Z` and `G`. Then `[G+Z]_k = (G+Z)Q` and the error is `||G(I-Q)||_F^2 + ||ZQ||_F^2` with `||ZQ||_F <= z`. Let `u = ||[G]_k(I-Q)||_F` and `v = ||TQ||_F`. Clearly `v <= tau_k(G)`, and `v <= sqrt(k)||T|| = sqrt(k) sigma_{k+1}(G)`. The column spaces of `[G]_k` and `T` are orthogonal, so `||G(I-Q)||_F^2 - tau_k(G)^2 = u^2-v^2`. Optimality of `Q` gives

    u^2 - v^2 = tr(G'G(Q_0-Q)) <= 2<Z, G(Q-Q_0)> + tr(Z'Z(Q-Q_0)) <= 2z(u+v) + z^2,

because `G(Q-Q_0) = TQ - [G]_k(I-Q)` is a difference of two matrices of rank at most `k`. If `u > v`, put `x = u-v`. Then `(x-2z)(x+2v) <= z^2`, so `x <= (1+sqrt 2)z` and `u^2-v^2 = x(x+2v) <= (1+sqrt 2)^2 z^2 + 2(1+sqrt 2) z v`. If `u <= v` the difference is at most 0. Add `z^2`. QED

**The critical subspaces.** Let `C` be `m x m` with `m >= 2k`, let `M = C+E`, `eta = ||E||`, and let `s_1 >= s_2 >= ...` be the singular values of `M` (`s_{m+1} = 0`). Fix an integer cap `K >= 4k` with `K-k >= k/eps` and let

    D = min{ K, max(2k, #{1 <= i <= m : s_i >= s_k/2}) }.                                       (2.1)

So `2k <= D <= m`. Let `U, V` have as columns orthonormal top-`D` left and right singular vectors of `M`, and let `G = U'CV`. Write `tau = tau_k(C)`.

**Lemma 2.2.** `S := sum_{i<=k} (sigma_i(C)^2 - sigma_i(G)^2) <= 324 k eta^2 + 24 sqrt(k eps) tau eta`.

*Proof.* Complete `U, V` to orthogonal bases. As `U'MV_perp = 0` and `U_perp'MV = 0`, the off-diagonal parts `U'CV_perp` and `U_perp'CV` have norm at most `eta`, and `||U_perp'CV_perp|| <= w := s_{D+1}+eta`. We claim, for `a = sigma_i(C) > w`,

    sigma_i(G) >= a - eta^2/(a-w).                                                    (2.2)

Pass to the symmetric dilation, in the form `[[P,B],[B',W]]` with `P` the dilation of `G`, `||B|| <= eta` and `W <= w I`. Its `i`-th eigenvalue is `a`. By inertia additivity, `P - a + B(a-W)^{-1}B'` has at least `i` nonnegative eigenvalues. Hence `lambda_i(P) >= a - ||B||^2/(a-w)`, which is (2.2). Also `U'MV = diag(s_1..s_D)`, so

    sigma_i(G) >= s_i - eta >= a - 2 eta      (i <= D).                                 (2.3)

If `sigma_i(G) >= a-x` with `x >= 0`, then `a^2 - sigma_i(G)^2 <= 2ax`. Let `i <= k`.

*Case A: `s_k > 8 eta` and `s_{D+1} < s_k/2`.* Then `a >= 7s_k/8` and `w <= 5s_k/8 <= 5a/7`, so (2.2) gives a loss of at most `2a * 7eta^2/(2a) = 7 eta^2`.

*Case B: `s_k > 8 eta` and `s_{D+1} >= s_k/2`.* By (2.1) this forces `D = K`. If `a >= 2w`, the loss is at most `4 eta^2 <= s_k eta`. If `a < 2w <= 2(s_k+eta) <= 9s_k/4`, then (2.3) gives a loss of at most `4a eta <= 9 s_k eta`. So `S <= 9 k s_k eta`. For `k < i <= K`, `sigma_i(C) >= s_k/2 - eta >= 3s_k/8`, hence `tau^2 >= (K-k)(9/64)s_k^2` and `s_k <= (8/3) tau sqrt(eps/k)`. So `S <= 24 sqrt(k eps) tau eta`.

*Case C: `s_k <= 8 eta`.* Then `w <= 9 eta`. If `a >= 18 eta` and `a > 0`, then `a-w >= a/2` and the loss is at most `4 eta^2` (when `eta = 0`, (2.2) gives loss 0). If `a < 18 eta`, it is at most `a^2 <= 324 eta^2`. QED

**Lemma 2.3.** Let `Z` be any `D x D` matrix, `z = ||Z||_(k)` and `B = U[G+Z]_k V'`. Then `rank B <= k` and

    ||C-B||_F^2 - tau^2 <= 347 k eta^2 + 24 sqrt(k eps) tau eta + 30 z^2 + 21.25 tau sqrt(k/D) z.

*Proof.* `C - UGV'` is orthogonal to all matrices `U(.)V'`, so by Lemma 2.1

    ||C-B||_F^2 = ||C||_F^2 - ||G||_F^2 + ||G-[G+Z]_k||_F^2 <= tau^2 + S + 7z^2 + 5 z v_0.

It remains to bound `v_0`. Compression does not increase singular values or `tau_k`. If `s_k <= 8 eta`, then `sigma_{k+1}(G) <= s_k + eta <= 9 eta`, so `5 z v_0 <= 45 z sqrt(k) eta <= 22.5(z^2 + k eta^2)`. If `s_k > 8 eta`, then

    v_0 <= 4.25 tau sqrt(k/D).                                                        (2.4)

For `D = 2k` this holds since `v_0 <= tau`. For `D > 2k`, (2.1) gives `s_i >= s_k/2` for `i <= D`, so as in Case B `tau^2 >= (D-k)(9/64)s_k^2 >= (9/128) D s_k^2`, while `v_0 <= sqrt(k)(s_k+eta) <= 1.125 sqrt(k) s_k`. QED

## 3. The universal split

### 3.1 A tree inequality

For `d > 0` let `phi_d(x) = x^2` on `[0,d]` and `phi_d(x) = 2dx - d^2` for `x >= d`. Then `phi_d(x) <= 2dx`.

**Lemma 3.1.** For `a, b >= 0`: `phi_d(a+b) - phi_d(a) - phi_d(b) >= min(d,a) min(d,b)`. Consequently, for every nonnegative measure `mu` on `[n]`,

    sum over sibling pairs {I,J} of min(d,mu(I)) min(d,mu(J)) <= phi_d(mu([n])) <= 2 d mu([n]).

*Proof.* Let `a <= b`. The left side is `int_0^a 2( min(b+s,d) - min(s,d) ) ds`. If `b >= d` and `a >= d` it is at least `int_0^d 2(d-s) ds = d^2`. If `b >= d > a` it is `2da - a^2 >= da`. If `b < d`, then for `s <= a` the integrand is `2 min(b, d-s) >= 2(b-s)`, so the integral is at least `2ab - a^2 >= ab`. For the second claim, telescope `phi_d(mu(I)) + phi_d(mu(J))` against the parent, from the leaves to the root. QED

There is no factor `L`: once both siblings have mass at least `d`, the potential is already linear.

### 3.2 Statement and proof

A **system of parameter `d`** is a family, indexed by a set of blocks `b` with at most one member per block, of subspaces `A_b` of `R^{I_b}` and `B_b` of `R^{J_b}` with dimensions `r_b, c_b` and `min(r_b,c_b) <= d`. Its weights are `w_b = 1/max(d, r_b, c_b)`. Let `T_b = span{ab' : a in A_b, b in B_b}`, and let sums over `Z in T_b` run over the orthonormal basis `{ab'}` built from orthonormal bases of `A_b` and `B_b`.

A **split** is a family of linear maps `F_b, G_b : T_b -> R^{n x n}` with `F_b(Z) + G_b(Z) = Z`. The matrices `F_b(Z), G_b(Z)` need not be supported on `I_b x J_b`. This nonlocality is essential.

**Proposition 3.2.** For every system of parameter `d` there is a split, depending only on the system, such that **for all** `R in R^{n x n}`

    sum_b w_b sum_{Z in T_b} ( ||R'F_b(Z)||_F^2 + ||R G_b(Z)'||_F^2 ) <= 9 ||R||_F^2.

*Proof.* For positive semidefinite `X, Y` and a split `s` put

    f(s; X,Y) = sum_b w_b sum_Z [ tr(F_b(Z)' X F_b(Z)) + tr(G_b(Z) Y G_b(Z)') ].

The proposition concerns `X = RR'`, `Y = R'R`. On the compact convex set `{X,Y >= 0, tr X + tr Y = 1}` the function `f` is linear, and it is convex and continuous in `s`, which ranges over a finite dimensional affine space. By Sion's theorem `inf_s max_{X,Y} f = max_{X,Y} inf_s f`. We show that the right side is at most 4. Then some split has `max f <= 9/2`, and homogeneity gives the claim, since `tr RR' + tr R'R = 2||R||_F^2`.

Fix `X = sum x_i p_i p_i'` and `Y = sum y_j q_j q_j'`. Let `F_b(Z)` be the sum of the terms `p_i p_i' Z q_j q_j'` with `x_i <= y_j`, and `G_b(Z)` the sum of the others. As `min(x,y) = int_0^inf 1{x>t} 1{y>t} dt`,

    f = sum_b w_b sum_Z sum_{i,j} min(x_i,y_j) (p_i'Zq_j)^2 = int_0^inf sum_b w_b alpha_b(t) beta_b(t) dt,

where `alpha_b(t) = tr(Pi_{A_b} P_t)`, `beta_b(t) = tr(Pi_{B_b} P'_t)`, `P_t = 1{X>t}` and `P'_t = 1{Y>t}`. Let `m(I) = tr P_t[I,I]` and `m'(J) = tr P'_t[J,J]`. These are additive in the interval, `alpha_b <= min(r_b, m(I_b))` and `beta_b <= min(c_b, m'(J_b))`. Next,

    w_b min(r_b,m) min(c_b,m') <= min(d,m) min(d,m')/d.                               (3.1)

Suppose `r_b <= d`. If `c_b >= d`, then `min(c_b,m')/c_b = min(1,m'/c_b) <= min(d,m')/d`. If `c_b < d`, then `min(c_b,m')/d <= min(d,m')/d`. The case `c_b <= d` is symmetric. Let `mu = m+m'`. The two orientations of a sibling pair contribute at most `2 min(d,mu(I)) min(d,mu(J))/d`, so Lemma 3.1 bounds the integrand by `4 mu([n]) = 4(rank P_t + rank P'_t)`. Its integral is `4(tr X + tr Y) = 4`. QED

*Remarks.* (a) A one-sided choice `F_b(Z) = Z` costs about `L ||R||_F^2` in the worst case, for instance if all critical rows are nested. (b) If all critical directions are coordinate vectors, the statement for `d = 1` follows from the fact that the bipartite graph of critical entries has fewer than `2r` edges on any `r` vertices. (c) Computing the split is a convex program and uses no queries.

## 4. Noise of the split estimator

Fix a system with a split, and `R`. Given a sketch `(Omega, Psi)` of width `N` **independent of the system**, estimate `<R,Z>`, `Z in T_b`, by `<D^F, F_b(Z)> + <D^B, G_b(Z)>`. Let `Xi_b in T_b` be the error matrix, defined by

    <Xi_b, Z> = <D^F, F_b(Z)> + <D^B, G_b(Z)> - <R,Z>.

It is centered, and `Xi_b = Xi^F + Xi^B` with independent centered parts, each an average of `N` i.i.d. centered matrices `Y` whose entries are centered Gaussian quadratic forms: `omega'S omega - tr S` with `S = R'F_b(Z)`, and `psi'S psi - tr S` with `S = R G_b(Z)'`. Since `Var(omega'S omega) = ||S||_F^2 + tr S^2 <= 2||S||_F^2`,

    E<Y^F,Z>^2 <= 2||R'F_b(Z)||_F^2,      E<Y^B,Z>^2 <= 2||R G_b(Z)'||_F^2.             (4.1)

Define quadratic forms on `A_b` and `B_b`, where the inner sums run over orthonormal bases:

    q_b(a) = sum_{b'} ( ||R'F_b(ab')||_F^2 + ||R G_b(ab')'||_F^2 ),   q'_b(b) = the same sum over a.

Both have trace `t_b`, and Proposition 3.2 reads `sum_b w_b t_b <= 9||R||_F^2`. By (4.1),

    E||Xi_b||_F^2 <= 2 t_b/N.                                                          (4.2)

**Lemma 4.1.** Let `Y_1..Y_N` be i.i.d. centered random matrices whose entries are Gaussian quadratic forms as above, `Xi` their average, `S_1 = E YY'`, `S_2 = E Y'Y`, `t = E||Y||_F^2`. Then `E||Xi||_4^4 <= (tr S_1^2 + 2 tr S_2^2)/N^2 + 81 t^2/N^3`.

*Proof.* Expand `E tr(Y_iY_j'Y_kY_l')`. A nonzero term needs every index to occur at least twice. The pattern `i=j, k=l` gives `tr S_1^2` and `i=l, j=k` gives `tr S_2^2`. In the pattern `i=k, j=l`, `|tr(Y_iY_j'Y_iY_j')| <= ||Y_iY_j'||_F^2 = tr(Y_i'Y_i Y_j'Y_j)`, with expectation `tr S_2^2`. There are `N(N-1)` terms of each kind. The `N` terms with all indices equal are at most `E||Y||_F^4`, and by hypercontractivity `(E||Y||_F^4)^{1/2} <= sum_e (E y_e^4)^{1/2} <= 9t`. QED

**Lemma 4.2 (light parts).** Let `A° ⊂ A_b` and `B° ⊂ B_b` be subspaces, independent of the sketch, on which `q_b(a) <= Lambda|a|^2` and `q'_b(b) <= Lambda|b|^2`. Let `Xi°` be the projection of `Xi_b` to `A° ⊗ B°`. Then

    E||Xi°||_(k)^2 <= (4 sqrt(k)/N) sqrt( 12 Lambda t_b + 324 t_b^2/N ).

*Proof.* For the projected summands of `Xi^F`, (4.1) gives `S_1 <= 2 Lambda I`, `S_2 <= 2 Lambda I`, and traces at most `2t_b`. So `tr S_1^2 <= 4 Lambda t_b`, the same holds for `S_2`, and Lemma 4.1 yields `E||Xi°^F||_4^4 <= 12 Lambda t_b/N^2 + 324 t_b^2/N^3`. The same bound holds for `B`. Finally `||Xi°||_4^2 <= 2||Xi°^F||_4^2 + 2||Xi°^B||_4^2`. Use Jensen's inequality and (1.1). QED

**Lemma 4.3 (learning the forms).** Let all `r_b, c_b <= K`, and let `(Omega_1,Psi_1)` be a sketch of width `N' = 10K` independent of the system. From it one can compute quadratic forms `q^_b`, `q^'_b` with `E q^_b = q_b`, `E q^'_b = q'_b` such that, for each `b`, with probability at least `1 - 4(0.0106)^K`,

    q_b <= 54 q^_b   and   q'_b <= 54 q^'_b.

*Proof.* Let `q^_b(a)` be `1/N'` times the sum over `b'` of `||F_b(ab')' R Omega_1||_F^2 + ||G_b(ab') R'Psi_1||_F^2`. This is computable and unbiased. It is an average of `N'` i.i.d. nonnegative quadratic forms. After whitening on the range of `q_b` (on its kernel there is nothing to prove) we may assume `q_b(a) = |a|^2` in dimension `r <= K`. For a fixed unit `a`, each summand is `sum lambda_i g_i^2` with `lambda_i >= 0`, `sum lambda_i = 1` and `g_i` standard Gaussian. Therefore

    E exp(-s * summand) <= (1+2s)^{-1/2},      E exp(summand/4) <= sqrt 2.

Chernoff's bound gives `P(q^(a) <= 1/16) <= (e^{15/32}/4)^{N'} <= 0.3996^{N'}` and `P(q^(a) >= 16) <= (sqrt(2) e^{-4})^{N'} <= 0.026^{N'}`. By a `1/4`-net with at most `9^r` points, `||q^|| <= 32` except with probability `9^r 0.026^{N'}`. By a `1/50`-net with at most `101^r` points, and since `sqrt(q^)` is Lipschitz with constant `sqrt 32`, `sqrt(q^(a)) >= 1/4 - sqrt(32)/50 > 0.1368` for all unit `a`, except with probability `101^r 0.3996^{N'}`. As `0.1368^{-2} < 54` and `101 * 0.3996^{10} < 0.0106`, each form fails with probability less than `2(0.0106)^K`. QED

**Corollary 4.4 (one peeling step).** In the setting of Lemma 4.3 with `K >= 4`, let `1 <= e <= min(K,N)` be an integer. Let `A^h` be spanned by the eigenvectors of the `min(e, r_b)` largest eigenvalues of `q^_b`, let `A° = A_b ⊖ A^h`, and define `B^h, B°` in the same way. Let a sketch of width `N` be independent of all this. Then

    E||Xi°||_(k)^2 <= 162 (t_b/N) sqrt(k/e).

*Proof.* On `A°`, `q^_b <= tr q^_b/e`. So on the good event `Lambda <= 54 max(tr q^_b, tr q^'_b)/e`, and always `Lambda <= t_b` is admissible. Hence `E Lambda <= 108 t_b/e + 4(0.0106)^K t_b <= 109 t_b/e`, because `4(0.0106)^K <= 0.05/K`. Insert this in Lemma 4.2 with Jensen's inequality. With `N >= e`, the bound is `(4t_b/N) sqrt((1308+324)k/e)`. QED

## 5. Critical noise without a factor L or lg(1/eps)

**Theorem 5.1.** Let `K >= 4k` and `N >= K`. Let `U_b, V_b` be orthonormal bases of subspaces of `R^{I_b}, R^{J_b}` of dimension `D_b in [2k,K]`, for all blocks `b` of levels `1..h`. From one sketch of `R` of width `N` and at most `2 + lg lg(K/k)` sketches of width `10K`, all independent of `(U_b,V_b)`, one can compute matrices `Ghat_b` such that

    sum_b (1/D_b) E||Ghat_b - U_b'RV_b||_(k)^2 <= C3 ||R||_F^2/N,      C3 = 10^6.

*Proof.* Let `y_m = 2^{2^m}`, so `y_0 = 2` and `y_{m+1} = y_m^2`. Write `Xi_b^tot` for the final error. We decompose each rectangle `U_b x V_b` orthogonally into pieces. Each piece is estimated with the split of some system, always from the same width-`N` sketch. Since

    Norm(Xi) := ( sum_b (1/D_b) E||Xi_b||_(k)^2 )^{1/2}

is a norm, the contributions of different systems add by Minkowski's inequality, and no independence between them is needed. The pieces are chosen from the learning sketches only, hence independently of the width-`N` sketch.

**Blocks with `D_b = 2k`.** They form one system with `d = 2k` and `w_b = 1/D_b`. By (4.2) their contribution to `Norm^2` is at most `18||R||_F^2/N`.

**Top step.** For `D_b > 2k` let `M = M_b = max{m : y_m k < D_b}`. For `j >= 1` the blocks with `2^j k < D_b <= 2^{j+1}k` form class `j`. The number `M` is constant on a class and `y_M > 2^{j/2}`, since `y_M^2 = y_{M+1} > 2^j`. The full rectangles of class `j` form a system with `d = 2^{j+1}k` and `1/D_b <= 2w_b`. Peel with `e = y_M k`, using Corollary 4.4. The light-light piece is estimated here. Its class contributes at most

    162 * 2 * 9 * 2^{-j/4} ||R||_F^2/N.

Classes are disjoint sets of blocks, so the total contribution to `Norm^2` is at most `2916/(2^{1/4}-1) ||R||_F^2/N`. Two regions remain, `A^h x V_b` and `A° x B^h`. Each has short side at most `y_M k`. They are called regions of level `M`.

**Regions of level `m`.** Such a region is a pair of subspaces with dimensions `r x c` and `min(r,c) <= y_m k`. If `m >= 1`, peel it with `e = y_{m-1}k`. The light-light piece is estimated here, and `A^h x (all)` and `A° x B^h` are regions of level `m-1`. If the short side is the row side, the first child may keep the long side, and in the second child both sides are at most `y_m k`. If the short side is the column side, the roles are exchanged. So at each peel one child is marked *keep*, and the other is marked *drop*, with both sides at most `y_m k`. If `m = 0`, the whole region is estimated.

**Labels.** Label a region by its top orientation (2 choices) and by the set of *relative* depths `M_b - p` of the peels, at levels `p`, at which it was a drop child. For fixed `m` and fixed label `lambda`, the regions of level `m` with that label form one system with `d = y_m k`, over all blocks that have such a region. Let `ell_b = max(d,r,c) = 1/w_b`.

* Without a drop, `ell_b <= D_b`. There are 2 such labels.
* If the latest drop is at relative depth `q`, at level `p = M_b - q > m`, then `ell_b <= y_p k` and `ell_b/D_b <= y_{M-q}/y_M <= f_q`. Here `f_0 = 1`, and `f_q = 2^{-2^q}` for `q >= 1`, because `2^M - 2^{M-q} = 2^{M-q}(2^q-1) >= 2^{q+1}-2 >= 2^q` when `M-q = p >= 1`. There are `2^{q+1}` such labels.

With `f_lambda` the corresponding factor (1 without a drop), Proposition 3.2 gives

    sum_b t_b/D_b <= f_lambda sum_b w_b t_b <= 9 f_lambda ||R||_F^2.                        (5.1)

This holds for every outcome of the earlier learning sketches. By Corollary 4.4 with `e = y_{m-1}k`, and by (4.2) for level 0, the system `(m,lambda)` contributes to `Norm^2` at most

    1458 y_{m-1}^{-1/2} f_lambda ||R||_F^2/N   (m >= 1),       18 f_lambda ||R||_F^2/N   (m = 0).

**Summation.** We have `sum_lambda sqrt(f_lambda) <= 2 + sum_{q>=0} 2^{q+1} sqrt(f_q) < 9.13` and `sum_{m>=1} y_{m-1}^{-1/4} < 2.37`. Hence

    Norm(Xi^tot) <= [ sqrt(18) + sqrt(2916/(2^{1/4}-1)) + sqrt(1458)*2.37*9.13 + sqrt(18)*9.13 ] ||R||_F/sqrt(N)
                 <  1000 ||R||_F/sqrt(N).

**Learning sketches.** Use one for the top step and one for each level `m = M_max, ..., 1`, common to all blocks and labels. At each step the systems are determined by the earlier sketches, so Lemma 4.3 applies. As `y_{M_max} k < K`, the number of sketches is at most `1 + lg lg(K/k)`. All dimensions are at most `K` and all `e <= K <= N`. QED

*Why peeling is needed.* With Frobenius norms on the full rectangles, each dyadic class of `D_b` can contribute `||R||_F^2/N`, and there are about `lg(K/k)` classes. The verifier contains such an example.

## 6. The algorithm and proof of Theorem 1

Let `K = 2 ceil(k/eps)`. Then `4k <= K <= 4k/eps` and `K-k >= k/eps`.

1. *Pilot.* Compute `H` by (P1) and let `R = A-H`. All later sketches of `R` are fresh.
2. *Localization.* Apply (P2) with `N_1 = ceil(10^15 kL/eps)`. Let `M_b = H[I_b,J_b]+X_b`, `E_b = M_b-C_b`, `eta_b = ||E_b||`. Choose `D_b, U_b, V_b` from `M_b` by (2.1).
3. *Critical refinement.* Apply Theorem 5.1 with `N_2 = ceil(10^14 k/eps^2) >= K` and let `F_b = U_b'H[I_b,J_b]V_b + Ghat_b = U_b'C_bV_b + Z_b`.
4. *Output.* `U_b[F_b]_kV_b'` on every block of levels `1..h`, and `H + D^F` on the diagonal blocks of order `2k`, with `D^F` from the width-`N_2` sketch.

The output is in `H_{n,k}`.

**Error.** On each level the row and column energies in (P2) add up to `2||R||_F^2`, so by (P1)

    sum_b E eta_b^2 <= 2 h C2 * 18 O/N_1 <= kappa eps O/k,      kappa = 36 C2/10^15 < 6.6e-9.

Conditionally on steps 1 and 2, the subspaces are fixed and independent of the sketches of step 3. By Theorem 5.1, with `z_b = ||Z_b||_(k)`,

    sum_b E z_b^2/D_b <= 18 C3 O/N_2,       sum_b E z_b^2 <= K * 18 C3 O/N_2 <= 72 C3 (k/eps) O/N_2.

By Lemma 2.3 and Cauchy-Schwarz the expected off-diagonal excess `sum_b(||C_b-B_b||_F^2 - tau_b^2)` is at most

    347 kappa eps O + 24 sqrt(kappa) eps O + 30*72 C3 k O/(eps N_2) + 21.25 sqrt(18 C3 k/N_2) O
       <= ( 2.3e-6 + 0.0020 + 2.2e-5 + 0.0091 ) eps O < 0.012 eps O.

For the third term use `eps N_2 >= 10^14 k/eps` and `eps^2 <= eps`. The diagonal error has expectation at most `(2k+1)*18 O/N_2 < 10^{-6} eps O`, because the error of `D^F` at `(i,j)` has variance `(||R[i,:]||^2 + R_ij^2)/N_2`. So the squared error of the output is `O + W` with `W >= 0` and `E W <= 0.0121 eps O`. If `O = 0`, then `W = 0` almost surely. Otherwise Markov's inequality gives `P(W > (2eps+eps^2)O) <= 0.0061 < 0.01`. This is the RE-03 guarantee.

**Count.** Step 2 costs `4N_1`. In step 3, the main sketch costs `2N_2`, and there are at most `1 + lg lg(4/eps) <= 2/eps` learning sketches (as `lg lg(4/eps) <= 1/eps`), each costing `20K <= 80k/eps`. The total is

    Q <= Q_0 + 4 ceil(10^15 kL/eps) + 2 ceil(10^14 k/eps^2) + 160 k/eps^2.

As `ceil(lg h) <= 2 lg L`, `Q_0 <= 2.4e10 kL lg L`, and `Q <= 10^16 (kL lg L + kL/eps + k/eps^2)`. If this exceeds `n`, query all columns and truncate. All queries are Gaussian vectors or the masked Gaussian vectors of [P], drawn in advance, and `H` is subtracted afterwards. Hence the algorithm is nonadaptive. QED

*Proof of Corollary 2.* `min(n,x)/min(n,y) <= max(1,x/y)`, and `(kL lg L + V)/V <= 1 + eps lg L` for `V = kL/eps + k/eps^2`. QED

## 7. Proof of Theorem 3

Run an optimal algorithm for accuracy `1/4` three times independently and call the outputs `H_1, H_2, H_3`. With 6000 further Gaussian queries form `e_i = ||(A-H_i)Omega||_F^2/6000`, and let `H` be the `H_i` with the smallest `e_i`. The relative variance of `e_i` is at most `2/6000`. By Chebyshev and a union bound, all `e_i` are within a factor in `[1/2, 3/2]` of `||A-H_i||_F^2` with probability at least `1 - 24/6000 = 0.996`. All three runs fail with probability at most `10^{-6}`. Otherwise

    ||A-H||_F^2 <= 2 e_H <= 2*(3/2)*(5/4)^2 O = 4.6875 O.

Now perform steps 2 to 4 of Section 6. Conditionally on this event, all bounds there hold with 18 replaced by 4.6875, and `E W <= 0.0061 eps O`. The total failure probability is at most `0.004 + 10^{-6} + 0.0031 < 0.01`. The extra cost is `6000 + 4N_1 + 2N_2 + 160k/eps^2`.

For the converse, `q_*` is nonincreasing in `eps`, so `q_*(n,k,eps) >= q_*(n,k,1/4)` for `eps <= 1/4`. Combine this with [H] and the bound `q_* <= n`. QED

## 8. What is still open

1. **Constant accuracy.** Is `q_*(n,k,1/4)` of order `kL`, `kL lg L`, or between (below the cap `n`)? By Theorem 3 this is all that remains of RE-03, given [H]. The factor `lg L` enters only through the pilot (P1).
2. **Why the present method does not improve the pilot.** Proposition 3.2 controls all levels simultaneously only for the *critical cores* `U_b'(.)V_b`, whose short side is `O(k)`. It does so with weight `1/max(d,r,c)`. While the pilot is being built, the dominant error consists of the *wings* `(I-U_bU_b')C_bV_b` and `U_b'C_b(I-V_bV_b')`. Their long side has the block size, and against unstructured noise their unweighted cost is of order `k` per level. An approximation in which a level of age `j` has seen `O(kj)` queries then has total error of order `sum_j 1/j`. A joint least squares fit of all wings might avoid this, because old wings lie in known subspaces. I have no proof, and no lower bound of order `kL lg L` either.
3. The constants are very large and no practical claim is made. The split of Proposition 3.2 is obtained from a convex program whose cost was not analyzed.

## 9. Verification

`python3 -IB verify.py` (standard library only, fixed seed, refuses `-O` and `-OO`) checks:

* the constants of Sections 2 to 7, in floating point with explicit margins;
* Lemma 3.1 and (3.1) on rational grids in exact arithmetic, and the tree inequality on random, sparse and caterpillar measures;
* the coordinate case: the critical graph over all levels has degeneracy at most 3, while one-sided costs are at least `L`;
* the sup-inf bound for random positive semidefinite pairs, and an explicit universal split for `n = 8` built by multiplicative weights, with both operator inequalities certified and compared to the one-sided cost;
* unbiasedness and noise of the estimator through a counting oracle, and the variance identity by Isserlis' formula;
* Lemma 4.1 by exact enumeration of a finite law, and Lemmas 2.1 to 2.3 on flat, nearly degenerate, graded and spiked spectra;
* the peeling partition, the label factors `f_q`, and one learned form;
* a control in which Frobenius summation loses `lg(1/eps)` and the `(k)` norm does not.

These are finite tests of identities and inequalities. The theorem rests on the proofs above and on (P1), (P2). The full algorithm with its actual constants was not run, since for any practical `n` it selects the `n`-query fallback.
