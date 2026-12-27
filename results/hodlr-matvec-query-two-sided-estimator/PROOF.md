# RE-03: an improved upper bound for HODLR matvec complexity

Date: 2026-12-27.

**Status: PARTIAL. RE-03 is not closed by this note.** The new result is an upper bound that removes the term `k L^2 / eps` of Holden's bound, up to one factor `log L` that carries no accuracy dependence. No new lower bound is proved. This note has been checked by its author and by the accompanying numerical verifier only. It has had no external review and no formal verification.

## 0. Results

Let `n = 2^L k`, `k >= 1`, `L >= 2`, `0 < eps < 1/2`, and let `q_*` be the RE-03 query complexity. Write `lg` for the base 2 logarithm and `h = L - 1`.

**Theorem 1.** There is a nonadaptive randomized algorithm with a proper HODLR output that satisfies the RE-03 guarantee and uses at most

    Q = 2740 k h + 1.17e10 k h ceil(lg h) + (4k + 1) + 4 ceil(4.575e11 k L / eps^2)

queries. Together with the exact `n`-query algorithm,

    q_*(n,k,eps) <= 2e12 min{ n, k L lg L + k L / eps^2 }.

**Corollary 2 (comparison with the known lower bound).** Holden [H] proves `q_* >= c min{n, kL/eps + k/eps^2}`. Hence the ratio of the upper to the lower bound is at most a universal constant times

    min{L, 1/eps} + eps lg L,

whereas for the bounds in [H] it is of order `L` below the cap. In particular:

* for every fixed `eps`, `c_eps min{n, kL} <= q_* <= C_eps min{n, k L lg L}` (previously `kL` against `kL^2`);
* if `eps <= (lg L)^(-1/2)`, then `q_* <= C min{n, kL/eps^2}`;
* the `kL^2/eps` term of [H] is unnecessary: since `lg L <= L` and `1/eps > 1`, Theorem 1 is never worse than [H] by more than a constant, and it is better by a factor of order `min{eps L, L/(eps lg L)}` when `eps L` is large.

**Corollary 3 (concentrated tails).** Let `a_l` be the sum of squared rank-`k` tails of `A` on level `l`, `O = sum a_l`, and `nu(A) = (sum_l sqrt(a_l))^2 / O`, so `1 <= nu <= h`. On the class of inputs with `nu(A) <= nu_0` (`nu_0` given), the guarantee holds with `O(k L lg L + k L/eps + k nu_0/eps^2)` queries.

**What stays open.** (i) The factor `lg L` at constant accuracy. (ii) Whether the `1/eps^2` term is `k/eps^2`, `kL/eps^2`, or between, when tail energy is spread over many levels. Section 8 says where each loss enters.

### Sources checked on 2026-12-27

* [C] T. Chen, F. Duman Keles, D. Halikias, C. Musco, C. Musco, D. Persson, *Near-optimal hierarchical matrix approximation from matrix-vector products*, SODA 2025, arXiv:2407.04686v2. Problem 1.1 and the bounds `O(kL^4/eps^3)`, `Omega(kL + k/eps)` (quoted as reproduced in the RE-03 entry).
* [H] S. Holden, *Sharper bounds for RE-03*, 2026-09-13, OpenProblemsInNLA, `references/holden-re03-2026-09-13`. TeX sources read. The lower bound is cited, not reproved here. The repository describes it as audited informally by an AI agent, not peer reviewed.
* The RE-03 entry on the main branch still reads "Partially resolved". Web searches found no later paper closing the gap. The nearest later item, H. Bhatt, A. Alexanderian, C. Chen, arXiv:2611.40382 (2026-11-30), concerns tolerance-driven compression with error a constant times the tolerance; only its abstract was read, and it does not claim to settle RE-03. This is a search result, not a priority claim.
* Gaussian facts used: `E||BG|| <= ||B|| sqrt(N) + ||B||_F` and its two-sided form (Chevet; see Halko, Martinsson, Tropp, SIAM Review 53, 2011, Prop. 10.1), Gaussian Poincare, and the Davidson-Szarek singular value tails.

### Why [H] pays the extra L

The failure probability is not the cause: [H] already applies Markov's inequality once, to the total excess. The loss has two separate sources.

1. *Pilot.* Each level is sketched separately. The residual of all coarser levels, of total energy up to order `O`, contaminates every level. To keep the sum over `L` levels at order `O`, [H] spreads the parents of each level over `B ~ L` hash buckets. This costs `L * L * k/eps`.
2. *Truncation.* With a shared sketch of width `N`, the noise per direction, summed over the blocks of one level, is about `O/N` on every level. The first order truncation loss is `sum_l sqrt(a_l k O/N)`, which is `sqrt(kL/N) O` when the `a_l` are equal. This forces `N ~ kL/eps^2`.

Theorem 1 removes source 1 except for `lg L`. It does not remove source 2.

## 1. Notation

`||.||` is the operator norm, `||.||_F` the Frobenius norm, `[X]_k` a best rank-`k` truncation (`X` itself if `k >= rank X`), and `tau_k(X) = ||X - [X]_k||_F`. The level-`l` nodes are the `2^l` index intervals of order `n/2^l`. A level-`l` block `b = (I_b, J_b)` is an ordered pair of siblings of level `l`, and `C_b = A[I_b, J_b]`. At a fixed level, every node occurs exactly once as an `I_b` and once as a `J_b`.

Only levels `1..h` need truncation, since diagonal blocks of order `2k` are unrestricted in `H_{n,k}`. As the blocks are disjoint,

    O := OPT(A)^2 = sum_{l<=h} a_l,   a_l = sum_{b at level l} tau_k(C_b)^2.          (1.1)

A **pilot** is any matrix `H` supported on some of the blocks. *It need not belong to `H_{n,k}`* and is only ever subtracted from query answers. This freedom is used heavily below.

## 2. Truncation under operator norm noise

**Lemma 2.1.** For matrices `C, E` of equal size, `tau = tau_k(C)` and `eta = ||E||`,

    ||C - [C+E]_k||_F^2 <= tau^2 + 5 sqrt(k) tau eta + 7 k eta^2.

*Proof.* If `k` is at least the smaller dimension, the error is `||E||_F^2 <= k eta^2`. Otherwise put `M = C+E`, `T = C - C_k` with `C_k = [C]_k`, and let `Q, Q_0` project onto top-`k` right singular spaces of `M, C`. Then `[M]_k = MQ` and

    ||C - MQ||_F^2 = ||C(I-Q)||_F^2 + ||EQ||_F^2,   ||EQ||_F^2 <= k eta^2.

Let `u = ||C_k(I-Q)||_F` and `v = ||TQ||_F <= tau`. The column spaces of `C_k` and `T` are orthogonal, so `D := ||C(I-Q)||_F^2 - tau^2 = u^2 - v^2`. Optimality, `tr(M'M(Q-Q_0)) >= 0`, gives

    D = tr(C'C(Q_0-Q)) <= 2<E, C(Q-Q_0)> + tr(E'E(Q-Q_0)) <= 2<E, C(Q-Q_0)> + k eta^2.

As `C_k Q_0 = C_k` and `T Q_0 = 0`, `C(Q-Q_0) = TQ - C_k(I-Q)`. Each summand has rank at most `k`, hence nuclear norm at most `sqrt(k)` times its Frobenius norm. With `g = sqrt(k) eta`,

    u^2 - v^2 <= 2g(u+v) + g^2.

If `u <= v` then `D <= 0`. Otherwise let `z = u-v > 0`; then `(z-2g)(z+2v) <= g^2`. If `z > 2g`, then `(z-2g)z <= g^2`, so `z <= (1+sqrt 2)g` in all cases, and

    D = z(z+2v) <= (1+sqrt 2)^2 g^2 + 2(1+sqrt 2) g tau <= 5.83 g^2 + 4.83 g tau.

Adding `||EQ||_F^2 <= g^2` proves the claim. QED

By `5 sqrt(k) tau eta <= tau^2 + 6.25 k eta^2`, also

    ||C - [C+E]_k||_F^2 <= 2 tau^2 + 13.25 k eta^2.                                   (2.1)

## 3. The two-sided block estimator

This is the main new ingredient. Fix `R` of size `n1 x n2`, a row set `I`, a column set `J`, and `N >= 16`. Write `M_L = R[I,:]`, `M_R = R[:,J]`, `R_b = R[I,J]`. Suppose we may query `Rx` and `R'y`.

Draw independent standard Gaussian matrices `Omega_0, Omega` (`n2 x N`) and `Psi_0, Psi` (`n1 x N`), and query `R Omega_0, R' Psi_0, R Omega, R' Psi`, which is `4N` queries. Two unbiased estimators of `R_b` are

    D^F = (R Omega)[I,:] (Omega[J,:])' / N,      D^B = Psi[I,:] ((R' Psi)[J,:])' / N.

`D^F` is accurate on any fixed *right* vector and `D^B` on any fixed *left* vector, but each can have a very large operator error. Let `G` be the integer with `2^G <= N/16 < 2^(G+1)`. For `0 <= g <= G` let `P_g` project onto the span of the top `2^g` left singular vectors (with nonzero singular values) of `M_L Omega_0`, and let `P'_g` be the analogous projector in the `J` coordinates, built from `M_R' Psi_0`. Both families are nested. Define

    X_b = P_0 D^B P'_0 + sum_{g=1}^G P_g D^B (P'_g - P'_{g-1}) + P_G D^B (I - P'_G)
          + sum_{g=1}^G (P_g - P_{g-1}) D^F P'_{g-1} + (I - P_G) D^F P'_G.            (3.1)

With left increments `P_0, P_1-P_0, ..., I-P_G` and the same on the right, (3.1) covers every pair of increments exactly once except the corner `(I-P_G) . (I-P'_G)`, where the estimate is zero. `D^B` is used where the left group index is at most the right one, `D^F` elsewhere.

**Proposition 3.1.** With `C2 = 183000`, for every fixed `R`, `I`, `J` and `N >= 16`,

    E ||X_b - R_b||^2 <= C2 ( ||R[I,:]||_F^2 + ||R[:,J]||_F^2 ) / N.

There is no logarithm and no dependence on the block size.

### 3.1 The projectors

**Lemma 3.2.** For a fixed matrix `M`, put `F = ||M||_F`. If `P_g` is built from `M Omega_0` as above and `l_g = ||(I-P_g)M||^2`, then `E sum_{g=0}^G 2^g l_g <= 146 F^2`.

*Proof.* Let `sigma_i` be the singular values of `M`, `d = 2^g`, `j = min(d, rank M)`, `V_1` the top `j` right singular vectors, `M_j` the rank-`j` truncation, `M_t = M - M_j`, `Omega_1 = V_1' Omega_0` and `Y = M Omega_0`. If `rank M <= d` then `(I-P_g)M = 0` almost surely. In general, `M_j V_1 = (Y - M_t Omega_0) Omega_1^+` and `||(I-P_g)Y|| = sigma_{d+1}(Y) <= ||M_t Omega_0||`, because `Y - M_t Omega_0` has rank at most `d`. Therefore

    ||(I-P_g)M|| <= 2 ||M_t Omega_0|| ||Omega_1^+|| + sigma_{d+1}.

As `j <= N/16`, the event `s_min(Omega_1) >= sqrt(N)/2` fails with probability at most `exp(-N/32)`. It is independent of `M_t Omega_0`. By Chevet and Poincare, `E||M_t Omega_0||^2 <= (sqrt(N) sigma_{d+1} + F)^2 + sigma_{d+1}^2`. Using `l_g <= F^2` on the exceptional event and `N >= 16`,

    E l_g <= (32/N)(2N sigma_{d+1}^2 + 2F^2 + sigma_{d+1}^2) + 2 sigma_{d+1}^2 + exp(-N/32) F^2
          <= 68 sigma_{d+1}^2 + 64 F^2/N + exp(-N/32) F^2.

Now `sigma_2^2 <= sigma_1^2`, and for `g >= 1`, `2^g sigma_{2^g+1}^2 <= 2 sum_{2^(g-1) < i <= 2^g} sigma_i^2`; hence `sum_g 2^g sigma_{2^g+1}^2 <= 2F^2`. Also `sum_g 2^g <= N/8`. The total is at most `136 + 8 + max_N (N/8) exp(-N/32) = 144 + 4/e < 146` times `F^2`. QED

The summed form is essential. A separate bound `l_g <= c F^2/2^g` for each `g` would lose a factor `log N`.

### 3.2 One noise piece

**Lemma 3.3.** Let `U` have `d <= N/16` orthonormal columns in the `I` coordinates, let `P'` be a projector in the `J` coordinates, both fixed, and let `W = M_R P'`. Then

    E ||U'(D^B - R_b)P'||^2 <= (6.5 ||W||_F^2 + 208 d ||W||^2)/N.

*Proof.* Extend `U` by zeros to `U_e` with `n1` rows, and put `G_1 = Psi' U_e` and `W_o = (I - U_e U_e')W`. The matrix equals

    U_e'(Psi Psi'/N - I)W = (G_1'G_1/N - I) U_e'W + (1/N) G_1' (Psi' W_o),

and `Psi' W_o` is independent of `G_1`.

First term. By Davidson-Szarek all singular values of `G_1/sqrt(N)` lie within `delta = (sqrt(d)+t)/sqrt(N)` of 1, where the random `t >= 0` obeys `P(t > x) <= 2exp(-x^2/2)`, so `E t^2 <= 4` and `E t^4 <= 16`. Then `||G_1'G_1/N - I||^2 <= (2delta + delta^2)^2 <= 8delta^2 + 2delta^4`, `E delta^2 <= (2d+8)/N <= 10d/N`, and `E delta^4 <= (8d^2+128)/N^2 <= 8.5 d/N`. The second moment is at most `97 d/N`.

Second term. Conditionally on `G_1`, Chevet and Poincare give

    E||G_1' (Psi'W_o)||^2 <= 2||G_1||^2 ||W||_F^2 + 2||G_1||_F^2 ||W||^2 + ||G_1||^2 ||W||^2.

As `E||G_1||^2 <= (sqrt(N)+sqrt(d))^2 + 1 <= 1.625N` and `E||G_1||_F^2 = Nd`, dividing by `N^2` gives at most `(3.25||W||_F^2 + 3.625 d||W||^2)/N`.

Use `||x+y||^2 <= 2||x||^2 + 2||y||^2` and `194 + 7.25 <= 208`. QED

The transposed statement holds for `D^F`.

### 3.3 Proof of Proposition 3.1

The projectors depend on `Omega_0, Psi_0` only, so they are independent of `Omega, Psi`.

*Backward part.* The pieces with `D^B` have mutually orthogonal right projectors, so the squared norm of their sum is at most the sum of their squared norms. Apply Lemma 3.3 with `(d, P') = (1, P'_0)`, `(2^g, P'_g - P'_{g-1})` and `(2^G, I-P'_G)`. The terms `||W||_F^2` add up to `||M_R||_F^2`. With `l'_g = ||M_R(I-P'_g)||^2`, the terms `d||W||^2` add up to at most

    ||M_R||_F^2 + 2 sum_{g=0}^{G-1} 2^g l'_g + 2^G l'_G,

whose expectation is at most `(1 + 2*146)||M_R||_F^2`. This part contributes at most `(6.5 + 208*293)||M_R||_F^2/N = 60950.5 ||M_R||_F^2/N`.

*Forward part.* The left projectors are orthogonal. The terms `d||W||^2` add up to `sum_{g=1}^G 2^(g-1) l_{g-1} + 2^G l_G`, with expectation at most `146||M_L||_F^2`. The contribution is at most `30374.5||M_L||_F^2/N`.

*Corner bias.* `||(I-P_G)R_b(I-P'_G)||^2 <= l_G`, with expectation at most `146||M_L||_F^2/2^G <= 4672||M_L||_F^2/N`, since `2^G > N/32`.

The square of a sum of three terms is at most three times the sum of squares, and `3 * 60950.5 < 183000`. QED

## 4. Refining a window of levels while finer levels are unknown

Fix a time `t <= h` and a window of levels `(t0, t]` of length `w`. Let `H` be a pilot on levels `1..t`, `T0` the squared error of `A-H` on levels `<= t0`, and `e` that on the window. The diagonal blocks of level `t` are unknown and may be arbitrarily large.

**One masked round.** Put each level-`t` node in a random set `S` independently with probability `1/2`. Regard `S` also as a set of indices, with complement `S^c`. Let `R_S = (A-H)[S^c, S]`.

* For `x` supported on `S`, `(Ax)[S^c] - (Hx)[S^c] = R_S x[S]`. The unknown diagonal blocks play no role, because a level-`t` node is never in both `S` and `S^c`. The same holds for `A'y` with `y` supported on `S^c`, read on `S`. So `R_S` can be queried exactly.
* Every entry of `R_S` lies in a block of level `<= t`, so `||R_S||_F^2 <= T0 + e`.

Use `4N` queries as in Section 3, with `R = R_S`, simultaneously for all window blocks `b`, with `I = I_b \ S` and `J = J_b ∩ S`. Replace the pilot on `I x J` by `[H[I,J] + X_b]_k` and leave its other entries unchanged.

**Lemma 4.1.** If `N >= 2650 C2 k w`, then after one round, in expectation over fresh randomness and with the prior pilot fixed,

    E e_new <= (3/4) e + 2 a_win + 0.01 (T0 + e),     a_win = sum_{t0 < l <= t} a_l.

*Proof.* A window entry has its row and its column in distinct level-`t` nodes, so it is updated with probability `1/4`. Entries not updated contribute `3e/4` in expectation. On updated parts, `tau_k(A[I,J]) <= tau_k(C_b)`, as a restriction of `[C_b]_k` is a competitor. Apply (2.1) to `C = A[I,J]`, `E = X_b - R_S[I,J]`, and Proposition 3.1. On one level, the sum over `b` of `||R_S[I,:]||_F^2 + ||R_S[:,J]||_F^2` is `2||R_S||_F^2`. The updated parts thus contribute at most

    2 a_win + 13.25 k w C2 * 2(T0+e)/N <= 2 a_win + 0.01(T0+e).   QED

No simultaneous claim over blocks is needed: blocks share the sketch, but only expectations are added.

After a round the pilot on a block is a patchwork of rank-`k` pieces, and its rank may exceed `k`. This is harmless, because the pilot is never the output.

## 5. One new level

**Lemma 5.1.** Let `H` be a pilot on levels `< l` with squared error `T0`. With at most `2740k` queries one can extend it to level `l` with expected squared error on level `l` at most `1.06 a_l + 0.06 T0`.

*Proof.* This is the noisy Gaussian range finder of [C, H] without hashing and without final truncation. Take `s = 36k+1`, `t = 36s+1`. Treat the two orientations separately. For one orientation query `A` on Gaussian vectors (`s` of them) supported on all `J_b`, and `A'` on `t` Gaussian vectors supported on all `I_b`, and subtract the pilot. On rows `I_b` the first gives `Y_b = C_b Omega_b + M_b Gamma`, where `M_b` consists of the residual entries `(I_b, J_c)`, `c != b`, all from coarser levels. Finer blocks do not appear, since the vectors vanish on `I_b`. The second gives `Psi_b'C_b + Theta'N_b` with `N_b` from the entries `(I_c, J_b)`. Over both orientations each coarser entry is used at most once in the `M_b` and at most once in the `N_b`, so `sum||M_b||_F^2 <= T0` and `sum||N_b||_F^2 <= T0`.

Let `Q_b = orth(Y_b)` and use the pilot `Q_b (Psi_b'Q_b)^+ (Psi_b'C_b + Theta'N_b)`. Let `alpha = k/(s-k-1) = 1/35` and `beta = s/(t-s-1) = 1/35`. For a standard Gaussian `G` of size `p x r` with `p > r+1`, `E (G'G)^(-1) = I/(p-r-1)`. Multiplying `Y_b` by the pseudoinverse of the leading right coordinates of `Omega_b` gives

    E||(I-Q_bQ_b')C_b||_F^2 <= (1+alpha) tau_k(C_b)^2 + alpha||M_b||_F^2.

Given `Q_b`, the coefficient error has expected square at most `beta(||(I-Q_bQ_b')C_b||_F^2 + ||N_b||_F^2)`. Summing, the level error is at most `(1+alpha)(1+beta)a_l + (alpha(1+beta)+beta)T0 <= 1.06 a_l + 0.06 T0`. The cost is `2(s+t) = 2664k + 76 <= 2740k`. QED

## 6. The multiscale pilot

`Extend(t0, w)` receives a pilot on levels `<= t0` and returns one on levels `<= t0+w`. For `w = 1` use Lemma 5.1. For `w >= 2` call `Extend(t0, ceil(w/2))`, then `Extend(t0+ceil(w/2), floor(w/2))`, and then perform six masked rounds on the window `(t0, t0+w]` at time `t0+w`, each with `N_w = 2650 C2 k w = 484950000 k w`.

**Proposition 6.1.** For every `w`, every input pilot with squared error `T0`, and every `A`, the squared error `e` on the new levels satisfies `E e <= 9 a_win + 0.06 T0`.

*Proof.* Put `kappa = 9`, `theta = 0.06`. The case `w = 1` is Lemma 5.1. Suppose the claim holds for smaller windows. Let `e1, e2` be the errors after the two calls, with tails `a1 + a2 = a_win`. The second call sees the residual `T0 + e1`. Hence `E e1 <= kappa a1 + theta T0`, `E e2 <= kappa a2 + theta(T0 + E e1)`, and

    E(e1+e2) <= (1+theta) kappa a_win + (2theta + theta^2) T0.

By Lemma 4.1 each round acts as `e -> 0.76e + 2a_win + 0.01T0`. After six rounds, with `0.76^6 < 0.1928` and `sum_{r<6} 0.76^r < 3.364`,

    E e <= [0.1928*1.06*9 + 6.728] a_win + [0.1928*2.06*0.06 + 0.03364] T0
        <= 8.57 a_win + 0.0575 T0.   QED

The constants do not deteriorate with the number of scales. This is where contamination across levels is controlled: a refinement at scale `w` replaces the error accumulated inside the window.

**Cost.** A window of length `w` costs `6*4*N_w <= 1.17e10 k w` for its rounds. Windows at one recursion depth have total length at most `h`, and at most `ceil(lg h)` depths contain windows with `w >= 2`. The full pilot `Extend(0, h)` costs at most `2740kh + 1.17e10 k h ceil(lg h)`, and with `T0 = 0` its squared error `e_off` on levels `1..h` satisfies `E e_off <= 9O`.

## 7. Final stage and proof of Theorem 1

**Diagonal pilot.** Query `A` on `p = 4k+1` Gaussian vectors and set `D_I = ((A-H)Omega)[I,:] Omega[I,:]^+` for each terminal interval `I` of order `2k`. The expected squared diagonal error is `2k/(p-2k-1) = 1` times the off-diagonal error. Including `D` in the pilot, `R = A - H` has

    E||R||_F^2 <= 18 O.                                                                (7.1)

**Final estimate.** All diagonal blocks now have a pilot, so no mask is needed. Take `N = ceil(K k L/eps^2)` with `K = 2.5e6 C2 = 4.575e11`, and apply Section 3 to the full `R` with `4N` fresh queries. Output `[H[I_b,J_b] + X_b]_k` on every block of level `1..h`, and `D_I + (R Omega)[I,:](Omega[I,:])'/N` on each terminal diagonal block. This output is in `H_{n,k}`.

*Off-diagonal excess.* Let `eta_b = ||X_b - R[I_b,J_b]||`. By Proposition 3.1 and (7.1), `sum_b E eta_b^2 <= h C2 * 2 * 18 O/N = 36 h C2 O/N`. By Lemma 2.1 and Cauchy-Schwarz the expected excess over `O` is at most

    5 sqrt(O) sqrt(36 k h C2 O/N) + 7*36 k h C2 O/N
      <= (30/sqrt(2.5e6)) eps O + (252/2.5e6) eps^2 O <= 0.01903 eps O.

*Diagonal error.* Each entry `(i,j)` has variance at most `(||R[i,:]||^2 + R_ij^2)/N`, so the total is at most `(2k+1)*18 O/N <= 54kO/N < 1e-6 eps O`.

The squared output error is therefore `O + Z` with `Z >= 0` (the output is in `H_{n,k}`) and `E Z <= 0.02 eps O`. If `O = 0` the error is zero almost surely. Otherwise, Markov's inequality, used once, gives `P(Z > (2eps+eps^2)O) <= 0.02/2 = 0.01`. This is the RE-03 guarantee.

*Count.* Adding the costs gives `Q`. All masks and Gaussian vectors are drawn in advance and independently of the data (a round whose mask is empty or full is skipped), and pilots are subtracted after the queries, so the algorithm is nonadaptive. When `Q >= n`, query all columns and truncate. Since `h < L`, `ceil(lg h) <= 1 + lg L <= 2 lg L`, and `1/eps^2 > 4`, `Q <= 2e12 (kL lg L + kL/eps^2)`. QED

*Proof of Corollary 2.* Let `U = kL lg L + kL/eps^2` and `V = kL/eps + k/eps^2`. Then `min(n,U)/min(n,V) <= max(1, U/V)`, and

    U/V <= eps lg L + (L/eps^2)/(L/eps + 1/eps^2) = eps lg L + L/(eps L + 1) <= eps lg L + min(L, 1/eps). QED

At fixed accuracy the lower bound `kL` does not need [H]: it follows from [C] in its regime, or from the exact recovery bound `q_* >= k(L+1)`, a dimension count on the subspace of `H_{n,k}` whose sibling blocks use only their first `k` columns.

*Proof of Corollary 3.* Apply Cauchy-Schwarz within each level. The first order term is at most `5 sum_l sqrt(a_l) sqrt(36 k C2 O/N) = 30 sqrt(k C2 nu(A)/N) O`. The other terms are `O(kLO/N)`. So `N = C(k nu_0/eps^2 + kL/eps)` suffices. QED

## 8. Limits of this argument

These are explanations of where the proof stops, not lower bounds on `q_*`.

1. **The factor lg L.** At time `t`, a level refined with a total of `N` queries has error of order `T k/N`. In an algorithm that spends `O(k)` queries per unit of time and treats all residual error as unstructured noise, a level of age `j` has error of order `T/j`. These add up to `T log t`, so refinement at every dyadic scale is natural for this scheme. The error on an old level is mostly of the form `U X' + Y V'` with `U, V` nearly known, and an algorithm that cancels this structure might avoid the logarithm. I have no proof.
2. **The factor min(L, 1/eps).** The last stage charges the whole row and column energy of the residual to each of the `h` levels. This is wasteful if one can use the covariance of the noise. I also tried to turn the loss into a lower bound by placing nearly degenerate rank choices on every level, under Gaussian noise of product covariance. The attempt fails: noise that is large in the critical directions of all levels simultaneously needs total energy of order `L` times the budget. This suggests, but does not prove, that `k/eps^2` is the right second term.
3. The constants are very large, and for moderate `n` the bound selects the `n`-query fallback. No practical claim is made.

## 9. Verification

`python3 -IB verify.py` (standard library only, fixed seeds, refuses `-O` and `-OO`) checks:

* the constant bookkeeping of Sections 3 to 7 in exact rational arithmetic, and the recursion for the cost;
* Lemma 2.1 on random and nearly degenerate instances;
* the coverage pattern of (3.1), and the dyadic inequality of Lemma 3.2;
* the estimator (3.1) on flat, rank-one and low-rank spectra, with the one-sided estimators as negative controls;
* the pair probability `1/4` by enumeration, and masked queries against diagonal blocks of size `1e6`, with an unmasked negative control;
* complete runs through a counting oracle on imbalanced inputs, including large upper residuals over tiny lower signals and the reverse.

The numerical runs use small experimental widths. They check identities and the implementation, and do not certify the expectation bounds, which rest on the proofs above.
