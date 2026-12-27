# IE-27: the Radau IIA spectral disk for all stage numbers up to 300, and exact structure of the factors for all stages

## 0. Status, stated first

**IE-27 is not completely resolved here.** What is proved:

| Result | Scope |
|---|---|
| Theorem 5.3: the conjectured disk, for every real `mu > 0`, and `||U_q - I||_2 < 1` | every `q` with `2 <= q <= 300`, no gaps (computer assisted, `verify.py`) |
| Theorem 2.2: a diagonal scaling turns `I - U_q` into a strictly upper triangular stochastic matrix; `(L_q)_{qq} = q^2` | all `q >= 2` |
| Theorem 3.1: polynomial description of `U_q`, `L_q^{-1}`, `L_q`, and their exact sign patterns | all `q >= 2` |
| Theorem 4.1: `||U_q - I||_2 -> 1`, so no radius below 1 works uniformly in `q` | all `q`, explicit bound |
| Theorem 7.1: a bound for eigenvalues in `(-1,0)`, uniform in `mu`, that needs accretivity of `A_q^{-1}` only | all `q >= 2`, all `mu > 0` |

What is **not** proved: the disk for `q > 300`, and `||U_q - I||_2 < 1` for `q > 300`. No counterexample was found. Section 8 describes the gap and the shortcuts that fail.

Prior work: Holden (13 September 2026, [H]) certified the 66 stage numbers `2,...,64, 80, 96, 128`. Theorem 5.3 fills the gaps in that set and extends it to every stage number through 300. The norm criterion of Section 5 is a perturbed form of Holden's Proposition 4.1, and Lemma 5.1 is his small-shift bound. Short proofs of both are included so that this note is self-contained.

## 1. Statement and reduction

Fix `q >= 2`. Let `R(t) = prod_i (t - c_i)`, where `0 < c_1 < ... < c_q = 1` are the roots of `f(t) = P_q(2t-1) - P_{q-1}(2t-1)`, and let `A` be the Radau IIA matrix `A_ij = int_0^{c_i} l_j`. Write

`D = A^{-1} = L U`, with `L` lower triangular and `U` unit upper triangular, `N = U - I`, `B = L^{-1}`, `r = ||N||_2`.

The conjecture [ADN, Conjecture 1] says that every eigenvalue `nu` of the pencil `(D x M + tau I x K, L x M + tau I x K)`, where `x` is the Kronecker product and `M`, `K` are symmetric positive definite, satisfies `|nu - 1| <= r` whenever `r < 1`.

Diagonalize `tau M^{-1/2} K M^{-1/2}`, whose eigenvalues `mu` are positive. The pencil splits into the `q x q` pencils `(D + mu I, L + mu I)`. Since `D = L + LN`,

`(L + mu I)^{-1}(D + mu I) = I + (I + mu B)^{-1} N`.

So the claim for a fixed `q` follows from, and over all admissible `M`, `K`, `tau` is equivalent to,

(1.1)  `rho((I + mu B)^{-1} N) <= r` for every real `mu > 0`.

**Differentiation.** If `p` is a polynomial with `deg p <= q` and `p(0) = 0`, then

(1.2)  `D (p(c_1),...,p(c_q))^T = (p'(c_1),...,p'(c_q))^T`,

because `p' = sum_j p'(c_j) l_j` and integration gives `p(c) = A p'(c)`.

**Quadrature.** Let `w_i = A_{qi}` be the Radau weights. They are positive, and `sum_i w_i g(c_i) = int_0^1 g` for `deg g <= 2q-2`.

## 2. Cauchy form and a hidden stochastic matrix

Put `v_i = c_i R'(c_i)`, which is nonzero with sign `(-1)^{q-i}`, and `V = diag(v_i)`.

**Lemma 2.1.** `C = V^{-1} D V` has entries

(2.1)  `C_ij = 1/(c_i - c_j)` for `i != j`,  `C_ii = 1/(2 c_i)` for `i < q`,  `C_qq = (q^2+1)/2`.

Moreover `R''(c_i) = -R'(c_i)/c_i` for `i < q`, and `R''(1) = (q^2-1) R'(1)`.

*Proof.* The cardinal functions in (1.2) are `e_j(t) = t prod_{k != j}(t - c_k) / v_j`. For `i != j`, `e_j'(c_i) = c_i R'(c_i) / ((c_i - c_j) v_j) = v_i/(v_j (c_i - c_j))`. For `i = j`, `e_i'(c_i) = 1/c_i + R''(c_i)/(2R'(c_i))`.

Use `x = 2t-1` and primes for `d/dx`. The Legendre equation gives `((1-x^2) f')' = -q(q+1)P_q + q(q-1)P_{q-1}`. At a node, let `s` be the common value `P_q = P_{q-1}`; the right side is then `-2qs`. The relations `(x^2-1)P_q' = q(xP_q - P_{q-1})` and `(1-x^2)P_{q-1}' = q(xP_{q-1} - P_q)` give `(1+x) f' = 2qs` at nodes with `x != 1`. Put `g = (1+x) f'`. Then `((1-x)g)' = -g + (1-x)g'` equals `-2qs`, so `g' = 0` at every interior node. In the variable `t` this says `(tR')'(c_i) = 0`, that is `R''(c_i) = -R'(c_i)/c_i`, and `C_ii = 1/(2c_i)`.

At `x = 1`, `P_n'(1) = n(n+1)/2` and `P_n''(1) = (n-1)n(n+1)(n+2)/8` give `f'(1) = q` and `f''(1) = q(q^2-1)/2`. In the variable `t`, `R''(1)/R'(1) = q^2-1` and `C_qq = 1 + (q^2-1)/2`. QED

The proof also gives `c_i R'(c_i) = const * P_{q-1}(2c_i - 1)` at every node, including `c_q = 1`, so

(2.2)  `v_i / v_q = P_{q-1}(2c_i - 1)`.

`C + C^T = diag(1/c_1,...,1/c_{q-1}, q^2+1)` is positive definite. Hence every leading principal minor of `C`, and of `D`, is positive: the real eigenvalues of a leading block are positive and the others come in conjugate pairs. The factorization `D = LU` therefore exists, is unique, and has positive pivots.

**Theorem 2.2.** For every `q >= 2` let `e = (1,...,1)^T` and define `P` by `N = -V P V^{-1}`. Then

`C e = q^2 e_q`,  `L_qq = q^2`,  `P e = e - e_q`,

and `P` is strictly upper triangular with `P_kj > 0` for all `k < j`. Rows `1,...,q-1` of `P` are probability vectors and row `q` is zero. In particular `r = ||V P V^{-1}||_2`.

*Proof.* From `R''(c_i)/(2R'(c_i)) = sum_{j != i} 1/(c_i - c_j)` and Lemma 2.1, the `i`-th row sum of `C` is `1/(2c_i) - 1/(2c_i) = 0` for `i < q`, and `(q^2-1)/2 + (q^2+1)/2 = q^2` for `i = q`. Since `C = (V^{-1}LV)(I - P)`, we get `(I-P)e = q^2 (V^{-1}LV)^{-1} e_q = (q^2/L_qq) e_q`. The last row of `I - P` is `e_q^T`, so the last component equals 1. This gives `L_qq = q^2` and `(I-P)e = e_q`. Positivity is Theorem 3.1. QED

The identity `L_qq = q^2` explains the observed eigenvalue `1/q^2` of `B`. It also gives `w_q = A_qq = (U^{-1}B)_qq = 1/q^2`.

## 3. The factors as polynomials, and their signs

**Theorem 3.1.** Let `q >= 2`.

(a) For `k < q` there is a unique polynomial `Y_k` with `deg Y_k <= q-1` and
`Y_k(c_j) = 0` for `j > k`,  `Y_k'(c_j) = 0` for `j < k`,  `w_k Y_k'(c_k) = -1`. It satisfies
`B_kj = w_j Y_k(c_j)` and `U_kj = -w_j Y_k'(c_j)` for all `j`.

(b) `sign U_kj = (-1)^{j-k-1}` for `j > k`.

(c) `sign L_ij = (-1)^{i-j}` for `i >= j`, and `sign (U^{-1})_ij = (-1)^{j-i}` for `j >= i`. No entry in these triangles vanishes.

*Proof.* (a) Let `Y` be the polynomial of degree at most `q-1` with `w_j Y(c_j) = B_kj`. For `p` as in (1.2) and `y = p(c)`, exactness of the quadrature in degree `2q-2` gives

`(U y)_k = (B D y)_k = sum_j w_j Y(c_j) p'(c_j) = int_0^1 Y p' = Y(1)p(1) - int_0^1 Y' p = Y(1) p(1) - sum_j w_j Y'(c_j) p(c_j)`.

`B` is lower triangular, so `Y(c_j) = 0` for `j > k`, and in particular `Y(1) = 0`. Since `y` is arbitrary, `U_kj = -w_j Y'(c_j)`, and the unit upper triangular shape of `U` gives the remaining conditions. Conversely, if `Y` has the stated properties, the row `b_j = w_j Y(c_j)` is supported on `j <= k`, and the same identity shows that the first `k` entries of `bD` are `(0,...,0,1)`. The leading `k x k` block of `D` is invertible, so `b`, and hence `Y`, is unique.

(b) `Y_k'` is not zero and has degree at most `q-2`. It vanishes at the `k-1` nodes `c_j`, `j < k`. By Rolle it vanishes in each of the `q-k-1` gaps between the consecutive zeros `c_{k+1} < ... < c_q` of `Y_k`. That is `q-2` zeros, so they are all the zeros and all are simple. Hence `Y_k'` has no zero in `[c_k, c_{k+1}]` and changes sign exactly once in each gap `(c_j, c_{j+1})`, `j > k`. As `-Y_k'(c_k) > 0`, the sign of `-Y_k'(c_j)` is `(-1)^{j-k-1}` for `j > k`.

Since `P_kj = -U_kj v_j / v_k` and `sign(v_j/v_k) = (-1)^{j-k}`, this is `P_kj > 0`.

(c) `(I-P)^{-1} = I + P + ... + P^{q-1}` has strictly positive entries on and above the diagonal, and `U^{-1} = V (I-P)^{-1} V^{-1}`. For `L`, let `p_j` be the polynomial of (1.2) with values `p_j(c_i) = (U^{-1})_{ij}`. Then `L = D U^{-1}` means `L_ij = p_j'(c_i)`. So `p_j(c_j) = 1`, `p_j(c_i) = 0` for `i > j`, `p_j'(c_i) = 0` for `i < j`, and `p_j'(c_j) = L_jj > 0`. Let `j < q`. Since `p_j` increases at `c_j` from the value 1 and vanishes at `c_{j+1}`, `p_j'` has a zero in `(c_j, c_{j+1})`. It has one more in each gap `(c_i, c_{i+1})`, `j < i < q`. Together with `c_1,...,c_{j-1}` these are `(j-1) + 1 + (q-j-1) = q-1 >= deg p_j'` zeros. So all are simple and there are no others, and `p_j'` changes sign exactly once in each of these gaps. Hence `sign L_ij = (-1)^{i-j}`. QED

## 4. The radius tends to one

**Theorem 4.1.** For all `q >= 2`,

`r_q^2 >= 1 - v_q^2 / sum_i v_i^2 = 1 - 1 / sum_i P_{q-1}(2c_i-1)^2`,

and `sum_i P_{q-1}(2c_i-1)^2 >= 1 + (2/(9 pi^2)) m_q`, where `m_q = max(0, floor(log_2(sqrt(2) q/pi)))`. Hence `liminf r_q >= 1`.

*Proof.* Theorem 2.2 gives `N V e = -V P e = -V(e - e_q)`, so `||N V e||^2 = sum_{i<q} v_i^2` while `||V e||^2 = sum_i v_i^2`. This is the first inequality, by (2.2).

*Weights.* We show

(4.1)  `w_i v_i^2 = c_i v_q^2 / q^2`, that is, `P_{q-1}(2c_i-1)^2 = c_i/(q^2 w_i)`.

The form `2 sum_i w_i p(c_i) p~'(c_i)`, symmetrized in `p`, `p~`, equals `p(1)p~(1)` plus a multiple `gamma` of the product of the leading coefficients of degree `q`, since the quadrature is exact up to degree `2q-2`. The coefficient of `t^q` in `e_i` is `1/v_i`. So the off-diagonal entries of `WD + D^T W`, `W = diag(w_i)`, give `w_i v_i^2 - w_j v_j^2 = gamma (c_i - c_j)`. The diagonal entry for `i < q` is `w_i/c_i = gamma/v_i^2`. Hence `w_i v_i^2 = gamma c_i` for all `i`, and `w_q = 1/q^2` gives `gamma = v_q^2/q^2`.

*Nodes near 1.* Number the nodes from the right, `c_{q-m} = 1 - s_m`, `s_0 = 0`. At the `m`-th largest zero `x_m` of `P_q`, `P_{q-1}(x_m)` has sign `(-1)^{m-1}`, so `P_q - P_{q-1}` alternates there. It therefore has a root between `x_{m+1}` and `x_m` for `1 <= m <= q-1`, and these are all the interior nodes. Bruns' inequality `theta_m < 2 m pi/(2q+1)` for `x_m = cos theta_m` ([Sz, Section 6.21]) gives, for `1 <= m <= q-1`,

`s_m <= sin^2(theta_{m+1}/2) <= (pi^2/4) (m+1)^2/q^2`.

*Separation.* For `k < q`, `sum_{i>k} w_i <= 1 - c_k`. Take the polynomial `T` of degree at most `2q-3` with `T(c_i) = 0` for `i <= k`, `T(c_i) = 1` for `i > k`, and `T'(c_i) = 0` for interior nodes `i != k`. These are `2q-2` Hermite conditions. `T'` has the `q-2` prescribed zeros, plus one zero in each of the `(k-1) + (q-k-1) = q-2` gaps other than `(c_k, c_{k+1})`. That is `2q-4 >= deg T'` zeros, so there are no others and all are simple. Hence `T` increases on `(c_k, c_{k+1})`. Following the simple sign changes of `T'` outward, `T <= 1` to the right of `c_k` and `T <= 0` on `[0, c_k]`. So `sum_{i>k} w_i = int_0^1 T <= 1 - c_k`.

*Dyadic blocks.* Let `a >= 0` with `2^{a+1} <= sqrt(2) q/pi`, which is less than `q-1/2`, so `2^{a+1} <= q-1`. Let `J_a` be the nodes with right index `m`, `2^a <= m < 2^{a+1}`. For these `s_m <= 1/2`, so `c >= 1/2`. Separation at the node of index `2^{a+1}` gives `sum_{J_a} w <= (pi^2/4)(2^{a+1}+1)^2/q^2 <= (9 pi^2/4) 4^a/q^2`. By Cauchy-Schwarz `sum_{J_a} 1/w >= 4^a / sum_{J_a} w >= 4q^2/(9 pi^2)`. So each block contributes at least `2/(9 pi^2)` to `sum_i c_i/(q^2 w_i)`. The endpoint contributes 1, and there are `m_q` admissible values of `a`. QED

The rate here is not sharp. Numerically `(1 - r_q) sqrt(q)` slowly increases and is about `1.15` at `q = 200`.

## 5. A single inequality that covers all shifts

**Lemma 5.1** (Holden [H, Theorem 3.1]). If `0 < mu <= 1/(q ||B||_2)`, then `rho((I + mu B)^{-1}N) <= r`.

*Proof.* Suppose `(I + mu B)^{-1} N x = lambda x` with `|lambda| > r` and `x != 0`. Then `(lambda I - N)x = -lambda mu B x`. Since `N^q = 0`, `lambda (lambda I - N)^{-1} = sum_{k<q} (N/lambda)^k` has norm less than `q`. So `||x|| < q mu ||B|| ||x||`, a contradiction. QED

**Theorem 5.2** (perturbed form of [H, Proposition 4.1]). Let `0 < t <= r^2`, let `S` be real symmetric, and let `eps >= 0`, `delta > 0` satisfy

(5.1)  `L (I - N N^T / t) L^T >= S^2 - eps I`,  `L + L^T + 2S >= delta I`

in the Loewner order. Then `||(I + mu B)^{-1} N||_2 <= r` for every real `mu >= eps/delta`.

*Proof.* The claim is `r^2 (I + mu B)(I + mu B)^T - N N^T >= 0`. Apply the congruence by `L` and divide by `r^2`. It becomes `Q(mu) = L(I - NN^T/r^2)L^T + mu(L + L^T) + mu^2 I >= 0`. Since `t <= r^2`,

`Q(mu) >= S^2 - eps I + mu(L + L^T) + mu^2 I = (mu I - S)^2 + mu(L + L^T + 2S) - eps I >= (mu delta - eps) I >= 0`. QED

If in addition `eps/delta <= 1/(q||B||_2)`, Lemma 5.1 and Theorem 5.2 together cover every `mu > 0`, and (1.1) holds for that `q`. There is no grid in `mu`. The hypothesis `r < 1` is not needed.

**Theorem 5.3 (computer assisted).** For every integer `q` with `2 <= q <= 300` one has `||U_q - I||_2 < 1`, and `rho((I + mu L_q^{-1})^{-1}(U_q - I)) <= ||U_q - I||_2` for every real `mu > 0`. Consequently IE-27 holds at each of these stage numbers, for all symmetric positive definite `M`, `K` of any size and all `tau > 0`.

*Proof.* For each `q`, `verify.py` establishes (5.1) with `delta` just below `1/2`, the overlap `eps/delta < 1/(q||B||_2)`, and an upper bound `r < 1`, using the rigorous error bounds of Section 6. QED

## 6. Why the computation is a proof

*Nodes.* The coefficients of `P_q(2t-1) - P_{q-1}(2t-1)` are integers. Exact integer arithmetic checks that `t = 1` is a root and that the polynomial changes sign across `q-1` disjoint dyadic brackets in `(0,1)`, each of half-width at most `2^{-280}`. A polynomial of degree `q` has no further roots.

*Factors.* `C` is rounded from (2.1) to 288 fractional bits and factored in fixed-point integer arithmetic, `C ~ L~ W~`. The residual `E = C - L~ W~` is bounded from an exact integer evaluation plus the node error. The true factors are recovered by the following lemma.

**Lemma 6.1.** If `F = L~^{-1} E W~^{-1}` has `f = ||F||_F <= 1/8`, then `C = L~(I+X)(I+Y)W~` with `X` lower triangular, `Y` strictly upper triangular and `||X||_F, ||Y||_F <= 2f`. By uniqueness these are the LU factors of `C`.

*Proof.* The equation is `X + Y + XY = F`. Let `Z -> (low Z, up Z)` split a matrix into its lower and strictly upper triangles, so that `||low Z||_F^2 + ||up Z||_F^2 = ||Z||_F^2`. The map `(X,Y) -> (low(F - XY), up(F - XY))` sends the ball `||X||_F^2 + ||Y||_F^2 <= 4f^2` into itself, because `f + 2f^2 <= 2f`. Its Lipschitz constant there is at most `2 sqrt(2) f < 1/2`, so it is a contraction. The fixed point solves the equation. QED

`||W~^{-1}||_F <= 2q` because the computed `W~` is `I` minus a nonnegative strictly upper triangular matrix with row sums at most `1 + 2^{-120}` (checked). `||L~^{-1}||` is bounded through a floating-point inverse with bounded residual. The program checks that all these errors together change `L` and `N` by less than `2^{-80}` per entry before one correctly rounded conversion to binary64.

*Floating point.* All later steps use binary64 with rounding to nearest, `u = 2^{-53}`. Inner products of length `n` have error at most `gamma_n sum |x_i y_i|` with `gamma_n = nu/(1-nu)`, or `2.01 u sum |x_i y_i|` when the rounded products are summed with the correctly rounded `math.fsum`. These are converted to Frobenius norm bounds.

*The certificate.* The program takes `t` from a trial vector, `t <= ||N^T x||^2/||x||^2 <= r^2`. It forms `K = L(I - NN^T/t)L^T`, computes an approximate square root `S` of the positive part of `K`, and takes for `eps` a bound on the Frobenius norm of `K - S^2` including all rounding errors. No accuracy of the eigenvector routine is assumed. The second inequality in (5.1) is checked by a floating-point Cholesky factorization of `L + L^T + 2S - (1/2)I`. If it runs to completion, the smallest eigenvalue of its input is at least `-gamma_{n+1}/(1-gamma_{n+1})` times the trace ([Hi, Theorem 10.3]). The bound `r < 1` uses the Schur test with a positive vector.

*Controls.* The certificate routine rejects Holden's generic matrices, for which the inequality is false, and corrupted Radau data. The cases `q = 2, 3` are checked exactly over `Q(sqrt 6)` starting from the definition of `A_q`.

*Reproduction.* `python3 -IB verify.py` checks `2 <= q <= 200`. The full range of Theorem 5.3 needs `python3 -IB verify.py --max-q 300`. Python 3 with its standard library is enough.

## 7. Real eigenvalues, for all q and all shifts

**Theorem 7.1.** Let `q >= 2`, and let `H` be symmetric positive definite with `HD + D^T H >= 0`. Let `omega_H` be the largest eigenvalue of the symmetric part of `H^{1/2} U^{-1} H^{-1/2}`. For every `mu > 0`, every eigenvalue `lambda` of `(I + mu B)^{-1}N` in the real interval `(-1, 0)` satisfies

`|lambda| <= 1 - 1/omega_H`.

The matrix `H = W = diag(w_i)` is admissible for every `q`.

*Proof.* Let `lambda = -kappa`, `0 < kappa < 1`, with real eigenvector `x`. Then `(D + mu I)x = (1-kappa)(L + mu I)x`. Since `L = D U^{-1}`, the vector `z = x - (1-kappa)U^{-1}x` satisfies `D z = -mu kappa x`. Hence `0 <= z^T H D z = -mu kappa z^T H x`, so `z^T H x <= 0`, that is `x^T H x <= (1-kappa) x^T H U^{-1} x <= (1-kappa) omega_H x^T H x`.

For `H = W`, the computation in the proof of (4.1) gives `WD + D^T W = e_q e_q^T + gamma g g^T` with `g_i = 1/v_i` and `gamma = v_q^2/q^2 > 0`. QED

The value `lambda = -1` never occurs, since `det(D + mu I) > 0`. The theorem does not exclude real eigenvalues below `-1`. For `q <= 300` Theorem 5.3 does. Accretivity of `L`, which is only observed numerically, is not used.

Taking `H = W` gives a bound independent of `mu`, but numerically it is weaker than `r_q` for large `q`: at `q = 160` it is `0.920`, while `r_q = 0.910`. So Theorem 7.1 does not settle IE-27, even for real eigenvalues.

## 8. The remaining gap, and what does not work

Open after this note: (1.1) and `r_q < 1` for `q > 300`. One sufficient route is (5.1) for all `q` with `t = r^2` and `eps = 0`. The numerical evidence is favorable: the smallest eigenvalue of `L + L^T + 2S` stays above `0.7`, exceeds `2` for the values sampled from `q = 5` on, and grows slowly.

The statements below are **numerical observations, not theorems**. They explain why the natural shortcuts were abandoned.

1. *Weighted Lyapunov argument with `H = W`.* `WL + L^T W` was positive definite for every `q` tested up to 200, which makes `(I + mu B)^{-1}` a contraction in the `W` norm. But `||N||_W` is far larger than `r`: `0.818` against `0.410` at `q = 3`, and above 1 from `q = 6` on (`1.092` at `q = 8`, `1.227` at `q = 160`). The numerical radius of `N` in the `W` norm also exceeds 1 from about `q = 40` on.
2. *Any diagonal `H`.* A semidefinite search at `q = 24` over diagonal `H` with `HL + L^T H >= 0` found no bound on the spectral radius below `0.87`, even using the numerical radius instead of the norm, while `r = 0.774`.
3. *Euclidean accretivity.* `L + L^T` is indefinite from `q = 3` on, and so are `D + D^T` and `A + A^T` already at `q = 2`. The negative eigenvalues of `L + L^T` grow like `q^2`. Holden's exact example at `q = 3` proves that `B + B^T` is indefinite there.
4. *Complex eigenvalues.* The eigenvalue of largest modulus need not be real: at `q = 8`, `mu = 1` it is one of the pair `0.118 +- 0.244i` (approximately). An argument for real eigenvalues does not suffice.
5. *Uniform constants.* By Theorem 4.1 the target radius tends to 1. Numerically both `1 - r_q` and `1 - max_mu rho` decay like `q^{-1/2}`, with constants near `1.15` and `2.16`. A proof for all `q` must resolve this scale.

## References

- [ADN] O. Axelsson, I. Dravins, M. Neytcheva, *Stage-parallel preconditioners for implicit Runge-Kutta methods of arbitrarily high order, linear problems*, Numer. Linear Algebra Appl. 31(1) (2024), e2532, https://doi.org/10.1002/nla.2532. Conjecture 1. Its text was consulted here through the IE-27 page.
- [O] M. Outrata, *On recent advances of spectral analysis for systems arising from fully-implicit RK methods*, PAMM 26(1) (2026), e70082, https://doi.org/10.1002/pamm.70082, preprint https://arxiv.org/abs/2510.21241v1. The preprint recalls that the conjecture is open for general stage numbers. It writes "diameter" where the IE-27 page, following the original, has the radius.
- [IE] OpenProblemsInNLA, IE-27, https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/linear-systems-and-elimination/IE-27, status "Partially resolved", read on 27 December 2026.
- [H] S. Holden, *IE-27: Continued analysis and verified extensions*, 12 September 2026, in `references/holden-ie-extensions-2026-09-13` of the same repository.
- [Sz] G. Szego, *Orthogonal Polynomials*, 4th ed., AMS, 1975, Section 6.21.
- [Hi] N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM, 2002, Theorem 10.3.

A bounded literature search on 27 December 2026 (the IE-27 page and its commit history, arXiv listings on Radau IIA preconditioners including arXiv:2609.34620v2, and general web searches) found no proof or counterexample for all stage numbers.
