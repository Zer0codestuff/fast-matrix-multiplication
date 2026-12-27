# MI-01 in the noncommuting interior: three-column reduction, a near-isometric compression theorem, and an exact one-block reformulation

## 0. Status, read this first

**MI-01 is NOT resolved here.** The sharp constant-1 inequality for arbitrary noncommuting 2 x N blocks remains open for `4/3 < p < 2` and `2 < p < 4`, and also for `1 < p <= 4/3` when the scalar dual matrix has a negative entry. No counterexample was found. What is proved, for arbitrary noncommuting blocks:

| Result | Scope |
|---|---|
| **Theorem A** | MI-01 for all N is equivalent to MI-01 for N <= 3, for each fixed `p >= 1`. With m rows, N <= m(m+1)/2 suffices. |
| **Theorem B** | For all m x n partitions and `2 <= p <= 4`: `||T||_p <= ||C||_2^{4/p-1} ||C||_4^{2-4/p}`, `C = C_p(T)`. Analogue between any consecutive even integers. |
| **Theorem C** | Two rows: MI-01 holds up to a factor `1.01` on `[2,4]` and up to a factor `1.06` on `[4/3,2]`. |
| **Theorem D** | Dual lower bounds for `1 < p <= 2`, and exact MI-01 for `1 < p <= 4/3` when the scalar dual matrix is entrywise nonnegative. |
| **Theorem E** | Entropy form at `p = 2`, all m x n: `S(TT*) >= sum p_ij S_ij + H_2(CC^T)`. |
| **Theorem F** | For `p > 2`, two-row MI-01 is equivalent to a statement about one PSD 2 x 2 block matrix and a pair of block-diagonal majorants. |

Corrections to the problem framing. (i) MI-01 is a two-row conjecture. The m x n extension with m, n >= 3 is already known to be false (Audenaert 2008, Section 5), so it is not an open target. (ii) `p >= 4` is already known for all 2 x N. (iii) Audenaert Section 2.2 already explains that duality from `p'` to `p` works when the scalar dual is nonnegative, so the last clause of Theorem D is his remark combined with his `p >= 4` theorem, recorded for completeness and not claimed as new.

Previous best uniform constant on the open range: Zhang, arXiv:2410.21961v4, Corollary 1.16, factor `2^{|1/2-1/p|}`, that is up to `2^{1/4} = 1.189...` on `[4/3,4]`. The novelty of Theorems A, B, C, E, F rests on a bounded literature search only.

## 1. Notation and imported facts

`T = [T_ij]` is m x n with complex matrix blocks, padded by zeros to a common size. `||.||_p` is the Schatten norm, `C_p(T) = [ ||T_ij||_p ]`. `S(rho) = -tr rho log rho`, with `S(X) := S(XX*)` for a block X, and `H_2(M) = -log tr M^2`.

Imported: (I1) Holder and duality for Schatten norms. (I2) Hadamard three lines theorem and its Schatten form: if `F` is bounded and continuous on `0 <= Re z <= 1`, analytic inside, matrix valued, and `1/p = (1-t)/a + t/b`, then `||F(t)||_p <= sup_y ||F(iy)||_a^{1-t} sup_y ||F(1+iy)||_b^t`. (I3) For PSD matrices, `||.||_q` is convex for `q >= 1` and concave for `0 < q <= 1` (by the noncommutative reverse Minkowski / variational formula `||A||_q = inf { tr(A X) : X > 0, tr(X^{-q/(1-q)}) = 1 }` for `0 < q < 1`). (I4) Audenaert: two-row MI-01 for `p >= 4`. (I5) Sion's minimax theorem.

**Lemma 1.1 (even exponents, all m x n; classical).** For an integer `k >= 1`, `||T||_{2k} <= ||C_{2k}(T)||_{2k}`, with equality for `k = 1`.

*Proof.* Expand `tr (TT*)^k` as a sum over closed index paths of traces of products of 2k blocks and adjoints of blocks. By Holder each term is at most the product of the `2k`-norms of its factors. The sum of those products is `tr (CC^T)^k`. For `k = 1` both sides are `sum ||T_ij||_2^2`. QED

**Lemma 1.2 (2 x 2 positive powers preserve entrywise nonnegativity).** For every real 2 x 2 symmetric PSD matrix `M` with `M_12 >= 0` and every `s > 0`, the matrix `M^s` is entrywise nonnegative. Consequently, for every `p >= 2`, `Y -> ||Y||_p` is entrywise nondecreasing on nonnegative 2 x N matrices.

*Proof.* Let `lambda_1 >= lambda_2 >= 0` be the eigenvalues of `M`. If `M_12 = 0`, `M` is diagonal and `M^s` is diagonal with nonnegative entries. If `M_12 > 0`, then `lambda_1 > lambda_2 >= 0`, and Lagrange interpolation gives `(M^s)_12 = ((lambda_1^s - lambda_2^s)/(lambda_1 - lambda_2)) M_12 > 0`; the diagonal entries of `M^s` are nonnegative because `M^s` is PSD. For `p >= 2`, `Y -> ||Y||_p^p = tr((YY^T)^{p/2})` is `C^1` on `R^{2 x N}` with gradient `p (YY^T)^{(p-2)/2} Y`, which is entrywise nonnegative on `Y >= 0` since `M = YY^T` is 2 x 2 PSD with `M_12 >= 0` and `(p-2)/2 >= 0`. QED

## 2. Theorem A: three columns suffice

**Theorem A.** Fix `p >= 1` and `m`. Suppose the MI-01 inequality at `p` holds for every m-row block matrix with at most `m(m+1)/2` block columns. Then it holds for every number of block columns. In particular two-row MI-01 at `p` is equivalent to its N <= 3 case. One may also assume the matrices `c_j c_j^T` are linearly independent, where `c_j` are the columns of `C_p(T)`.

*Proof.* Dropping zero block columns leaves both sides unchanged, so assume all block columns `T_j` (and hence all `c_j`) are nonzero; let `q = p/2`. For `lambda` in `R_{>=0}^N` let `T_lambda` have block columns `sqrt(lambda_j) T_j`. Then `C_p(T_lambda)` has columns `sqrt(lambda_j) c_j`, so

    ||T_lambda||_p^2 = || sum_j lambda_j T_j T_j* ||_q,    ||C_p(T_lambda)||_p^2 = || sum_j lambda_j c_j c_j^T ||_q.

Put `M = sum_j c_j c_j^T` and `Pi = { lambda >= 0 : sum_j lambda_j c_j c_j^T = M }`. This contains `(1,...,1)`. It is bounded because `sum_j lambda_j |c_j|^2 = tr M` and each `c_j` is nonzero, so it is a compact polytope. On `Pi` the second quantity is constant.

By (I3), the first quantity is a concave function of `lambda` for `p <= 2`, hence attains its minimum over `Pi` at a vertex. For `p >= 2` it is convex and attains its maximum at a vertex. So in both cases a violation at `(1,...,1)` yields a violation at a vertex.

At a vertex the matrices `c_j c_j^T` with `lambda_j > 0` are linearly independent, otherwise `lambda` could be moved both ways along a linear relation while staying in `Pi`. They lie in the real symmetric m x m matrices, a space of dimension `m(m+1)/2`. So at most `m(m+1)/2` columns survive. For `m = 2` this is 3. QED

**Remark 2.1.** Parallel columns of `C_p(T)` are merged by the same argument. For rank-one `C_p(T)` it reduces to N = 1, which recovers that known special case.

**Remark 2.2 (derivative at p = 2).** The same proof applies to the infinitesimal inequality of Section 5, because on `Pi` every `T_lambda T_lambda*` has constant trace `tr M = 1`, `S(sum lambda_j T_j T_j*)` is concave in `lambda`, the block entropy term is linear in `lambda`, and the scalar entropy term `S(M)` is constant on `Pi`.

## 3. Theorem B: interpolation with scalar moduli held in place

**Theorem B.** Let `T` be any m x n block matrix, let `a = 2k < b = 2k+2` be consecutive even integers, `a <= p <= b`, `1/p = (1-t)/a + t/b`, and `C = C_p(T)`. For every pair of nonnegative m x n matrices `E, F` with `C_ij = E_ij^{1-t} F_ij^t` for all i, j,

    ||T||_p <= ||E||_a^{1-t} ||F||_b^t.                                       (3.1)

In particular `||T||_p <= ||C||_a^{1-t} ||C||_b^t`, and for `2 <= p <= 4`

    ||T||_p <= ||C||_2^{4/p-1} ||C||_4^{2-4/p}.                               (3.2)

*Proof.* If `t = 0` (`p = a`) or `t = 1` (`p = b`), the claim is Lemma 1.1 directly (`C = E` or `C = F`). Assume therefore `0 < t < 1`, so `E_ij, F_ij > 0` whenever `c_ij = ||T_ij||_p > 0`. Take a polar decomposition `T_ij = W_ij |T_ij|` and set

    T_ij(z) = E_ij^{1-z} F_ij^z W_ij (|T_ij|/c_ij)^{p((1-z)/a + z/b)},

with powers taken on the support of `|T_ij|`. If `c_ij = 0` set `T_ij(z) = 0`. This is analytic, bounded and continuous on the strip `0 <= Re z <= 1`, since `E_ij, F_ij > 0` whenever `c_ij > 0`. At `z = t` the exponent is 1 and `T(t) = T`.

On `Re z = 0`, the singular values of `T_ij(z)` are `E_ij (s/c_ij)^{p/a}` with `s` running over the singular values of `T_ij`. So `||T_ij(z)||_a = E_ij (sum s^p / c_ij^p)^{1/a} = E_ij`. Thus `C_a(T(z)) <= E` entrywise (entries with `c_ij = 0` are replaced by zero), and Lemma 1.1 with entrywise monotonicity of `tr (CC^T)^k` gives `||T(z)||_a <= ||E||_a`. Similarly `||T(z)||_b <= ||F||_b` on `Re z = 1`. Now apply (I2).

For the last claims take `E = F = C`. When `a = 2, b = 4`, `t = 2 - 4/p`. QED

**Remark 3.1.** Constant-1 compression is false for 3 x 3 partitions, so (3.2) is a true replacement in a range where the literal extension fails. Equality holds in (3.2) for `T = C (x) X` with `C >= 0` whose nonzero singular values are equal, in particular for rank-one C. The right side of (3.2) is never larger than Zhang's `r^{1/2-1/p} ||C||_p`, `r = rank C`, because `||C||_4 <= ||C||_2 <= r^{1/2-1/p} ||C||_p`.

**Limit of the method.** Optimizing (3.1) over E, F gives the Calderon product norm. For a 2 x 2 scalar C this optimum is still strictly larger than `||C||_p` (numerically by up to about 0.6 percent for endpoints 2 and 4). So interpolation between `p = 2` and `p = 4` alone cannot prove MI-01.

## 4. Theorems C and D: two rows and the dual range

**Theorem D.** Let `1 < p <= 2`, `p' = p/(p-1)`, `C = C_p(T)`.

(a) (all m x n) If `4/3 <= p <= 2` and `t = 2 - 4/p'`, then for every nonzero `Y >= 0`,

    ||T||_p >= <Y, C> / ( ||Y||_2^{1-t} ||Y||_4^t ).

(b) (two rows) If `1 < p <= 4/3`, then `||T||_p >= sup_{Y >= 0, Y != 0} <Y, C> / ||Y||_{p'}`.

(c) (two rows) If `1 < p <= 4/3`, `rank C = 2`, and `U = (CC^T)^{(p-2)/2} C` has no negative entry, then `||T||_p >= ||C_p(T)||_p`.

*Proof.* Set `X_ij = Y_ij W_ij |T_ij|^{p-1} / c_ij^{p-1}`, and `X_ij = 0` if `c_ij = 0`. Then `||X_ij||_{p'} <= Y_ij` and `Re tr X*T = sum Y_ij c_ij = <Y, C>`. By duality `||T||_p ||X||_{p'} >= <Y, C>`. For (a), bound `||X||_{p'}` by (3.2) at exponent `p'` in `[2,4]`, using entrywise monotonicity of the 2 and 4 norms on nonnegative matrices. For (b), use (I4) at `p' >= 4`: `||X||_{p'} <= ||C_{p'}(X)||_{p'} <= ||Y||_{p'}`, where the last step is Lemma 1.2 (monotonicity of `||.||_{p'}` on nonnegative two-row matrices). For (c), take `Y = U`. Then `<U, C> = ||C||_p^p` and `||U||_{p'} = ||C||_p^{p-1}`. QED

**Theorem C.** For every two-row T with arbitrary noncommuting blocks and any N:

    ||T||_p <= 1.01 ||C_p(T)||_p          (2 <= p <= 4),
    ||T||_p >= ||C_p(T)||_p / 1.06        (4/3 <= p <= 2).

More precisely the factors may be taken as `K_p`, `L_p`, where with `s = p/2` in the first case and `s = p'/2` in the second, both in `[1,2]`,

    log K_p = max_{0<=v<=1} (1/(2s)) [ (2-s) log(1+v) + (s-1) log(1+v^2) - log(1+v^s) ],
    log L_p = max_{0<=v<=1} [ (1 - 1/(2s)) log(1 + v^{s/(2s-1)}) - (3/2 - 1/s) log(1+v) + (1/2 - 1/(2s)) log(1+v^2) ].

Both factors tend to 1 as `p -> 2`, and `K_p -> 1` as `p -> 4`.

*Proof.* If `C = 0` then `T = 0` and both bounds hold. Otherwise C has at most two nonzero singular values; by homogeneity let them be `1` and `sqrt(v)`, `0 <= v <= 1`. Then `log ||C||_r = (1/r) log(1 + v^{r/2})`. Substituting into (3.2) with `t = 2 - 2/s` gives the expression for `K_p`. For `L_p`, use Theorem D(a) with `Y = C`: `||T||_p >= ||C||_2^{1+t} / ||C||_4^t`, with `1/p = 1 - 1/(2s)`, `p/2 = s/(2s-1)`, `t = 2 - 2/s`. This gives the stated expression.

The numerical bounds are certified on the whole rectangle `(v,s)` in `[0,1] x [1,2]` by adaptive subdivision in `verify.py`. On a box, every summand is monotone in v and in s separately, so inserting the appropriate endpoints gives a true upper bound. For `K` the box bound is

    (1/(2 s_-)) max(0, (2-s_-) log(1+v_+) + (s_+-1) log(1+v_+^2) - log(1+v_-^{s_+})),

and for `L`, with `e(s) = s/(2s-1)` decreasing in s so that `v^{e(s)}` is increasing in s,

    (1-1/(2s_+)) log(1+v_+^{e(s_+)}) - (3/2-1/s_-) log(1+v_-) + (1/2-1/(2s_+)) log(1+v_+^2).

An absolute padding of `1e-9` dominates the floating point rounding of these few elementary operations. QED

Non-certified grid values: `max K_p = 1.00914...` near `p = 2.72`, and `max L_p = 1.05512...` at `p = 4/3`, `L_{1.5} = 1.0322`, `L_{1.9} = 1.0037`.

## 5. Theorem E: the derivative at p = 2

At `p = 2` MI-01 is an equality. Normalize `||T||_2 = 1`, `C = C_2(T)`, `p_ij = c_ij^2`, and let `S_ij` be the entropy of `T_ij T_ij* / p_ij`. Differentiation shows that the infinitesimal version of MI-01 at `p = 2` is

    S(TT*) >= sum p_ij S_ij + S(CC^T).                                        (5.1)

For two rows (5.1) is open. It is false for general m x n.

**Theorem E.** For every m x n block matrix with `||T||_2 = 1`, and every `F >= 0` with `F_ij > 0` whenever `p_ij > 0`,

    S(TT*) >= sum p_ij S_ij + 2 sum p_ij log(F_ij^2 / p_ij) - log tr (FF^T)^2.  (5.2)

In particular, with `F = C`,

    S(TT*) >= sum p_ij S_ij + H_2(CC^T).                                       (5.3)

*Proof.* We may set `F_ij = 0` where `p_ij = 0`, which only lowers the last trace. For `p > 2` near 2 put `t = 2 - 4/p` and define E by `C_p(T)_ij = E_ij^{1-t} F_ij^t` on the support (and `E_ij = 0` outside). Theorem B gives

    log ||T||_p <= ((1-t)/2) log sum E_ij^2 + t log ||F||_4,    log E_ij = (log ||T_ij||_p - t log F_ij)/(1-t).

Both sides vanish at `p = 2`, so the right derivative of the left side is at most that of the right side. Since `dt/dp = 1` at `p = 2` and `(d/dp) log ||X||_p = -(1/4) S(XX*/||X||_2^2)` at `p = 2`, we get

    -S(TT*)/4 <= sum p_ij ( log c_ij - S_ij/4 - log F_ij ) + log ||F||_4.

Multiply by -4 and use `log c_ij = (1/2) log p_ij`. QED

The bound (5.3) has the shape of (5.1) with the von Neumann entropy of the 2 x 2 scalar state replaced by its Renyi-2 entropy, `H_2 <= S`. Equality holds for `T = C (x) X` when the nonzero singular values of C are equal.

## 6. Theorem F: an exact one-block reformulation for p > 2

Let `2 < p < infinity`, `r = p/(p-2)`, `q = p/2`, so `1/q + 1/r = 1`. For a PSD matrix `S` on `C^d + C^d` define

    R_S = { (u,v) : there is D_1 (+) D_2 >= S with ||D_1||_r <= u, ||D_2||_r <= v }.

**Theorem F.** For fixed d, the following are equivalent.

1. `||T||_p <= ||C_p(T)||_p` for all N and all two-row T whose blocks have d rows.
2. For every PSD S on `C^d + C^d` there is a real PSD 2 x 2 matrix Y with `Y_12 >= 0` and `||Y||_r <= ||S||_r`, such that `diag(u,v) >= Y` implies `(u,v) in R_S`.

*Proof of 2 => 1.* Let `T != 0` and `S = (TT*)^{q-1} / ||(TT*)^{q-1}||_r`, so `||S||_r = 1` and `||T||_p^2 = ||TT*||_q = sum_j tr T_j* S T_j`. Let `T_j = [A_j; B_j]`, `c_j = (a_j, b_j)`. If `diag(u,v) >= Y`, choose `D_1, D_2` as in 2. By Holder,

    tr T_j* S T_j <= tr A_j A_j* D_1 + tr B_j B_j* D_2 <= a_j^2 u + b_j^2 v.

The majorant may depend on j. The infimum of `a^2 u + b^2 v` over `diag(u,v) >= Y` equals `c^T Y c`, since for `Y_12 = 0` it is attained at `(Y_11, Y_22)` and for `Y_12 > 0` it is approached with `u = Y_11 + x`, `v = Y_22 + Y_12^2/x` (`x > 0`). Summing, `||T||_p^2 <= tr(CC^T Y) <= ||CC^T||_q ||Y||_r <= ||C||_p^2`.

*Proof of 1 => 2.* If `S = 0` take `Y = 0`; otherwise scale so `||S||_r = 1`. For `c = (a,b) >= 0` let `phi(c)` be the maximum of `tr T_0* S T_0` over `T_0 = [A;B]` with d columns, `||A||_p <= a`, `||B||_p <= b`.

Step 1: `phi(c) = inf_{(u,v) in R_S} (a^2 u + b^2 v)`. Put `P = AA*`, `Q = BB*`, so `||P||_q <= a^2`, `||Q||_q <= b^2`. For given P, Q the best cross term is `2 ||P^{1/2} S_12 Q^{1/2}||_1`, attained with `A = P^{1/2}`, `B = Q^{1/2} W`, W unitary. It equals `inf_{Z>0} ( tr PZ + tr Q S_12* Z^{-1} S_12 )` (upper bound by Cauchy-Schwarz and AM-GM; approached by setting `Z_eps = P_eps^{-1/2}(|M_eps*| + eps I) P_eps^{-1/2}` with `P_eps = P + eps I`, `Q_eps = Q + eps I`, `M_eps = P_eps^{1/2} S_12 Q_eps^{1/2}` as `eps -> 0+`). The resulting function of `((P,Q), Z)` is linear in `(P,Q)` on a compact convex set and convex in Z, so (I5) gives

    phi(c) = inf_{Z>0} ( a^2 ||S_11 + Z||_r + b^2 ||S_22 + S_12* Z^{-1} S_12||_r ).

By Schur complements, `D_1 (+) D_2 >= S` with `D_1 > S_11` holds exactly when `D_1 = S_11 + Z`, `Z > 0`, and `D_2 >= S_22 + S_12* Z^{-1} S_12`. The PSD ordering makes the norms monotone, and `D_1` replaced by `D_1 + eps I` covers the boundary, so the infimum equals `inf_{(u,v) in R_S} (a^2 u + b^2 v)`. `R_S` is closed, convex and upward closed.

Step 2: there is Y in the compact convex set `K = { Y PSD, Y_12 >= 0, ||Y||_r <= 1 }` with `c^T Y c >= phi(c)` for all c in the unit quarter circle Q. If not, (I5) applied to `(Y, nu) -> int (c^T Y c - phi(c)) dnu` on K times the probability measures on Q (weak* compact; the integrand is continuous) gives a measure nu, which by weak* density may be taken finitely supported with weights `nu_j` at `c_j`, such that `max_{Y in K} sum nu_j c_j^T Y c_j < sum nu_j phi(c_j)`. With `M = sum nu_j c_j c_j^T`, the left side is `||M||_q`, attained at a multiple of `M^{q-1}`, whose off-diagonal entry is nonnegative by Lemma 1.2 because `M_12 >= 0` and `q > 1`. Let `T_j` be `sqrt(nu_j)` times a maximizer for `phi(c_j)`. Then

    ||M||_q < sum_j tr T_j* S T_j <= ||S||_r ||TT*||_q = ||T||_p^2,

while `C_p(T) <= [sqrt(nu_j) c_j]` entrywise and Lemma 1.2 (monotonicity of the p-norm on nonnegative two-row matrices for `p >= 2`) give `||C_p(T)||_p^2 <= ||M||_q`. This contradicts 1.

Step 3: let `diag(u,v) >= Y` and suppose `(u,v)` is not in `R_S`. Separation gives `(x,y) >= 0` (nonnegative because `R_S` is upward closed) with `xu + yv < inf_{R_S} (xu' + yv') = phi(sqrt x, sqrt y) <= (sqrt x, sqrt y) Y (sqrt x, sqrt y)^T <= xu + yv`, a contradiction. QED

**Corollary 6.1 (known range).** If `1 < r <= 2`, that is `p >= 4`, the matrix `Y = C_r(S)` works. Indeed `||C_r(S)||_r <= ||S||_r` is King's theorem (quant-ph/0302069, Theorem 1(a)). If `S_12 = 0`, `D_1 = S_11`, `D_2 = S_22` immediately gives `diag(u, v) >= Y => (u, v) in R_S`; if `S_12 != 0`, `D_1 = S_11 + x |S_12*| / ||S_12||_r`, `D_2 = S_22 + ||S_12||_r |S_12| / x` (`x > 0`) give all the required points. This recovers (I4). For `r > 2` King's inequality reverses and `Y` has to be chosen differently. That is exactly the open range `2 < p < 4`.

## 7. Ruled-out routes (not theorems)

1. **The same decoupling does not settle `1 < p <= 4/3`.** For `p < 2` one has `||T||_p^2 = min_S tr T* S^{-1} T`, and block-diagonal majorants give only a lower bound by the minimum of `||C'||_p` over `C' >= C` entrywise. This can be strictly smaller than `||C||_p`: at `p = 1`, `C = [[1,1],[0,1]]` has `||C||_1 = sqrt 5` while `C' = [[1,1],[1,1]]` has `||C'||_1 = 2`. This is Audenaert's negative-entry obstruction in primal form, and it is why Theorem D(c) carries a hypothesis.
2. **Fixed diagonal in Theorem F.** Requiring `Y_11 = ||S_11||_r`, `Y_22 = ||S_22||_r` appears to fail for `r > 2`: numerically the least admissible `Y_12` can push `||Y||_r` several percent above `||S||_r`. The diagonal has to be enlarged.
3. **Joint spectral measure substitution.** Write `S = KK*`, `K = [K_1;K_2]`, `X = K_1*K_1`, `V = K_2*K_2`, and replace `(X,V)` by the commuting pair given by Heinavaara's tracial joint spectral measure. In floating point tests with 2 x 2 real X, V and integer `1 <= r <= 7`, the commuting value of `phi` was below the noncommuting one, which is the wrong direction for reducing Theorem F to diagonal blocks.
4. **Counterexample search.** L-BFGS on the log ratio with exact gradients, real and complex blocks of size 2 and 3, N from 2 to 4, about 210 to 375 starts for each p in {1.2, 4/3, 1.6, 1.9, 2.2, 8/3, 3, 3.6}: the least log slack was zero to rounding (about -1e-15). This is evidence, not proof.

## 8. What remains open

- Constant 1 for two rows and N in {2, 3} on `4/3 < p < 2` and `2 < p < 4`, and on `1 < p <= 4/3` when U has a negative entry.
- Inequality (5.1) for two rows. By Remark 2.2 it suffices to treat N <= 3.
- Statement 2 of Theorem F for `r > 2`.

## References

1. K. M. R. Audenaert, arXiv:math/0702186v2, Linear Algebra Appl. 428 (2008).
2. C. King, arXiv:quant-ph/0302069v2, Comm. Math. Phys. 242 (2003).
3. T. Zhang, arXiv:2410.21961v4, Corollary 1.16.
4. O. Heinavaara, arXiv:2310.03227.
5. OpenProblemsInNLA, MI-01 README, status check dated 2026-09-10.
