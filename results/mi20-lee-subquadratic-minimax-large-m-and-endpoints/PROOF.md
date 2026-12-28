# MI-20: exact limiting behavior of the subquadratic Lee constants

Notation: for m >= 2 and 1 < p < 2, C_p(m) is the supremum over all n and all nonzero tuples in M_n(C) of

    || A_1 + ... + A_m ||_p / || |A_1| + ... + |A_m| ||_p.

Throughout: e = p - 1, q = p/(2-p), u = 1 - 1/p = e/(1+e), p' = p/(p-1) = 1/u. Useful identities:
1/p = 1/2 + 1/(2q), 1/q = 1 - 2u, 1 + 1/q = 2/p. All logarithms are natural.

## 0. Results and scope

**Status.** The full function C_p(m) for fixed p in (1,2) and fixed m is NOT determined here. What is determined is
its exact leading behavior in each of the three limits (m to infinity, p to 1+, p to 2-), together with
an exact minimax formula and explicit upper bounds.

* **Theorem A (exact minimax).** For fixed positive semidefinite X_1..X_m, not all zero,

      max over unitary U_k of || sum U_k X_k ||_p^2 = inf over V_k > 0 of || sum V_k ||_q * sum Tr X_k^2 V_k^{-1}.

  So C_p(m)^2 is the supremum over (X_k) of the right side divided by || sum X_k ||_p^2. In particular
  || sum A_k ||_p^2 <= || sum V_k ||_q * sum Tr |A_k|^2 V_k^{-1} for every choice of V_k > 0.

* **Theorem B (quadratic bound near p = 1).** With r = p(p-1)/(2-p) and 1 < p <= 31/25,

      C_p(m) <= exp( (1 + r/6) (sqrt(m) - 1) (p-1)^2 / (2-p) ),

  and for 1 < p <= 6/5 also C_p(m) <= exp( (5/8) (p-1)^2 [ m^r (log m + 3)^2 + 1 ] ).
  *Corollary (all p, all m).* With b = log((1+sqrt m)/2), for every m >= 2 and every 1 < p < 2,

      C_p(m) <= ((1+sqrt m)/2)^{1-1/p} * exp( - 2 b^2 u(1-2u) / (7 (log m + 3)^2) ).

  This is strictly below the three-lines bound everywhere.

* **Theorem C (sharp large-m constant).** For every m >= 2, 1 < p < 2:

      2^{-1/p} (m-1)^{(p-1)/(2p)} <= C_p(m),
      C_p(m)^p <= (1/2) m^{(p-1)/2} [ 1 + 2(1+p) m^{-(p-1)^2/(2(2p-1))} ].

  Hence lim_{m to infinity} C_p(m) / m^{(p-1)/(2p)} = 2^{-1/p}. Rank-one summands are asymptotically optimal.

* **Theorem D (left derivative at p = 2).** For every m >= 2,

      d/dp log C_p(m) at p = 2-  =  (1/4) log(2 sqrt m (1 + sqrt m)) - ((1+sqrt m)/(4 sqrt m)) log(1+sqrt m).

* **Theorem E (exact second-order law at p = 1).** Define

      kappa(m) = sup (1/8) sum_k F(X_k, log rho),   rho = X_1 + ... + X_m,  X_k >= 0,  Tr rho = 1,

  over all finite matrix orders. Here F(X,S) = 2 sum_{ij} (x_i-x_j)^2/(x_i+x_j) |S_ij|^2 (in an eigenbasis of X, with 0/0 = 0)
  is the quantum Fisher information. Then

      lim_{p to 1+} (C_p(m) - 1)/(p-1)^2 = kappa(m).

  In particular the first-order slope at p = 1 is zero. Moreover
  (1/2) max_{x>1} (m-1) x log^2 x/(x+m-1)^2 <= kappa(m) <= min( sqrt m - 1, (log m)^2/8 + (log m)/exp(1) + 4/exp(2) ),
  so kappa(m) = (1+o(1)) (log m)^2 / 8 as m to infinity. Exact certificates give kappa(2) > 0.22588 and
  kappa(3) > 0.3824, whereas rank-one summands only reach values below 0.2200 and 0.3815.

**Prior work, and what is not claimed as new.**
(a) c_1 = 1; C_2(m)^2 = (1+sqrt m)/2 (Lin-Zhang, Tang-Zhang, T. Zhang). Subsection 5.1 contains a short proof.
(b) The Zenodo preprint 24237738 (Nov 15, 2026, "Evidence Press candidate") proves: the exact constant when m >= n;
the rank-one constant D_{p,m} (the maximum of F_{p,m} below); log-convexity in 1/p; the three-lines bound
((1+sqrt m)/2)^{1-1/p}. These already give the exponent alpha(p) = (p-1)/(2p), and confine the limit in Theorem C
to [2^{-1/p}, 2^{-(p-1)/p}]. The value of that limit is item 2 of its open-problem list; Theorem C answers it.
(c) Non-attainment in finite dimension and strict growth in n for every 1 < p < 2 are known (Diaz, Zenodo 24591861,
Nov 27, 2026; Zenodo 24732498, Dec 1, 2026). They are not reproved here.
(d) Holden's C_{4/3}(2) <= (861/800)^{1/4} is much better than Theorem B at p = 4/3, m = 2. Combined with convexity (Lemma 1.1)
it beats Theorem B for m = 2 until p is close to 1 (at p = 1.1 Theorem B is better).
A bounded search on Dec 28, 2026 (arXiv, Zenodo, GitHub, the MI-20 catalog page) found no earlier version of Theorems
C, D, E or the bounds of Theorem B. That is not a guarantee of novelty. This text has not been peer reviewed.

**Open here.** The value of C_p(m) at any single interior p; a closed form for kappa(m) (for m = 2 only
0.22588 < kappa(2) <= sqrt 2 - 1 is proved; numerical optima increase slowly with matrix order, 0.2226 at order 3,
0.2255 at order 4, 0.2258 at order 6, 0.2259 at order 8); rates in Theorems D and E.

## 1. Preliminaries

Standard facts used, for positive semidefinite (psd) matrices; negative or complex powers are taken on supports.

* (F1) Operator monotonicity: 0 <= X <= Z and 0 <= s <= 1 give X^s <= Z^s; hence || Z^{-s/2} X^{s/2} || <= 1 and
  X^{s/2} Z^{-s} X^{s/2} <= supp X whenever supp X <= supp Z.
* (F2) Araki-Lieb-Thirring (ALT): Tr (K^{1/2} L K^{1/2})^t <= Tr K^{t/2} L^t K^{t/2} for t >= 1.
* (F3) For 0 < s <= 1: Tr (K+L)^s <= Tr K^s + Tr L^s (Rotfel'd).
* (F4) Pinching: for psd T on a direct sum of m blocks with block-diagonal part E(T), T <= m E(T). Also
  Tr E(T)^s <= Tr T^s for s >= 1. The same holds for the pinching by a projection and its complement.
* (F5) Tr X^{1-a} Z^a <= (Tr X)^{1-a} (Tr Z)^a for 0 <= a <= 1.

**Block notation.** Let A_k = U_k X_k with U_k unitary and X_k = |A_k|. Put W = column [X_k^{1/2}] and N = row [U_k X_k^{1/2}]. Then

    sum A_k = N W,   W*W = Z := sum X_k,   Zh := W W* (blocks X_j^{1/2} X_k^{1/2}),   D := diag(X_1,...,X_m).

Zh and Z have the same nonzero spectrum; E(Zh) = D; E(N*N) = D since U_k is unitary. By (F4), Zh <= mD and N*N <= mD.
With M = sum A_k we have M M* = N Zh N*, so ||M||_p^p = Tr (N Zh N*)^{p/2}.

**Lemma 1.1 (convexity for a fixed frame).** Let rho > 0 with Tr rho = 1, let P_k >= 0 with sum P_k = 1, and set

    f_{rho,P}(u) = log max_{U_k unitary} || sum_k U_k rho^{(1-u)/2} P_k rho^{(1-u)/2} ||_{1/(1-u)},   0 <= u <= 1/2.

Then f_{rho,P} is convex and nonnegative, with value 0 at u = 0. Moreover f(u) := log C_p(m), p = 1/(1-u), is the supremum of
f_{rho,P}(u) over all orders and all (rho,P). Hence f is convex, nondecreasing, f(0) = 0.

*Proof.* Given a tuple (X_k) with invertible sum Z and Tr Z^p = 1, put rho = Z^p and P_k = Z^{-1/2} X_k Z^{-1/2}. Then
X_k = rho^{(1-u)/2} P_k rho^{(1-u)/2} and ||Z||_p = 1. This is a bijection. (If Z is singular, let J be the
inclusion of supp Z. Then sum U_k X_k = R Y with R an isometry defined on supp Z and Y = sum (R* U_k J)(J* X_k), so Y has the same nonzero singular values and
is a sum of the same form on supp Z with contractions R* U_k J in place of unitaries. Contractions are averages of unitaries and the norm is convex, so the maximum over
unitaries on supp Z is at least as large.)
So f = sup f_{rho,P}. Taking U_k = 1 shows f_{rho,P} >= 0. For u = 0 the triangle inequality gives <= 0.
For convexity let u(w) = (1-w)u_0 + w u_1 on 0 <= Re w <= 1. By duality there are U_k, a unitary V, and s >= 0 with Tr s = 1 such that
exp f_{rho,P}(u(t)) = |G(t)|, where G(w) = sum_k Tr V s^{u(w)} U_k rho^{(1-u(w))/2} P_k rho^{(1-u(w))/2}; indeed ||V s^u||_{1/u} = 1.
(At u = 0 the factor s^0 is a projection of norm at most 1.) G is bounded and holomorphic. On Re w = j the imaginary part of u(w) only
inserts unitaries rho^{i tau}, which commute with rho and are absorbed into U_k and V.
So |G| <= exp f_{rho,P}(u_j) there. The three-lines theorem finishes the proof. f is nondecreasing because it is convex and nonnegative with f(0) = 0. QED

## 2. Theorem A

*Upper bound.* sum U_k X_k = sum (U_k X_k V_k^{-1/2})(V_k^{1/2}). By Hoelder with 1/p = 1/2 + 1/(2q),
|| sum U_k X_k ||_p^2 <= || row[U_k X_k V_k^{-1/2}] ||_2^2 * || col[V_k^{1/2}] ||_{2q}^2 = (sum Tr X_k^2 V_k^{-1}) || sum V_k ||_q.

*Equality.* Let K = {T >= 0 : ||T||_{p'/2} <= 1}, compact and convex because p'/2 > 1; the conjugate exponent of p'/2 is q. By duality
(write the dual element as V R, R = T^{1/2}),
max_U || sum U_k X_k ||_p = max_{T in K} sum_k || T^{1/2} X_k ||_1.
For fixed T, inf_{V>0} (1/2)(Tr T V + Tr X^2 V^{-1}) = || T^{1/2} X ||_1. The inequality >= is Cauchy-Schwarz. For the infimum, replace T, X^2 by
T_d = T + d, Y_d = X^2 + d and take V = T_d^{-1/2} (T_d^{1/2} Y_d T_d^{1/2})^{1/2} T_d^{-1/2}. The value is at most Tr (T_d^{1/2} Y_d T_d^{1/2})^{1/2}, which tends to ||T^{1/2}X||_1.
The function (1/2) sum_k (Tr T V_k + Tr X_k^2 V_k^{-1}) is linear in T and convex in V, so Sion's theorem gives
max_U || sum U_k X_k ||_p = inf_V (1/2)( || sum V_k ||_q + sum Tr X_k^2 V_k^{-1} ). Scaling V by a positive number turns the right side into inf_V of the
geometric mean. QED

The choice V_k = X_k gives (Tr Z)(||Z||_q), the bound of preprint 24237738. The choice V_k = X_k^{2-p} (a limit of positive definite choices) gives

    (2.1)   || sum A_k ||_p^2 <= ( sum Tr |A_k|^p ) * || sum |A_k|^{2-p} ||_{p/(2-p)}.

## 3. Theorem B

Normalize Tr Z^p = 1 and let r = e q = p(p-1)/(2-p); assume r <= 1. Define g(a) = sum_k Tr X_k^{1-a} Z^{e+a}.

**Lemma 3.1.** ||M||_p^2 <= g(-e) g(r)^{1/q}.
*Proof.* sum Tr X_k^p = g(-e). The matrix sum X_k^{1-e} = W* D^{-e} W has the nonzero spectrum of D^{-e/2} Zh D^{-e/2}. By ALT, and by
Zh^q = W Z^{q-1} W*, Tr (sum X_k^{1-e})^q <= Tr D^{-eq/2} Zh^q D^{-eq/2} = sum Tr X_k^{1-r} Z^{q-1} = g(r), because q - 1 = e + r. Use (2.1). QED

Let x_{k,j}, z_i be the eigenvalues of X_k and Z, and c_{k,ij} the squared overlaps of their eigenvectors. Give the point log(z_i/x_{k,j}) the weight
c_{k,ij} x_{k,j} z_i^e (for x_{k,j} > 0). The total mass is g(0) = sum Tr X_k Z^e = Tr Z^p = 1. So this is a probability law, for a random variable xi, and g(a) = E exp(a xi). Moreover

    (3.1)  E exp(xi) = g(1) = sum Tr supp(X_k) Z^p <= m,
           E exp(-xi) = g(-1) = sum Tr X_k^2 Z^{e-1} <= sum Tr X_k^{1+e} <= sum Tr X_k Z^e = 1,

using (F1) twice. The two factors in Lemma 3.1 enter with -e and r/q = e, so for every real c

    2 log ||M||_p <= log E exp(-e(xi-c)) + (1/q) log E exp(r(xi-c)) <= E h(xi - c),   h(y) = exp(-ey) - 1 + (exp(ry) - 1)/q.

**First bound.** Expanding, h(y) = sum_{j>=2} (y^j/j!) ((-e)^j + r^j/q). Since r = eq and q >= 1, |(-e)^j + r^j/q| <= e^2 (1+q) r^{j-2}. For odd j use
|y|^j <= (|y|^{j-1} + |y|^{j+1})/2. The coefficient of y^{2j}/(2j)! is then at most e^2(1+q) times 1 + r/6 for j = 1, and at most
r^{2j-2} + j r^{2j-3} + r^{2j-1}/(2(2j+1)) <= 1 for j >= 2 and r <= 2/5. So h(y) <= (1 + r/6) e^2 (1+q)(cosh y - 1). By (3.1),
E(cosh(xi-c) - 1) <= (m exp(-c) + exp(c))/2 - 1 = sqrt m - 1 for exp(c) = sqrt m. As (1+q)/2 = 1/(1-e) = 1/(2-p), this is the first bound.
For p <= 31/25 one has r < 2/5.

**Second bound.** Let e <= 1/5, so q <= 3/2 and r <= 3/10. Take c = 0. Taylor's formula with remainder gives h(y) <= (e^2 y^2/2)(1+q) exp(ry) for y >= 0 and
h(y) <= (e^2 y^2/2)(1+q) exp(e|y|) for y <= 0. Put l = log m, L = l + 3. From y <= L exp(y/L - 1) and Jensen (r + 2/L <= 1),
E[xi^2 exp(r xi); xi >= 0] <= L^2 exp(-2) m^{r+2/L} <= L^2 m^r. From y^2 exp(-(1-e)y) <= 4/(exp(2)(1-e)^2) < 1,
E[xi^2 exp(e|xi|); xi <= 0] < E exp(-xi) <= 1. Hence 2 log||M||_p <= (5/4) e^2 (m^r L^2 + 1). QED

**Corollary.** Let b = 2 f(1/2) = log((1+sqrt m)/2) <= l/2 and e_0 = b/(5L^2) <= l/(10 L^2) <= 1/120, u_0 = e_0/(1+e_0). At p = 1 + e_0, r l <= (3/2) e_0 l <= 0.15 and L^2 > 13, so
f(u_0) <= (5/8)(exp(0.15) + 1/13) L^2 e_0^2 and

    d_0 := b u_0 - f(u_0) >= (b^2/(5L^2)) [ 120/121 - (1/8)(exp(0.15)+1/13) ] >= b^2/(7L^2).

By convexity f(u) <= bu - d_0 u/u_0 on [0,u_0] and f(u) <= bu - d_0 (1-2u)/(1-2u_0) on [u_0,1/2]. In both cases the subtracted term is at least
d_0 * 2u(1-2u) (as u_0 < 1/2). QED

## 4. Theorem C

**Lower bound.** For x >= 1 let F_{p,m}(x) = (x+m-1)^{1/2} (x^q+m-1)^{1/(2q)} (x^p+m-1)^{-1/p}. This value is attained by rank-one tuples: let G and Lg be the m x m
matrices with unit diagonal and constant off-diagonal entries (x-1)/(x+m-1) and (x^q-1)/(x^q+m-1). They are Gram matrices of unit vectors v_k and w_k. For A_k = w_k v_k*,
sum |A_k| has nonzero spectrum that of G, namely m/(x+m-1) times (x,1,...,1), and the squared singular values of sum A_k are the eigenvalues of G Lg. Use p(q+1)/2 = q. (Pang's family; its optimization is in preprint 24237738.)
Take x = (m-1)^{1/p}: x^p + m - 1 = 2(m-1), x + m - 1 >= m-1, (x^q+m-1)^{1/(2q)} >= x^{1/2}. So F >= 2^{-1/p} (m-1)^{1/2 + 1/(2p) - 1/p}, as claimed.

**Upper bound.** Normalize ||Z||_p = ||Zh||_p = 1; put delta = ||D||_p, so delta <= 1. Let c > 0 and Z_+ = positive part of Zh - cD.

*Step 1 (splitting).* Zh <= cD + Z_+, so by monotonicity and (F3) with exponent p/2 <= 1,

    ||M||_p^p = Tr (N Zh N*)^{p/2} <= c^{p/2} Tr (N D N*)^{p/2} + Tr (N Z_+ N*)^{p/2}.

N D N* = sum U_k X_k^2 U_k*, so by (F3) the first trace is <= sum Tr X_k^p = delta^p. The second trace is ||N Z_+^{1/2}||_p^p <= (Tr (N*N)^p)^{1/2} (Tr Z_+^p)^{1/2} by
Hoelder. As N*N <= mD and 0 < e < 1, Tr (N*N)^p = Tr N*N (N*N)^e <= m^e Tr N*N D^e = m^e Tr D^p. Therefore

    (4.1)  ||M||_p^p <= c^{p/2} delta^p + m^{e/2} delta^{p/2} ||Z_+||_p^{p/2}.

*Step 2 (the two factors compete).* Let Pi be the spectral projection of Zh - cD on (0, infinity), Pi' = 1 - Pi, w = ||Pi Zh Pi||_p, w' = ||Pi' Zh Pi'||_p. By (F4), w^p + w'^p <= 1.
Also Z_+ = Pi(Zh - cD)Pi <= Pi Zh Pi, so ||Z_+||_p <= w; and Pi D Pi <= c^{-1} Pi Zh Pi. Since D^e is block diagonal, delta^p = Tr D D^e = Tr Zh D^e. Split Zh D^e with Pi and Pi' and apply
Cauchy-Schwarz to the cross terms:

    delta^p <= (sqrt a + sqrt a')^2,   a = Tr Pi Zh Pi D^e,   a' = Tr Pi' Zh Pi' D^e.

By Hoelder a' <= w' ||D^e||_{p'} = w' delta^e. By operator concavity of t^e, Pi D^e Pi <= (Pi D Pi)^e on the range of Pi, so a <= w ||Pi D Pi||_p^e <= c^{-e} w^p. Hence, by Young with exponents p and p/e,

    delta^{p/2} <= c^{-e/2} w^{p/2} + w'^{1/2} delta^{e/2} <= c^{-e/2} w^{p/2} + (1/p) w'^{p/2} + (e/p) delta^{p/2}.

Since 1 - e/p = 1/p, delta^{p/2} <= p c^{-e/2} w^{p/2} + w'^{p/2}. Multiply by w^{p/2} and use w^{p/2} w'^{p/2} <= 1/2:

    (4.2)  delta^{p/2} ||Z_+||_p^{p/2} <= 1/2 + p c^{-e/2}.

*Step 3.* (4.1) and (4.2) give, for every c > 0, C_p(m)^p <= c^{p/2} + m^{e/2} (1/2 + p c^{-e/2}). With c = m^{e/(2p-1)} both error terms are multiples of m^{(e/2) p/(2p-1)}, and
e/2 - (e/2)p/(2p-1) = e^2/(2(2p-1)). This is the stated bound. QED

The convergence is slow for p near 1, and the explicit upper bound improves on interpolation only for very large m (see the table printed by verify.py).
The limit itself, 2^{-1/p}, is exact for every fixed p in (1,2).

## 5. Theorem D

Write G(u) = log F_{p,m}( (1+sqrt m)^{2/p} ), p = 1/(1-u), for u < 1/2, and G(1/2) = lim = (1/2) log((1+sqrt m)/2). By the lower bound in Section 4, f(u) >= G(u); and
f(1/2) = G(1/2). We compute G'(1/2-), then prove that the left derivative s of f at 1/2 equals it. Since dp/du = p^2 = 4 at p = 2, derivatives in p and in u differ by the factor 4.

**Derivative of G.** With x = x(p) = (1+sqrt m)^{2/p}, log F = (1/2)log(x+m-1) + (1/2)log x + (1/(2q)) log(1+(m-1)x^{-q}) - (1/p) log(x^p+m-1). As p to 2-, q to infinity and the third term and its
derivative tend to 0 faster than any power of 1/q. At p = 2, x_2 = 1 + sqrt m is a critical point of (1/2)log x + (1/2)log(x+m-1) - (1/2)log(x^2+m-1). So only the explicit p-derivative remains:
(1/4) log(x_2^2+m-1) - (1/2) x_2^2 log x_2/(x_2^2+m-1). Since x_2^2 + m - 1 = 2 sqrt m (1+sqrt m), this is the formula in Theorem D.

**One inequality.** (f(1/2)-f(u))/(1/2-u) <= (G(1/2)-G(u))/(1/2-u), so s <= G'(1/2-).

**Other inequality.** Choose u_j increasing to 1/2 and (rho_j,P_j) with f_j := f_{rho_j,P_j} satisfying f_j(u_j) >= f(u_j) - (1/2-u_j)^2. By Lemma 1.1 each f_j is convex and nondecreasing and f_j <= f, so
f_j(1/2) >= f_j(u_j), hence f_j(1/2) to f(1/2). For fixed u < 1/2 and large j, convexity gives

    (f_j(1/2)-f_j(u))/(1/2-u) <= (f_j(1/2)-f_j(u_j))/(1/2-u_j) <= (f(1/2)-f(u_j))/(1/2-u_j) + (1/2-u_j)  to  s.

It therefore suffices to prove

    (5.1)  limsup_j f_j(u) <= G(u) for each fixed u in (0,1/2),

because then (f(1/2)-G(u))/(1/2-u) <= s for all u < 1/2, i.e. G'(1/2-) <= s.

### 5.1 The case p = 2 and its equality structure

Let S = N*N. As E(S) = E(Zh) = D, ||M||_2^2 = Tr S Zh = Tr D^2 + Tr (S-D)(Zh-D). From S <= mD, Tr S^2 <= m Tr S D = m Tr D^2, so ||S-D||_2^2 <= (m-1)||D||_2^2. With d = ||D||_2, o = ||Zh-D||_2 and
d^2 + o^2 = ||Zh||_2^2 = 1, ||M||_2^2 <= d^2 + sqrt(m-1) d o <= (1+sqrt m)/2. Equality forces o/d = t with t^2 = (sqrt m - 1)/(sqrt m + 1), S - D = lam (Zh - D) with
lam = sqrt(m-1)/t = 1 + sqrt m, and Tr S(mD-S) = 0. As S >= 0 and mD - S >= 0, the last equation gives (mD-S)S = 0. Let Q be the support projection of S. Then mDQ = S = S* = mQD. So Q commutes with D, S = mDQ, and
D = E(S) = mD E(Q), i.e. E(Q) = 1/m on supp D. Let E_D be the support projection of D (Q <= E_D). Then

    (5.2)  Zh = D + (S-D)/lam = D( al Q + be (E_D - Q) ),  al = sqrt m,  be = sqrt m/(1+sqrt m),  al/be = 1+sqrt m.

### 5.2 Ultraproduct argument for (5.1)

Fix a free ultrafilter along a subsequence realizing the limsup in (5.1). By Raynaud (On ultrapowers of non-commutative L_p spaces, J. Operator Theory 48 (2002), 41-68; the argument covers ultraproducts), there is one von Neumann algebra
B such that for all 0 < s < infinity the ultraproduct of the Schatten classes S_s(M_{n_j}) is the Haagerup space L_s(B), compatibly with products, adjoints, positive powers and the trace functional tr, and bounded sequences in M_{n_j} define elements of B.
Let rho in L_1(B) be the class of (rho_j), so tr rho = 1, and P_k in B the class of (P_{k,j}).

*Structure at p = 2.* Let U_k be the class of optimal unitaries for f_j(1/2). With T_k = rho^{1/4} P_k rho^{1/4} in L_2(B), || sum U_k T_k ||_2 = lim exp f_j(1/2) = C_2(m) and || sum T_k ||_2 = ||rho^{1/2}||_2 = 1.
The argument of 5.1 uses only positivity, Hoelder and the pinching inequality, so it holds in L_s(M_m(B)). Hence (5.2) holds for Zh = W W*, W = col[T_k^{1/2}], D = diag(T_k), with a projection Q in M_m(B) commuting with D, E(Q) = 1/m on supp D.
Since W*W = rho^{1/2}, W = v rho^{1/4} with v = col[v_k], v*v = supp rho, and v_k* v_k = supp(rho) P_k supp(rho). For every p, Zh^{1/p} = v rho^{1/(2p)} v*.

*Evaluation at fixed p < 2.* Let U_k now be the class of optimal unitaries for f_j(u). Then lim exp f_j(u) = ||M_p||_p with M_p = sum U_k rho^{1/(2p)} v_k* v_k rho^{1/(2p)}. By (5.2) and commutation, with a = al^{2/p}, b = be^{2/p},
Zh^{2/p} = D^{2/p}(aQ + b(E_D-Q)), and

    v rho^{1/(2p)} = Zh^{1/p} v = D^{e/p} J,   J = D^{1/q} (a^{1/2} Q + b^{1/2}(E_D-Q)) v,

since 1/p = e/p + 1/q. As D is block diagonal, v_k rho^{1/(2p)} = T_k^{e/p} J_k. So M_p = sum (U_k rho^{1/(2p)} v_k* T_k^{e/p}) J_k and Hoelder (1/p = 1/2 + 1/(2q)) gives

    ||M_p||_p^2 <= tr( D^{2e/p} Zh^{2/p} ) * ||J||_{2q}^2 <= tr( D^2 (aQ+b(E_D-Q)) ) * [ tr( D^2 (a^q Q + b^q (E_D-Q)) ) ]^{1/q}.

Now tr D^2 Q = tr D^2 E(Q) = (1/m) tr D^2. Put tau = tr D^2/m. The normalization 1 = tr rho = tr Zh^2 reads tau (al^2 + (m-1) be^2) = 1. As 1 + 1/q = 2/p,

    ||M_p||_p^2 <= (a+(m-1)b)(a^q+(m-1)b^q)^{1/q} / (al^2+(m-1)be^2)^{2/p} = F_{p,m}( (al/be)^{2/p} )^2 = exp(2G(u)),

by homogeneity. This is (5.1). QED

Remark. Qiu's theorem for p >= 2 gives the right derivative of log C_p(m) at p = 2. It is the same number, since D_{p,m} and the Tang-Zhang constant differ near p = 2 only by the exponentially small third term. So p -> C_p(m) is differentiable at p = 2.

## 6. Theorem E

A tuple in the frame form of Lemma 1.1 is written here through X_k := rho^{1/2} P_k rho^{1/2}, so X_k >= 0, sum X_k = rho > 0, Tr rho = 1. The corresponding tuple at exponent p is T_k = rho^{-u/2} X_k rho^{-u/2}, with sum rho^{1/p} of unit p-norm.
Let S = log rho and l_k = log X_k on supp X_k. Put

    kappa(X) = (1/4) sum_k sum_{ij} (x_i-x_j)^2/(x_i+x_j) |S_ij|^2

(eigenbasis and eigenvalues x_i of X_k). It is continuous in (X_k) while rho > 0, so in the supremum defining kappa(m) one may assume all X_k > 0.

### 6.1 Lower bound: liminf (C_p(m)-1)/(p-1)^2 >= kappa(X) for every fixed X with all X_k > 0

Since ||rho^u||_{p'} = 1, duality gives exp f(u) >= sum_k || rho^u T_k ||_1 = sum_k || rho^{u/2} X_k rho^{-u/2} ||_1. For X = X_k,

    rho^{u/2} X rho^{-u/2} = X + u K_1 + u^2 K_2 + O(u^3),   K_1 = [S,X]/2,   K_2 = [S,[S,X]]/8.

The matrix (X+uK_1+u^2K_2)*(X+uK_1+u^2K_2) equals X^2 + u H_1 + u^2 H_2 + O(u^3), H_1 = X K_1 - K_1 X, H_2 = K_1* K_1 + K_2 X + X K_2 (K_1 is anti-Hermitian, K_2 Hermitian). For X > 0,
Tr (X^2+H)^{1/2} = Tr X + (1/2)Tr X^{-1}H - (1/4) sum |H_ij|^2/(x_i x_j (x_i+x_j)) + O(|H|^3). Here Tr X^{-1}H_1 = 0 and Tr K_2 = 0, |(K_1)_ij|^2 = (x_i-x_j)^2|S_ij|^2/4, and (H_1)_ij = (x_i-x_j)(K_1)_ij.
So the u^2 coefficient is

    sum_ij |S_ij|^2 (x_i-x_j)^2 { (x_i+x_j)/(16 x_i x_j) - (x_i-x_j)^2/(16 x_i x_j (x_i+x_j)) } = sum_ij |S_ij|^2 (x_i-x_j)^2/(4(x_i+x_j)).

Summing over k gives f(u) >= log(1 + kappa(X)u^2 + O(u^3)), and u/(p-1) to 1.

### 6.2 Upper bound for one tuple, with uniform error

Let Delta_k be Hermitian on supp X_k with ||Delta_k|| <= c. Define for |Re u| < 1/4 (all powers on supports)

    Phi(u) = sum_k Tr rho^{-u} X_k^{(1+u)/2} exp(u Delta_k) X_k^{(1+u)/2},
    Y(u) = sum_k X_k^{(1-u)/2} exp(-u Delta_k) X_k^{(1-u)/2},   Psi(u) = Tr ( rho^{u/2-1/4} Y(u) rho^{u/2-1/4} )^2.

**Step 1.** For 0 < u < 1/4: || sum U_k T_k ||_p^2 <= Phi(u) * Phi(-u)^{1-4u} * Psi(u)^{2u}.
*Proof.* With K_k = X_k^{1/2} rho^{-u/2} we have T_k = K_k* K_k. Insert R_k = X_k^{-u/2} exp(-u Delta_k) X_k^{-u/2} (positive on supp X_k):
sum U_k T_k = sum (U_k K_k* R_k^{-1/2})(R_k^{1/2} K_k). Hoelder with 1/p = 1/2 + 1/(2q) bounds the square of the p-norm by
sum Tr K_k* R_k^{-1} K_k = Phi(u) times || sum K_k* R_k K_k ||_q = || rho^{-u/2} Y rho^{-u/2} ||_q. Put B = rho^{-(1-u)/2} Y rho^{-(1-u)/2}. As 1/(2q) = 1/2 - u, that matrix is
rho^{1/(2q)} B rho^{1/(2q)}. The function s -> log || rho^{s/2} B rho^{s/2} ||_{1/s} is convex on [1/2,1] (three lines). With 1/q = (1-4u)*1 + 4u*(1/2) this gives
|| rho^{1/(2q)} B rho^{1/(2q)} ||_q <= (Tr rho B)^{1-4u} || rho^{1/4} B rho^{1/4} ||_2^{4u} = Phi(-u)^{1-4u} Psi(u)^{2u}. QED

**Step 2 (uniform bounds).** Phi and Psi are holomorphic for |u| < 1/4, Phi(0) = Psi(0) = 1, and |Phi| <= m exp(c), |Psi| <= m exp(c), independently of the matrix order.
*Proof.* Let t = Re u; imaginary parts insert unitaries only. |Phi(u)| <= exp(c|u|) sum Tr X_k^{1+t} rho^{-t}. For t >= 0 each trace is <= Tr X_k by (F1). For t < 0, by (F5), it is <= (Tr X_k)^{1-|t|}, and the sum is <= m^{|t|}.
Next, |Psi(u)|^{1/2} <= exp(c|u|) sum_k || rho^{t/2-1/4} X_k^{(1-t)/2} ||_4^2. The square of || . ||_4^2 is Tr ( X_k^{(1-t)/2} rho^{t-1/2} X_k^{(1-t)/2} )^2; as 0 <= 1/2 - t <= 1, (F1) bounds the inner matrix by X_k^{1/2}, so this is <= Tr X_k.
Thus |Psi|^{1/2} <= exp(c|u|) sum (Tr X_k)^{1/2} <= exp(c|u|) sqrt m. QED

**Step 3.** For real |u| < 1/4, Phi(-u) = Tr rho^{1/2} ( rho^{u/2-1/4} Y rho^{u/2-1/4} ) <= Psi(u)^{1/2} by Cauchy-Schwarz. So Psi(u)/Phi(-u)^2 >= 1 with equality at the interior point u = 0: its derivative there vanishes. By Step 2 and Cauchy's estimates there are u_1 > 0, K
depending only on (m,c) such that for 0 < u < u_1: log(Psi(u)/Phi(-u)^2) <= K u^2 and |log Phi(u) + log Phi(-u) - v u^2| <= K u^4, with v = (log Phi)''(0) (the odd terms cancel). Combining with Step 1,

    (6.1)  2 log || sum U_k T_k ||_p <= log Phi(u) + log Phi(-u) + 2u log(Psi(u)/Phi(-u)^2) <= v u^2 + 3K u^3.

**Step 4 (the coefficient).** v = Phi''(0) - Phi'(0)^2 <= Phi''(0), and

    Phi''(0) = sum_k { Tr X_k S^2 - 2 Tr S X_k l_k + Tr X_k l_k^2 - 2 Tr N_k Delta_k + Tr X_k Delta_k^2 },   N_k = X_k^{1/2} (S - l_k) X_k^{1/2}.

Let Delta0_k be the solution of X_k Delta0 + Delta0 X_k = 2N_k on supp X_k, i.e. (Delta0)_ij = 2(N_k)_ij/(x_i+x_j). Completing the square,

    Phi''(0) = sum_k { Tr X_k S^2 - 2 Tr S X_k l_k + Tr X_k l_k^2 - Tr X_k Delta0_k^2 } + sum_k Tr X_k (Delta_k - Delta0_k)^2.

In the eigenbasis of X_k (sums include the kernel) the first bracket is
sum_ij |S_ij|^2 [ (x_i+x_j)/2 - 2 x_i x_j/(x_i+x_j) ] = sum_ij |S_ij|^2 (x_i-x_j)^2/(2(x_i+x_j)); the terms containing l_k cancel. So

    (6.2)  v <= 2 kappa(X) + sum_k Tr X_k (Delta_k - Delta0_k)^2.

### 6.3 The optimal Delta0 can be truncated uniformly

**Lemma 6.1.** sum_k Tr X_k Delta0_k^4 <= K_m := 8^4 sqrt m / (cos^2(pi/8) cos^2(3 pi/8)), for every order n.
*Proof.* Fix k, drop it, work on supp X. Let Lam be the compression of log rho to supp X, minus log X, and Xi = X^{1/8} Lam X^{1/8}. Then Xi = g'(0) for the holomorphic function g(s) = X^{1/8-s/2} rho^s X^{1/8-s/2}. For |s| <= 1/8, let t = Re s. If t >= 0,
||g(s)||_4^4 <= || X^{1/8-t/2} rho^{t/2} ||_8^8 = Tr ( X^{1/8-t/2} rho^t X^{1/8-t/2} )^4 <= Tr X^{1-4t} rho^{4t} <= (Tr X)^{1-4t} (ALT, F5). If t < 0, then X^{-t/2} rho^{t} X^{-t/2} <= 1 by (F1), so ||g(s)||_4^4 <= Tr X. As Tr X <= 1, in all cases
||g(s)||_4 <= (Tr X)^{1/8}, and Cauchy's estimate gives ||Xi||_4 <= 8 (Tr X)^{1/8}.

Entrywise, (Delta0)_ij = 2 sqrt(x_i x_j)/(x_i+x_j) Lam_ij = sech((l_i-l_j)/2) Lam_ij, l_i = log x_i. Hence

    (Delta0 X^{1/4})_ij = h_{1/8}(l_i-l_j) Xi_ij,   (X^{-1/4} Delta0 X^{1/2})_ij = h_{3/8}(l_i-l_j) Xi_ij,   h_th(y) = exp(-th y) sech(y/2).

For |th| < 1/2, h_th(y) = integral of H(s) exp(isy) ds with H(s) = sech(pi(s - i th)), and |cosh(pi(s-i th))|^2 = sinh^2(pi s) + cos^2(pi th) >= cos^2(pi th) cosh^2(pi s), so the integral of |H| is at most 1/cos(pi th).
A Schur multiplier exp(is(l_i-l_j)) is conjugation by a unitary, so multiplication by h_th has norm at most 1/cos(pi th) on S_4. Finally
Tr X Delta0^4 = ||Delta0^2 X^{1/2}||_2^2 <= ||Delta0 X^{1/4}||_4^2 ||X^{-1/4} Delta0 X^{1/2}||_4^2 <= ||Xi||_4^4/(cos^2(pi/8) cos^2(3pi/8)). Sum over k with ||Xi_k||_4^4 <= 8^4 (Tr X_k)^{1/2}. QED

Let Delta_k be the spectral truncation of Delta0_k: eigenvalues of modulus > c are replaced by 0. Then sum Tr X_k (Delta_k-Delta0_k)^2 <= c^{-2} sum Tr X_k Delta0_k^4 <= K_m/c^2. By (6.1), (6.2), for every c there are K, u_1 depending only on (m,c) with

    f(u) <= sup_X kappa(X) u^2 + (K_m/(2c^2)) u^2 + (3K/2) u^3,   0 < u < u_1.

Let u to 0, then c to infinity: limsup f(u)/u^2 <= kappa(m). With 6.1 (and finiteness from 6.4) the limit exists and equals kappa(m). As u/(p-1) to 1 and C_p(m) - 1 ~ f(u), Theorem E's limit formula is proved.
By definition of F, kappa(X) = (1/8) sum_k F(X_k, log rho).

### 6.4 Bounds and certificates for kappa(m)

*Upper bounds.* Taking Delta = 0 in (6.1), or directly: 2 kappa(X) = v - (...) <= v|_{Delta=0} = Var(xi), where xi is the variable of Section 3 at e = 0 (weights c_{k,ij} x_{k,j}, values log(rho_i/x_{k,j})). Indeed, adding the same scalar to all Delta_k multiplies Phi by an exponential, so does not
change v; choosing it so that Phi'(0) = 0 shows v = Phi''(0) >= 2 kappa(X). As in (3.1), E exp(xi) <= m and E exp(-xi) <= 1.
(i) y^2 <= 2cosh y - 2 with y = xi - (log m)/2 gives Var(xi) <= 2 sqrt m - 2, so kappa(m) <= sqrt m - 1.
(ii) With l = log m, Var(xi) <= E(xi-l/2)^2 <= l^2/4 + E[xi(xi-l); xi > l] + E[|xi|(|xi|+l); xi < 0]. From y^2 <= 4 exp(-2) exp(y), y <= exp(-1) exp(y) for y >= 0, E exp(xi-l) <= 1 and E exp(-xi) <= 1, each expectation is at most 4/exp(2) + l/exp(1).
So kappa(m) <= l^2/8 + l/exp(1) + 4/exp(2).

*Lower bound.* By Theorem C's family C_p(m) >= F_{p,m}(x) for each fixed x > 1. With the probability vector y = (x,1,...,1)/(x+m-1) and P(s) = log sum y_i^s, log F = P(q)/(2q) - P(p)/p. Expanding at p = 1 (q = 1+2e+2e^2+O(e^3), P(1+h) = h P' + h^2 P''/2 + O(h^3)) gives
log F = (e^2/2) P''(1) + O(e^3), and P''(1) is the variance of log y_i under y: (m-1) x log^2 x/(x+m-1)^2. Taking x = m-1 gives kappa(m) >= (1/8) log^2(m-1). With (ii), kappa(m) ~ (log m)^2/8.

*Certificates.* For real symmetric X_k and real antisymmetric matrices B_k, completing squares in the eigenbasis gives

    kappa(X) >= sum_k { (1/2) sum_ij (s_i-s_j)(X_k)_ij (B_k)_ij - (1/2) Tr X_k B_k^T B_k }   when rho = diag(exp s_i),

with equality at (B_k)_ij = [S,X_k]_ij/(x_i+x_j): the bracket is the sum over i,j of (1/2) [S,X]_ij B_ij - (1/4)(x_i+x_j) B_ij^2 in the eigenbasis of X_k. (kappa is homogeneous of degree 1 and [S, .] is unchanged by scaling rho, so one may divide by Tr rho.) verify.py contains rational
X_k with diagonal rational rho (order 8 for m = 2, order 4 for m = 3) and rational B_k. It checks positive definiteness exactly, evaluates the right side with interval logarithms, and bounds the rank-one value (1/2)max_x (m-1)x log^2 x/(x+m-1)^2 from above by interval branch and bound.
This value is exactly the rank-one contribution: for rank-one X_k = |a_k><a_k|, 2 kappa(X) = sum_k <a_k, S^2 a_k> - <a_k, S a_k>^2/<a_k,a_k> <= Var_y(log y), y = spec(rho) with at most m nonzero entries, and the maximum of this
variance over the simplex is attained at one large and m-1 equal entries: a maximizer has full support, because moving mass h into a zero entry raises the variance by h log^2 h (1+o(1)); stationarity says (log y_i)^2 + 2(1-M) log y_i is constant (M = mean of log y), so at most two values occur;
and two entries equal to the larger value a contradict the second-order condition, since moving mass between them has second variation (4/a)(log a + 1 - M) > 0 as log a >= M. QED

## 7. Verification

`python3 -IB verify.py` (standard library only, deterministic). Lines marked EXACT use rational or outward-rounded interval arithmetic: algebraic identities (on grids exceeding the degree), the constants in Theorem B, its corollary, the certificates for kappa(2), kappa(3), tables for Theorems C and D, and the
block factorization on random rational tuples. The line marked SANITY is a floating-point stress test of inequalities that are proved above on paper; it is not part of any proof. The analytic arguments (three lines, Raynaud's theorem, uniform Cauchy estimates) are not machine checked.
