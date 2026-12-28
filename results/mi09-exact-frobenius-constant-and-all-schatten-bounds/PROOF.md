# MI-09: the dimension-free Frobenius constant, and bounds for every Schatten exponent

Status: research note with a computer-assisted step (rigorous interval arithmetic, `verify.py`). AI-generated, not externally refereed. ASCII only.

## 0. Setting and results

For X in M_n(C) put S(X) = (|X| + |X*|)/2, and let c_p(m,n) be the least C with ||S(sum A_j)||_p <= C ||sum S(A_j)||_p for all A_1,...,A_m in M_n(C). (The problem statement writes ||sum A_j||_p on the left. In the catalogue entry and in Zhang's problem the left side is ||S(sum A_j)||_p; since ||S(T)||_p <= ||T||_p, with strict inequality possible for p > 1, the two differ. For p > 1 all the constants quoted in the statement, for example c_infty = sqrt 2 and c_2(m,3) = sqrt(3/(2 sqrt 2)), refer to the S version, which is the one treated here.) Write c_p(infty) = sup over m,n >= 2.

**Remark 0 (literal version).** With ||sum A_j||_p on the left the sharp constant is 2^{1-1/p} for all m, n >= 2 and 1 <= p <= infty. The matrix A_1 = E_12 (others zero) gives this ratio. Conversely, with P, Q, T as in Section 1, T = P^{1/2} K Q^{1/2} for a contraction K, so by Holder ||T||_p <= (||P||_p ||Q||_p)^{1/2}, and ||P||_p^p + ||Q||_p^p <= ||P+Q||_p^p for P, Q >= 0 gives ||T||_p <= 2^{-1/p} ||P+Q||_p = 2^{1-1/p} ||sum S(A_j)||_p (for p = infty use ||P||, ||Q|| <= ||P+Q||).

**Theorem A (exact dimension-free Frobenius constant).** For 1.0870251577 <= lam <= 1.0870251578 let Z_lam be the unique function [0,1] -> [0,0.095] with

    Z(xi) = max over 0 <= rho <= 1/lam of  rho^2 (1 - lam rho)^2 / D(xi rho^2),
    D(s) = lam - 2 s + lam s^2 - s^2 Z(s).                                   (1)

There is exactly one lam = lam* in this interval with Z_lam(1) = lam - 1, and for every m >= 2

    c_2(infty)^2 = sup_n c_2(m,n)^2 = lam*
      = 1.087025157750600980408103297244641849564746...,
    c_2(infty) = 1.04260498644050277744118739535322036849... .

Moreover lam* is the supremum of the squared ratio over weighted shifts with commuting (diagonal) margins, so the noncommutative problem has the same value as the scalar chain problem. The supremum is not attained: c_2(m,n) < sqrt(lam*) for all finite m, n. For every m >= 2 and n >= 8,

    1.0426049864353 < c_2(m,n) < 1.0426049864406.

This replaces the bracket [1.04260, 1.0475]. The value is characterised by (1); no elementary closed form is claimed, and none is excluded.

**Theorem B (all exponents).** Let 1 < p < infty, q = p/(p-1), x = 1/q = 1 - 1/p. Then for all m, n

    (i)  c_p(m,n) <= 2^{1/(2q)} = 2^{(p-1)/(2p)};
    (ii) c_p(m,n) <= inf over delta > 0 of cosh(delta/(2q)) coth(delta/2)^{1/q}
                  <= exp( x^2 [ log(1/x)^2 / 8 + 2p ] ).

Bound (i) is the geometric mean of 1 and Zhang's 2^{1-1/p}, and it is strictly below min(2^{1-1/p}, sqrt 2) for every 1 < p < infty.

**Theorem C (endpoint behaviour).**

    p -> 1+ :  (log 2)^2/4 <= liminf (c_p(infty) - 1)/(p-1)^2, and
               c_p(infty) - 1 <= (1/8 + o(1)) (p-1)^2 log(1/(p-1))^2.
    all p   :  2^{-3/(2p)} (1 + 2^{1-p})^{1/p} <= c_p(infty)/sqrt 2 <= 2^{-1/(2p)}.

So the first-order slope at p = 1 is exactly 0, the growth exponent there is exactly 2, and sqrt 2 - c_p(infty) is of exact order 1/p as p -> infty: the numbers p (1 - c_p/sqrt 2) have all limit points in [(log 2)/2, (3 log 2)/2]. The lower bound near p = 1 already holds for m = 2, n = 4.

**Not proved.** See Section 8. In particular the exact c_2(m,n) for finite n >= 4, and exact values for p different from 2 with n >= 3, remain open.

### Prior work used or compared
* T. Zhang, arXiv:2603.01046: problem, c_1 = 1, c_infty = sqrt 2 (n >= 3), bound min(2^{1-1/p}, sqrt 2).
* mgucs, github.com/mgucs/symmetric-modulus: the block cone reduction, the doubling trick, the vector certificate (Lemma 2 below), the path matrices of Section 3, the n = 6 example, c_2(m,3), upper bound sqrt(10)/3.
* Yi Yu, zenodo 24658455: n = 4 example, c_2(infty) < 419/400.
* D. Hernandez and Carptopus (n = 2 and the curve L_p); Carptopus also for the balanced block form.
* S. Petkov, arXiv-style preprint hexagonmath 2612.01739 (11 Dec 2026): upper bounds for p in [1.54073,2) and (2,3.6276], and at p = 3,4,5. This postdates part of the frontier in the task statement. His c_3 <= 1.227413 is better than 2^{1/3} = 1.25992 from (i). Our (i) is better at p = 4 (1.29684 against 1.320219) and p = 5 (1.31951 against 1.385484), and (i), (ii) cover all p, where no improvement on Zhang was available near p = 1 or for non-integer p > 3.63. The bounds are not comparable near p = 2.

A literature search on 28 Dec 2026 found nothing that determines c_2(infty) or gives Theorems B, C.

## 1. Reduction

Let T = sum A_j, P = sum |A_j*|, Q = sum |A_j|, so sum S(A_j) = (P+Q)/2. If A = U Sigma V* then [[|A*|, A],[A*, |A|]] = (U;V) Sigma (U*,V*) >= 0, hence

    [[P, T],[T*, Q]] >= 0.                                                  (2)

**Lemma 1 (doubling, mgucs).** Every block (2) of size n gives A_+, A_- in M_{2n} with sum T (+) T* and S(A_+) + S(A_-) = D (+) D, D = (P+Q)/2. So sup_n c_p(m,n) does not depend on m >= 2 and equals the supremum of || |T*| + |T| ||_p / ||P+Q||_p over blocks (2).

*Proof.* Write the block as (U;V)(U*,V*), and X = (U; +-V), Y = (V; +-U), A = X Y*/2. Since X*X = Y*Y, squaring gives |A*| = XX*/2, |A| = YY*/2. Off-diagonal blocks cancel in the sums. QED

**Spectral form for p = 2.** Let T be nonzero and factor (2) as P = XX*, Q = YY*, T = XY*. Let Pi be the projection onto ran Y* and X' = X Pi. Then T = X'Y*, P' := X'X'* <= P, ran P' = X(ran Y*) = ran T, and Q' := T* P'^+ T = Y (X'*(X'X'*)^+X') Y* <= Q. For 0 <= F <= G, ||F||_2 <= ||G||_2, so it suffices to bound with (P',Q').

On E = ran T let H = |T*| (invertible on E) and T = H W with W the polar partial isometry. Let f_i be an orthonormal eigenbasis of H^{-1/2} P' H^{-1/2} on E with eigenvalues e^{t_i}, and H^{1/2} f_i = sqrt(a_i) u_i with |u_i| = 1, a_i > 0. Put U_i = u_i u_i*, V_i = W* U_i W, rank one projections. Then

    |T*| = sum a_i U_i,  |T| = sum a_i V_i,
    P' = sum e^{t_i} a_i U_i,  Q' = W* H P'^{-1} H W = sum e^{-t_i} a_i V_i.

With g_ij = tr U_i U_j = tr V_i V_j >= 0 and k_ij = tr U_i V_j >= 0,

    (1/2)( lam ||P'+Q'||^2 - || |T*|+|T| ||^2 )
      = sum_{ij} a_i a_j [ (lam cosh(t_i+t_j) - 1) g_ij - (1 - lam e^{t_i-t_j}) k_ij ].   (3)

**Lemma 2 (vector certificate, mgucs).** Let f: R -> R^2, J = diag(1,-1), with for all real t,u

    (C1)  f(t).J f(u) >= 1 - lam e^{t+u},
    (C2)  ( f(t).f(u) + f(-t).f(-u) )/2 <= lam cosh(t+u) - 1.

Then (3) >= 0, hence c_2(m,n)^2 <= lam for all m,n.

*Proof.* Put X = sum a_i f(t_i) (x) U_i and Y = sum a_i J f(-t_i) (x) V_i, in R^2 tensor Hermitian matrices. By (C1) at (t_i,-t_j), sum a_i a_j (1 - lam e^{t_i-t_j}) k_ij <= <X,Y> <= (|X|^2+|Y|^2)/2, and by (C2) the last quantity is at most sum a_i a_j (lam cosh(t_i+t_j) - 1) g_ij. QED

**Lemma 3 (strictness).** If moreover the first component f_1 is positive and f(t).Jf(u) > 0 for all t,u, then (3) > 0 for every T nonzero.

*Proof.* If (3) = 0, then X = Y and equality holds in (C1) at (t_i,-t_j) whenever k_ij > 0. Equality forces 1 - lam e^{t_i-t_j} > 0, so t_i < t_j. Choose j with t_j minimal; then k_ij = 0 for all i. Pair the first components of X = Y with V_j: 0 = sum_i a_i f_1(t_i) k_ij = sum_i a_i f_1(-t_i) g_ij >= a_j f_1(-t_j) > 0, a contradiction. QED

For fixed m,n the set of tuples with ||sum S(A_j)||_2 = 1 is compact, so the maximum is attained and Lemma 3 gives c_2(m,n)^2 < lam.

## 2. Weighted shifts and the Bellman function

Take T = sum_e alpha_e E_{e,e+1} on a finite path, P = sum alpha_e e^{t_e} E_ee, Q = sum alpha_e e^{-t_e} E_{e+1,e+1}. This satisfies (2). With alpha = 0 outside the path,

    lam ||P+Q||^2 - || |T*|+|T| ||^2 = sum over vertices e of
      lam (alpha_e e^{t_e} + alpha_{e-1} e^{-t_{e-1}})^2 - (alpha_e + alpha_{e-1})^2.   (4)

Consider the part of (4) to the right of an edge with alpha = 1 and t = -v, v >= 0. If the path stops there the next vertex contributes lam e^{2v} - 1. Allow k more edges with t_e = -u_e < 0 and weights to be chosen, and let lam e^{2v} - 1 - x_k(v) be the infimum of the sum. If the next edge has weight b >= 0 and parameter -u, the b-dependent terms are b^2 (lam e^{-2u} - 1 + lam e^{2u} - 1 - x_{k-1}(u)) + 2b (lam e^{v-u} - 1), so

    x_k(v) = sup_u (1 - lam e^{v-u})_+^2 / (2 lam cosh 2u - 2 - x_{k-1}(u)),   x_0 = 0,   (5)

as long as the denominators are positive. In the variables xi = e^{-2v}, rho = e^{v-u}, x_k(v) = xi Z_k(xi), equation (5) is exactly Z_k = T_lam Z_{k-1}, where T_lam is the right side of (1), and Z_0 = 0.

**Lemma 4.** If (T_lam^k 0)(1) > lam - 1 for some k, there are a finite path with squared ratio > lam, and, for every m >= 2, matrices with squared ratio > lam in some dimension.

*Proof.* Take a middle edge with alpha = 1, t = 0, near-optimal right half, and its mirror image (t -> -t) on the left. The sum (4) is at most 2(lam - 1 - x_k(0)) + eps < 0. Lemma 1 supplies the matrices. QED

## 3. Two-summand witnesses in fixed dimension

For positive weights x_1..x_{n-1} let U, V have columns x_i e_i and x_{n-i} e_{i+1}, R the reversal on n-1 coordinates, E_+- = (I +- R)/2, A_+- = U E_+- V*. Since V*V = R U*U R and R E_+- = +- E_+-, one has E V*V E = E U*U E for E = E_+-, hence |A_+-*| = U E_+- U*, |A_+-| = V E_+- V*. So the ratio is that of a path (mgucs). `verify.py` builds the matrices exactly, verifies both moduli by squaring, and gets squared ratios

    n=4: 3233/2977;  n=6: 11111121/10221605;
    n=8, x = (5633, 39813, 131292, 202340, 79608, 12025, 796):  > 1.08702515774.

Padding by zeros gives the lower bound for n >= 8 in Theorem A.

## 4. Properties of Z (computer-assisted)

Fix LAM = [1.0870251577, 1.0870251578]. All statements hold for each lam in LAM, since lam enters the computation as an interval. Let Phi(xi,rho) be the quotient in (1), L = log Phi, s = xi rho^2, and let K be the class of f in C^2[0,1] with

    0.045 < f < 0.095,   0 <= f' < 0.12,   |f''| < 0.6.

**4.1 Invariance.** For f in K, interval evaluation gives D > 0 and D' < 0 on [0,0.85], which contains [0,1/lam^2]. The sign of L_rho is that of (1-2 lam rho) D - rho^2 (1-lam rho) xi D'. On each of 64 cells in xi the program produces an interval R containing all zeros in rho and shows L_rhorho < 0 on R. As Phi vanishes at rho = 0 and 1/lam, there is a unique maximiser rho*(xi), C^1 by the implicit function theorem. Hence

    (Tf)' = Tf L_xi,   (Tf)'' = Tf ( L_xi^2 + L_xixi - L_xirho^2 / L_rhorho )   at rho*,

and the enclosures of Tf, (Tf)', (Tf)'' lie inside the bounds defining K. So T K is contained in K.

**4.2 Fixed point.** For 0 <= f,g <= 0.095, |Phi_f - Phi_g| = Phi_f s^2 |f-g| / D_g, and the program bounds the factor by 1/5. Thus T is a contraction in sup norm, with a unique fixed point Z among functions with values in [0,0.095]; iterates from a constant in K stay in K, so Z is C^1 with Lipschitz derivative and satisfies the bounds of K (second derivative almost everywhere). T is order preserving, so T^k 0 increases to Z uniformly.

**4.3 Refinement.** Re-running the cell computation with the output enclosures as input gives nested classes K_1, K_2, ..., with T K_j in K_{j+1}. The iterates from a point of K enter each K_j, so Z satisfies the final enclosures of Z, Z' and (almost everywhere) Z''. In particular rho_1 := rho*(1) = 0.60634..., Z'(1) = 0.0812... .

**4.4 lam*.** For fixed f, Phi is nonincreasing in lam (its numerator decreases, D increases), so Z_lam(1) is nonincreasing, and continuous by uniform contraction, while lam - 1 is strictly increasing. So there is at most one root. Along rational nodes xi_0 = 1, xi_{k+1} ~ xi_k rho_k^2 the program encloses (Z,Z')(xi_k) backwards from k = 14 in exact rational interval arithmetic, using max L - L(rho_k) <= L_rho(rho_k)^2/(2m) and |rho* - rho_k| <= |L_rho(rho_k)|/m, where L_rhorho <= -m on R, and the Lipschitz bounds 0.12, 0.6. The start values are Z(0) = 1/(16 lam^3), Z'(0) = Z(0)/(2 lam^3). The signs of Z_lam(1) - (lam - 1) at

    1.087025157750600980408103297244641849564746  (positive),
    1.087025157750600980408103297244641849564747  (negative)

isolate lam*.

**Lower bound of Theorem A.** For lam in LAM, lam < lam*, we have Z_lam(1) > lam - 1, so (T^k 0)(1) > lam - 1 for some k, and Lemma 4 gives sup_n c_2(m,n)^2 > lam. Let lam -> lam*.

## 5. The certificate at lam = lam*

From now on lam = lam*, Z = Z_lam*, so Z(1) = lam - 1 exactly. Let rho_1 = rho*(1). Since D(s) with s = omega^2 occurs often, note that the maximum property reads

    Z(eta^2) D(omega^2) >= (omega/eta)^2 (1 - lam omega/eta)^2,  0 <= omega <= eta/lam, 0 < eta <= 1,   (6)

with equality at (eta,omega) = (1, rho_1).

**5.1 Definition.** For t >= 0 put eta = e^{-t}. Let tau = 665/1024 and

    P(eta) = Z(eta^2)                                     for eta < tau,
    P(eta) = lam - 1 - sigma z + 0.490 z^2 - 0.265 z^3 - 0.285 z^4,  z = 1 - eta,  for eta >= tau,
    sigma = 2 Z'(1),
    V(eta) = lam - 2 eta^2 + lam eta^4 - eta^4 P(eta).

Note V(omega) = D(omega^2) for omega < tau, and P(1) = V(1) = lam - 1. Let k_+, k_- be the piecewise linear functions of eta with nodes

    k_+ :  0: 0.896, 0.650: 0.896, 0.700: 0.985, 0.780: 0.822, 0.860: 0.649, 0.930: 0.602, 1: 0.423
    k_- :  0: -0.896, 0.330: -0.896, 0.468: -0.734, rho_1: -0.423, 0.700: -0.367, 0.800: -0.232, 0.900: -0.022, 1: 0.423.

Define f(t) = e^{-t} sqrt(P/(1+k_+^2)) (1, k_+), f(-t) = e^{t} sqrt(V/(1+k_-^2)) (1, k_-), all at eta = e^{-t}. The two definitions agree at t = 0. The program checks P, V > 0 and |k| < 1, so the hypotheses of Lemma 3 on f hold.

**5.2 (C1).** Multiply by e^{t+u}. For t,u >= 0 the right side is negative and the left side positive. For (t,-u), eta = e^{-t}, omega = e^{-u}, y = omega/eta, and for (-t,-u), y = eta omega, the inequality is trivial if lam y >= 1; otherwise, after squaring, it is

    R1 = P(eta)V(omega)(1 - k_+(eta)k_-(omega))^2 eta^4
         - omega^2 (eta - lam omega)^2 (1 + k_+(eta)^2)(1 + k_-(omega)^2) >= 0,
    R2 = V(eta)V(omega)(1 - k_-(eta)k_-(omega))^2
         - eta^2 omega^2 (1 - lam eta omega)^2 (1 + k_-(eta)^2)(1 + k_-(omega)^2) >= 0.

(a) *Tail.* If eta < tau and omega <= 0.33, then k_+ = 0.896 = -k_-, and R1 >= 0 is (6). If eta < 0.355 and omega > 0.33 then lam y > 1.

(b) *Contact point.* At (1, rho_1), R1 = R2 = 0. Both gradients vanish. In omega: k_-(rho_1) = -k_+(1) = -k_-(1), and b -> (1-ab)^2/((1+a^2)(1+b^2)) has a critical point at b = -a, so changes of k do not contribute to first order; the remaining derivative is that of (6), which vanishes because rho_1 is an interior maximiser. In eta: let Y = lam rho_1. The envelope formula for Z'(1), combined with L_rho = 0 at (1, rho_1), gives sigma = 2Z'(1) = 2(lam-1)(Y/(1-Y) - 1). This is the first-order condition for R1; since V'(1) = -4 + 4 lam - 4(lam-1) - sigma = -sigma, it is also that for R2.

On each of the boxes 1-0.03 <= eta <= 1, 0 <= +-(omega - rho_1) <= 0.03, the program shows that the second directional derivative of R1, R2 in every direction pointing from the contact point into the box is positive (almost everywhere on rays; the first derivative is Lipschitz). Hence R1, R2 >= 0 there. The kink of k_- at rho_1 is harmless, because the two sides are treated separately and both one-sided gradients vanish.

(c) *Rest.* On the remaining compact region (eta in [tau,1]; eta in [0.355,tau] with omega >= 0.33; and all of the triangle omega <= eta for R2) adaptive subdivision with natural and mean-value interval forms proves strict positivity wherever lam y < 1.

**5.3 (C2) as a chord condition.** Let F(eta) = (eta^2 p, eta^2 p k_+, v, v k_-), with p = sqrt(P/(1+k_+^2)), v = sqrt(V/(1+k_-^2)), and let G(omega) be F(omega) with its first and last pairs exchanged. By the definition of V, |F(eta)|^2 = lam(1+eta^4) - 2 eta^2. Multiplying (C2) by 2 eta omega and completing squares gives two exact equivalences:

    same sign (t,u):       |F(eta) - F(omega)|^2 >= lam (eta^2-omega^2)^2 - 2 (eta-omega)^2,     (7)
    opposite sign (t,-u):  |F(eta) - G(omega)|^2 >= lam ((1-eta^2)^2 + (1-omega^2)^2) - 2 (eta-omega)^2.  (8)

Indeed the first case is F(eta).F(omega) <= lam(1+eta^2 omega^2) - 2 eta omega and the second is F(eta).G(omega) <= lam(eta^2+omega^2) - 2 eta omega.

(7) is trivial if lam (eta+omega)^2 <= 2. Otherwise eta,omega > 532/2048. On cells of width 1/2048 the program encloses F and F'. If both points lie on one side of tau, (F(eta)-F(omega))/(eta-omega) is an average of F', enclosed by the hull over the four extreme choices of partial end cells; its squared length is shown to be at least lam(eta+omega)^2 - 2. Pairs separated by the jump at tau are compared directly.

For (8) with eta, omega >= tau, put a = 1-eta, b = 1-omega. Since F(1) = G(1), F(eta) - G(omega) = -(a A - b B), with A the mean of F' over [eta,1] and B the mean of G' over [omega,1], so (8) follows from

    a^2 (|A|^2 - lam(1+eta)^2 + 2) + b^2 (|B|^2 - lam(1+omega)^2 + 2) - 2ab (A.B + 2) >= 0,

checked by the signs of the diagonal coefficients and the discriminant on a mesh graded towards 1. Where this test is inconclusive, and in the region min(eta,omega) <= tau, the original product form (lam - p(eta)v(omega)(1+k_+(eta)k_-(omega))) eta^2 + (lam - v(eta)p(omega)(1+k_-(eta)k_+(omega))) omega^2 >= 2 eta omega is verified by coefficients (this also covers a neighbourhood of 0, by homogeneity).

So (C1), (C2) hold at lam*, and Lemmas 2 and 3 give c_2(m,n)^2 < lam* for all m,n. With Section 4 this proves Theorem A. QED

*Why two components.* A one-component certificate (k = 0) cannot work at lam*: contact forces the slope of log |f(t)|^2 at 0 to be -2Y/(1-Y) = -3.87, whereas (7) near eta = omega = 1 then needs a larger speed. The rotation k supplies it.

## 6. Proof of Theorem B

Let N = S(T), D = sum S(A_j) = (P+Q)/2, and let V be a unitary with T = V|T|, so |T| = V*T and |T*| = T V*.

**Lemma 5.** Let B >= 0, M = BV* + V*B, and W >= 0 with [[W, M*],[M, W]] >= 0. Then 2 tr(BN) <= tr(DW).

*Proof.* 2 tr(BN) = tr(B V*T) + tr(B T V*) = tr(TM), a real number. The trace of the product of (2) with [[W,-M*],[-M,W]] >= 0 is nonnegative, so 2 Re tr(TM) <= tr((P+Q)W) = 2 tr(DW). QED

Choosing B >= 0 with ||B||_q = 1 and ||N||_p = tr(BN), we get ||N||_p <= (1/2) ||W||_q ||D||_p.

**(i)** Let B_1 = VBV*, B_2 = V*BV, G = (B_1^q + B_2^q)^{1/q}. As t -> t^{1/q} is operator monotone, G >= B_1, B_2, and ||G||_q = 2^{1/q}. For a > 0,

    [[B_1/a, VB],[BV*, aB]] >= 0,   [[aB, BV],[V*B, B_2/a]] >= 0,

each being a Gram product (V a^{-1/2}; a^{1/2}) B (...)* or its analogue. Their sum has off-diagonal block M, so W = aB + G/a is admissible and ||W||_q <= a + 2^{1/q}/a. With a = 2^{1/(2q)} this is 2 * 2^{1/(2q)}. QED

**(ii)** We may assume B > 0 by continuity. For delta > 0 let G = sum over k in Z of e^{-delta|k|} V^k B^q V^{-k} and C = G^{1/q}. Then C >= B, tr C^q = coth(delta/2), and e^{-delta} G <= VGV* <= e^{delta} G. By operator monotonicity C' := VCV* satisfies e^{-delta/q} C <= C' <= e^{delta/q} C. Since N >= 0, tr(BN) <= tr(CN), and we apply Lemma 5 with C in place of B and W = 2 cosh(delta/(2q)) C. Admissibility means that C^{-1/2}(CV* + V*C)C^{-1/2} = V*(X + X^{-*}) has norm at most 2 cosh(delta/(2q)), where X = C'^{1/2} C^{-1/2}. Write X = U_0 K^{1/2}, K = X*X = C^{-1/2} C' C^{-1/2}, whose spectrum lies in [e^{-delta/q}, e^{delta/q}]. Then X + X^{-*} = U_0 (K^{1/2} + K^{-1/2}), of norm at most 2 cosh(delta/(2q)). So ||N||_p <= cosh(delta/(2q)) coth(delta/2)^{1/q} ||D||_p.

For the explicit form take delta = log(1/x), x = 1/q, and use cosh y <= e^{y^2/2} and log coth(delta/2) = log(1 + 2x/(1-x)) <= 2x/(1-x) = 2px. QED

## 7. Proof of Theorem C

*Near p = 1, upper.* In (ii) take delta = log(1/x) + log log(1/x). Then log c_p <= delta^2 x^2/8 + x * 2e^{-delta}/(1-e^{-delta}), and the second term is O(x^2/log(1/x)). As x = (p-1)/p, the claim follows.

*Near p = 1, lower.* Take the path of Section 2 with weights alpha = (1/7, 1, 1/7), vertex values N = (1,8,8,1)/7 of |T*| + |T|, and p = 1+eps, t_e = eps y_e. The diagonal of P+Q is N_e + eps(alpha_e y_e - alpha_{e-1} y_{e-1}) + (eps^2/2)(alpha_e y_e^2 + alpha_{e-1} y_{e-1}^2) + O(eps^3). The first-order terms sum to zero, so

    sum N^p - sum (P+Q)_ee^p = eps^2 sum_e alpha_e ( y_e log(N_{e+1}/N_e) - y_e^2 ) + O(eps^3).

With y_e = (1/2) log(N_{e+1}/N_e) this equals (eps^2/4) sum alpha_e log(N_{e+1}/N_e)^2 + O(eps^3). Dividing by sum N = 2 sum alpha, the ratio exceeds 1 by eps^2 (1/8)(2/7)(3 log 2)^2/(9/7) = eps^2 (log 2)^2/4 to leading order. The path is symmetric (y_1 = -y_3, y_2 = 0), so by Section 3 it is realised with m = 2, n = 4.

*All p.* The upper bound is (i). The lower bound is the known value L_p = (2^{(p-3)/2} + 2^{-(p+1)/2})^{1/p} of the three-vertex path (Hernandez, Carptopus), rewritten. QED

## 8. Open points and numerical evidence (not proved)

1. *Finite n, p = 2.* Unrestricted local optimisation of || |T*|+|T| ||_2/||P+Q||_2 over blocks (2) for n = 3,4,5,6,8 (double precision, real; also complex for n = 4) always returned the best path value: 1.0298836, 1.0421883, 1.0424046, 1.0426048, 1.0426050. For even n in this list the best path found is palindromic, hence realised with m = 2. This suggests c_2(m,4) = 1.0421883..., Yu's value for weighted permutation totals, with no real/complex or m-dependence. We have no proof: the certificate of Section 5 does not see the dimension.
2. *Dependence on m.* Sup over n is independent of m >= 2 (Lemma 1). At n = 5 the best relaxed path has tr P different from tr Q, so it does not come from actual summands. Local searches at n = 5, p = 2 gave 1.042341 for m = 2 and 1.042384 for m = 3. This suggests that m = 2 is strictly worse than m = 3 at n = 5, but heuristic searches do not prove an upper bound for m = 2.
3. *Other p.* For n = 4 and p = 1.1, 1.5, 3, 6 general optimisation again returned the best path value. Conjecture: for n >= 3 the relaxed constant is the weighted shift value for every p, so that c_p(infty) is given by the p-analogue of (4). Theorem A is the case p = 2 in infinite dimension.
4. *Rates.* The factor log(1/(p-1))^2 in Theorem C, and the constant in p(1 - c_p/sqrt 2), are not resolved. Item 3 would remove the logarithm and give (3/2) log 2.

## 9. What `verify.py` checks

Standard library only, deterministic, exits with code 2 under -O and -OO. It verifies: the exact witnesses of Section 3, including moduli; class invariance, contraction, refinement and the bracket for lam* (Section 4); all inequalities of 5.2 and 5.3 at lam = lam* (lam*, rho_1, sigma, Z enter only through enclosures; the exact identities used at the contact point are those proved in 5.2(b)); and small rational facts used in Sections 0 and 7. Interval endpoints are IEEE doubles, widened by one ulp after each operation, which assumes correctly rounded +,-,*,/,sqrt. Paper-only steps are Sections 1, 2, 6, 7 and the logical deductions in 4 and 5. The numerical evidence in Section 8 is not checked.

    python3 -IB verify.py
