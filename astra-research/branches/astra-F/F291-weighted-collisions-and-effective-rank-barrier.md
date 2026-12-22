# F291 — Anisotropic collision depth and an effective degeneration certificate

## 1. Anisotropic extension of the weighted substitution theorem

Let \(R=\mathbb Z_p\) and \(L=\mathcal B\otimes_R\bigotimes_{i=1}^h R[u_i]/f_i(u_i)\), with any associative unital finite free \(\mathcal B\) and monic polynomials \(f_i\) of degrees \(d_i\ge2\). Choose weights \(w_i>0\) such that each lower coefficient \(f_{ij}\) satisfies \(v_p(f_{ij})\ge(d_i-j)w_i\) (zero coefficients have infinite valuation). Write
\[
 R_i=(d_i-1)w_i,\quad D_w=\sum_i R_i,\quad
 H_{\rm eff}=\frac{D_w^2}{\sum_i R_i^2},\quad
 N=(\operatorname{rk}_R\mathcal B)\prod_i d_i .
\]
Here \(R_i\) is a real weight range, not a local ring. Fix \(0<\tau<1/4\) and suppose \(\max_i w_i\le(\tau/4)D_w\). For any exact \(\mathbb Q_p\) tape of length \(r\), if \(B\le(1/4-\tau)D_w\), the count \(b_B\) of actual rank-one slots of \(p\)-denominator depth strictly greater than \(B\) satisfies
\[
 r+2b_B\ \ge\ (3-5 e^{-\tau^2 H_{\rm eff}/2})N.                    \tag{W'}
\]
This covers orders not themselves fields and does not require the polynomials to be Eisenstein, separable, or even distinct. As in F290 the slot metric is intrinsic in the given integral monomial basis, not an arithmetic operation count. The hypothesis on the largest weight follows, for example, from \(H_{\rm eff}\ge16/\tau^2\).

**Proof.** Repeat F290 with \(\deg_w(u^\gamma)=\sum_i w_i\gamma_i\) and \(\rho(x)=\min_\gamma(v_p(x_\gamma)+\deg_w(u^\gamma))\), taking the minimum over the auxiliary basis coordinates as well. The coefficient hypothesis makes each monomial reduction nondescending in weight. Choose band \(H\) of weights between \(a=(1/2-\tau/2)D_w\) and \(c=(1/2+\tau/2)D_w\). The bad output subspace, saturated coordinate quotient and two DVR bases work literally as in F290: \(\Pi\) is integral inside \(H\), and \(\Pi T(u_0,\cdot)\) has error divisible by \(p\) since \(2a-c>B\). Both graph corrections are in \(p^{-B}H'\). The proof of determinant rank only needs output monomials split into **two** weights strictly below \(a-B\).

To split a requested monomial, list the weight \(w_i\) of each of its \(u_i\) occurrences and allocate them successively to the lighter of two bins. At every step the loads differ by at most \(w_{\max}\); the two submonomials are coordinatewise valid. For every requested monomial of weight \(\le(1/2+\tau/2)D_w\) both resulting weights are \(\le(1/4+3\tau/8)D_w<a-B\). Thus the weighted determinant argument furnishes the full rank of that output range. Each coordinate weight is distributed as a sum of independent uniforms on \(\{0,w_i,\ldots,(d_i-1)w_i\}\), with mean \(D_w/2\) and summand ranges \(R_i\). Hoeffding bounds both band tails and the omitted upper output tail by \(\exp(-\tau^2 H_{\rm eff}/2)\). The two good bank sizes and the whole original output minor give (W'). All steps use the same actual slots and the same output basis, not a border-rank degeneration.

## 2. Concrete scaled collision with an exact-rank upper

Fix \(p\) and \(s=p^\ell\), \(\ell\ge1\). Take
\[
 L_{s,h}=\mathbb Z_p[x_1,\ldots,x_h]/(x_i^2-sx_i)_{i=1}^h .
\]
Its exact rational rank is \(N=2^h\) for every nonzero \(s\), by split CRT. In the monomial basis every tensor coefficient is zero or \(s^{|I\cap J|}\) (output indexed by \(I\cup J\)). The CRT single-axis formula has unit input evaluations at 0 and \(s\) and output depth \(\le\ell\), hence depth \(\le h\ell\) at exact rank \(N\). On the other hand weights \(w_i=\ell\) are permitted, \(D_w=h\ell\), \(H_{\rm eff}=h\). At any \(r\le(3-\epsilon)N\) and \(h\) large enough for fixed \(\epsilon,\tau\), at least \((\epsilon/2-o_h(1))N\) slots have depth greater than the integer cap closest to \((1/4-\tau)h\ell\) from below. Thus the worst depth is \(\Theta(h\ell)\) uniformly in \(h\) and the collision exponent, even strictly above \(2N\). This is a separate natural integer-coefficient family; it is **not** presented as the same fixed 0/1 tensor as F290. Unlike a continuity/compactness argument it gives a uniform explicit constant and linear slot occupancy.

## 3. Generic effective certificate for arbitrary integral degenerations

The following weaker quantitative principle has no order or weight assumption. Let \(T(s)\) be an arbitrary tensor with coefficients in \(\mathbb Z[s]\), format \((n_1,n_2,n_3)\), and suppose \(R_{\mathbb C}(T(0))>r\). Then there is a nonzero integer \(A\) and an explicitly searchable constant \(C\ge2\) such that for every prime \(p\) and every **exact** \(\mathbb Q_p\) tape of length \(\le r\) at any nonzero integer \(s\) with \(p^\ell\mid s\), its worst intrinsic \(p\)-depth \(B\) obeys
\[
 B\ \ge\ (\ell-v_p(A))/(C-1).
\]
In particular a fixed positive saving from algebraic rank at the limit forces linear dependence on p-adic precision even if the border rank of the limit is small. This is not a practical certificate algorithm at large format.

For each coefficient write \(F_{ijk}=\sum_{t=1}^r X_{it}Y_{jt}Z_{kt}-zT(0)_{ijk}\). Over the algebraic closure, all their common solutions have \(z=0\). By the Nullstellensatz there is an identity \(A z^C=\sum G_{ijk}F_{ijk}\) with integral coefficient polynomials and \(A\ne0\): first derive over the algebraic closure, then for a fixed degree solve the coefficient linear system over \(\mathbb Q\) and clear denominators. To make the search effective, add the **cubic** \(z^2v-1\) (rather than a quadratic) and apply [Kollár's effective bound](https://doi.org/10.2307/1990996): degrees in a certificate of 1 are bounded by \(M=3^{r(n_1+n_2+n_3)+2}\) in these variables. Substitute \(v=z^{-2}\) and multiply by \(z^{2M}\), so \(C=2M\) is one permissible uniform search degree for the power of \(z\). An integer \(A\) can be read from a Cramer pivot minor of the bounded-degree coefficient system; no general number theoretic assumptions on its prime factors are needed.

For a tape of depth \(B\), normalize its first two factors to be integral primitive and absorb \(p^B\) into the output factors, making all three factors integral for \(p^B T(s)\). Set \(z=p^B\) in the identity. Then \(F_{ijk}=p^B(T(s)_{ijk}-T(0)_{ijk})\) has valuation at least \(B+\ell\). The left has \(v_p(A)+CB\), giving the asserted lower. All operations in the certificate are on a polynomial identity, not limits of rational functions at a singular specialization. The family of §2 also follows at fixed \(h,r\) below the characteristic-zero Bläser lower bound at \(s=0\), though then the constant depends on \(h,r\); (W') is much stronger there.

## Replay

`f291-replay/check_anisotropic_collision.py` tests weighted knapsack splits, fixed high/low graph pivots and exact scaled-CRT multiplication. The generic degree certificate is a theorem-based exact construction, not a computation of its huge coefficients. No publication.
