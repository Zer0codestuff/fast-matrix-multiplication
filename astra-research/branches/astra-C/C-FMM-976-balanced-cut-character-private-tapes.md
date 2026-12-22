# C976 — balanced-cut character alphabets and optimal sign-phase order

Internal. Ordinary exact **projected private** matching tapes with fixed width \(w\ge3\), over any associative unital ring with centrally invertible 2. After independently correcting crossed positions, there is a \(k+O_w(k^{1-\delta_w})\)-product tape with linear-in-\(k\) pregate and decoder work, where
\[
  \delta_w=\frac{2\lfloor w/2\rfloor\lceil w/2\rceil}{w(w-1)}
  =\begin{cases}w/[2(w-1)]&w\ {\rm even},\\(w+1)/(2w)&w\ {\rm odd}.\end{cases}
\]
For \(w=5,6\) excess exponent is \(2/5\) (versus \(3/7\) of the audited simplex recipe), and \(w=9,10\) gives \(4/9\) (versus \(7/15\)). At \(w=3,4\) this gives \(1/3\), and at \(w=7,8\) gives \(3/7\). Constants can be very large for growing width, so no uniform width claim. This is non-diagonal (all lanes participate in each private gate), unlike the earlier one-hot simplex alphabet. The paid global crossing bank is not included.

## 1. Balanced-cut code and its punctures

Form a binary code \(c_1,\ldots,c_w\) with one column for each \(b=\lfloor w/2\rfloor\)-subset of \([w]\), marking its membership, total length \(m\). If \(w\) is even one can keep just one from each complementary pair without changing the relative distances (choose the subsets containing position 1). Every pair distance is \(D=\delta_w m\): the number of cuts separating the two labels in the full matrix is \(2\binom{w-2}{b-1}\), and complement pairs both agree on whether they separate. Set \(t=m-D\). A puncture to any \(s>t\) coordinates keeps each pair's distance at least \(s-t>0\).

On a feature Boolean vector \(z\in\{0,1\}^s\), use the A-lane coefficient \(\chi_{\mathbf1+c_\ell}(z)\), and B-lane coefficient \(\chi_{c_j}(z)\), with binary indices, \(\chi_a(z)=(-1)^{a\cdot z}\). Their ordered coefficient matrix is rank one and its \((\ell,j)\) coefficient is \(\chi_{\mathbf1+c_\ell+c_j}\). Every diagonal entry is the common \(\beta(z)=\chi_\mathbf1(z)\). For distinct lanes the character has squarefree degree \(s-\operatorname{dist}(c_\ell,c_j)\le t\). Signs are literal central units. No character sums over the data field or assumption about its roots of unity; 2 is needed in the decoder. The full-\(m\) code is Plotkin-optimal in this character model by double counting all pairwise distances: each column contributes at most \(b(w-b)\) to the sum.

## 2. Mixed layers, explicit decoder, and operation scope

Pick \(n\ge m\), and choose \(\mathcal S\) a downset of feature supports including all sizes \(0,\ldots,t\) and \(k\) selected high-layer supports \(\mathcal P\) of sizes \(t+1,\ldots,m\). For any k, take the earliest \(k\) high-layer subsets ordered by size and a fixed tie ordering for the smallest suitable \(n\), so downward closure holds. Use the local punctured code on the bits of each physical position \(T\in\mathcal P\) in each gate \(S\in\mathcal S\). The rank-one diagonal-position block is \(\beta_T I+L_T\) with \(\beta_T(x)=\prod_{a\in T}(1-2x_a)\) and entries of \(L_T\) in the shared low-monomial feature space. The Boolean evaluation of low monomials together with all \(\beta_T\) is triangular in inclusion order with units on the diagonal (the high leading terms are \((-2)^{|T|}\)). Hence an exact decoder exists.

Explicitly \(b_U(f)=\sum_{S\subseteq U}(-1)^{|U|-|S|}f(S)\) picks monomial \(U\) and \(b_U(\beta_V)=(-2)^{|U|}\mathbf1_{U\subset V}\). For each high U form \((-2)^{-|U|}b_U\), and add it to each high subface \(T\subseteq U\) with sign \((-1)^{|U|-|T|}\). The signed interval sum isolates the target \(T=V\); low rows vanish. The first-arm and second-arm fixed truth tables likewise expand into integer coefficients over their local \(m\) feature bits. Accumulating into common low/max-size subface arrays and summing each gate's own subfaces handles the pregates in \(O_w(k)\) linear operations, and applying the displayed decoder uses \(O_w(k)\) after bank correction. This is the same compiler principle as the independently audited B simplex code, with different alphabet. The private count is
\[
 r=k+\sum_{j=0}^t\binom n j=k+O_w(k^{t/m}).
\]
There are only constant-time-per-mask local constants at **fixed w** in the asymptotic notation. It is not a Frobenius or trace descent theorem. If using the tape inside a masked matrix multiplication formula, raw crossed monomials are the original ordered lane products and their full bank must still be paid.

## 3. Stronger analytic ceiling: all sign phases, not just characters

This matched comparison is for the local Boolean alphabet whose common diagonal coefficient is exactly \(\chi_\mathbf1\) and whose factors are signs; it is **not** a rank lower for arbitrary private tapes. Allow arbitrary real Boolean functions \(a_\ell(z),b_\ell(z)\in\{\pm1\}\) with \(a_\ell b_\ell=\chi_\mathbf1\), so \(D_{\ell j}=\chi_\mathbf1 a_\ell a_j\). Write \(g=a_\ell a_j\). If that offdiagonal has degree at most \(t\), the Fourier support of \(g\) has weights at least \(m-t\). For a uniformly random directed cube edge \(z\to z+e_i\), the Walsh adjacency identity gives
\[
  \Pr[g(z)\ne g(z+e_i)]
  =\sum_{S}\frac{|S|}{m}|\hat g(S)|^2
  \ge (m-t)/m ,
\]
using \(\|g\|_2=1\). On any fixed edge let \(s_\ell=a_\ell(z)a_\ell(z+e_i)\). Among all unordered lane pairs, the number with \(s_\ell s_j=-1\) is at most \(\lfloor w^2/4\rfloor\). Average and sum the lower bounds to get \((m-t)/m\le\delta_w\). Thus nonlinear sign phases cannot beat the balanced-cut choice in this entire alphabet regime. The Walsh argument is over the real integral signs; for an argument applied to an identity asserted only over an odd finite field with unspecified nonlinear signs, real Fourier nonzero coefficients can reduce to zero modulo the field characteristic, so the real degree assumption is material. For the universally integral signed characters of the construction the conclusion is literal. In particular do not present this as a finite-field arbitrary-dyad lower, or apply it to a trace with sign mass divided differently.

For a real PSD rank-one constant-trace variant \(Q_z=v_zv_z^{\mathsf T}\), \(\frac1{2^m}\sum_zQ_z=I_w\), \(\mathrm{tr}\,Q_z=w\), and Fourier weights of nonconstant \(Q\) at least \(d\), Parseval and nonnegative neighbor overlaps give
\[
 0\le \mathbb{E}\langle Q_z,Q_{z+e_i}\rangle
 \le w+(1-2d/m)(w^2-w),
\]
hence \(d/m\le w/[2(w-1)]\). This allows variable magnitudes and is sharp for even widths. It is weaker than the signed odd-width result, and makes no assertion for nonsymmetric indefinite dyads.

## 4. Replay and status

fmm_C976_balanced_cut_character_replay.py checks the distance and puncture equations for widths 3–12, and independently tests mixed-size downset decoding and noncommutative matrix-ring batches with literal paid bank corrections at widths 5 and 6. The proof does not depend on these tests. No publication.
