# Averaged conditioning, sparse hubs and the cost of matrix access

## 1. Results and scope

Let $A$ be real, square and nonsingular of order $n$, $s=\sigma_n(A)$, $\kappa=\sigma_1(A)/s$, $N=\mathrm{nnz}(A)\ge n$, and
$$
 K_p^p=\frac1n\sum_i(\sigma_i/s)^p,\qquad
 E_p=n(K_p^p-1),\qquad K_\infty=\kappa .
$$
Use $r=1$ for general systems and $r=2$ for symmetric positive definite systems (SPD, the invertible PSD case). All $p>0$ are fixed. Accuracy means relative Euclidean solution error or relative Euclidean residual at most $0<\epsilon<1/2$. Our direct algorithms can give both. Zero right sides are trivial. Tildes hide fixed powers of $1+\log(n\kappa/\epsilon)$, with an additional logarithmic confidence parameter when needed. Work means exact real arithmetic with comparisons, sparse index access and random bits. We make no bounded-word claim.

* **Direct upper bound.** For $k$ arbitrary dense rows of support $\Theta(n)$ and all other rows of bounded support, including arbitrarily concentrated columns, the sparse target $\widetilde O(N K_2)$ holds for every $k$. More general degree tests appear below.
* **Direct conditional lower bound.** At just one fixed polynomial condition scale, conjectured optimality of the dense SPD iteration exponent rules out *all* fixed finite sparse $p$, even with linearly many nonzeros and connected support. The same assumption forces the dense SPD infimum to be $1/4$. The general dense infimum is $1/2$ under the corresponding stronger general-system assumption. These assumptions are unproved.
* **Unconditional two-sided oracle theorem.** For the promise $E_p\le E$, the randomized worst-case query complexity up to logarithms is
$$
 \min\{n,1+E^{1/(1+rp)}\}.
$$
The lower bound holds already at fixed accuracy, including relative forward error. Thus no finite $p$ works in the full-matvec charging model. This does not lower-bound direct entry algorithms.
* **Open.** We do not settle either direct-access optimum unconditionally, nor attain the two dense endpoints with purely polylogarithmic overhead. An infimum need not be a minimum.

## 2. A direct solver for nonuniform support

Write $d_i$ for row degrees and $c_j$ for column degrees. Put $F=\|A\|_F$ and $a=F/\sqrt n=s K_2$. The following three sufficient tests use only the sparsity pattern. Factors polynomial in $\log(2n)$ in their inequalities are harmless.

**Theorem 1.** Each of the following, applied to either $A$ or $A^\top$, gives a randomized $\widetilde O(N K_2)$ solver with success probability at least $0.99$, without spectral inputs.

1. $\sum_i d_i^2=O(N^2/n)$ or $\sum_j c_j^2=O(N^2/n)$.
2. There is a split $A=[L^\top,H^\top]^\top$ after row permutation, with $1\le k<n$ rows in $H$, such that
$$
 nk+k^3+(k+1)\sqrt{n\sum_{i\in L}d_i^2}=O(N).
$$
3. There are $k$ rows with $\Theta(n)$ entries each and all remaining rows have $O(1)$ entries.

For the second test take the largest degrees first, which minimizes the remaining sum of squares. Sorting and prefix sums suffice. In case 3, $N=\Theta(n(k+1))$. For $1\le k\le\sqrt n$ apply test 2. For $k>\sqrt n$ write $c_j\le k+u_j$ with $\sum u_j=O(n)$. Then $\sum c_j^2\le2nk^2+2(\sum u_j)^2=O(nk^2)$. The case $k=0$ uses test 1. This includes a single hub, simultaneous dense rows and columns, and high singular directions aligned with either block or neither.

### 2.1 Coordinate primitive and what importance sampling can certify

First take a trial lower bound $\ell\le s$. For an SPD quadratic $f$ with Hessian $B\succeq\mu I$, $\mu=\ell^2$, put $L_i=B_{ii}$. Choose weights $\sqrt{L_i}\le w_i\le 2\sqrt{L_i}$, or upper bounds with a floor as specified below. Set $W=\sum w_i$, $p_i=w_i/W$ and $0<\theta\le\min(1/2,\ell/W)$. From $x=z=0$ repeat
$$
 y=(x+\theta z)/(1+\theta),\qquad i\sim p,\qquad g=\partial_i f(y),
$$
$$
 x^+=y-(g/L_i)e_i,\qquad
 z^+=(1-\theta)z+\theta y-\theta g e_i/(\mu p_i).
$$
For $u=\arg\min f$, the expected potential $f(x)-f(u)+\mu\|z-u\|^2/2$ contracts by $1-\theta$. Indeed the expected decrease from the coordinate step at $y$ is $\sum_i p_i g_i^2/(2L_i)$, dominating the quadratic noise term $\theta^2\sum_i g_i^2/(2\mu p_i)$. With $v=(1-\theta)z+\theta y$ the remaining upper bound is
$$
 f(y)-f(u)+\tfrac\mu2\|v-u\|^2-\theta\langle\nabla f(y),v-u\rangle .
$$
Expand the square by convexity, retaining or dropping the negative variance term. Strong convexity at $y$ bounds $\theta\langle\nabla f(y),u-y\rangle$ by $\theta(f(u)-f(y)-\mu\|u-y\|^2/2)$. The remaining gradient term is $(1-\theta)\langle\nabla f(y),x-y\rangle$ since $x-y=\theta(y-z)$. Convexity at $y$ proves the assertion. Initial potential is at most twice the initial gap. Markov's inequality after $O(\theta^{-1}\log(2/(\delta\eta)))$ steps gives relative energy-norm error $\eta$ with failure at most $\delta$.

For a full row rank submatrix $L$ use $B=LL^\top$ and linear term $-b_L^\top x$. Interlacing gives $B\succeq s^2 I$. Store $L^\top x,L^\top z$ to obtain $L^\dagger b_L$ to relative Euclidean error $\eta$. For the column version on the full matrix use $f(x)=\|Ax-b\|^2/2$ and store $x,z,Ax,Az$ to obtain a relative residual. Each step costs the selected support size up to logarithms. Indeed each stored coordinate pair undergoes the same invertible linear transformation
$$
 (1+\theta)^{-1}\begin{pmatrix}1&\theta\\\theta&1\end{pmatrix}
$$
plus corrections confined to the selected support and possibly coordinate $i$. Keep the common cumulative matrix, read only needed pairs and add the inverse cumulative matrix times each correction in stored coordinates. Initialize and materialize in linear time. Exact arithmetic matters for this implementation.

Take $\ell$ dyadic relative to a computable scale comparable to $a$ and round each norm up to a power of two times this scale with floor $\ell$. Squared comparisons suffice in $O(1+\log(F/\ell))$ operations per weight. When $\ell\le s$ the floor is harmless. Choose $\theta=\min(1/2,\ell/W)$. Integer cumulative weights permit binary search with unbiased random bits by rejection. With $e_i$ now denoting degrees, expected arithmetic work apart from setup is
$$
 \widetilde O\left(\ell^{-1}\sum_i e_i w_i\right)
 \le \widetilde O\left(\ell^{-1}F\sqrt{\sum_i e_i^2}\right).
$$
One can cap total work at a constant multiple of its bound and restart. This proves test 1 for $\ell\asymp s$ after the accuracy conversions below.

The usual certificate based on $\theta\le\min_i p_i\ell/\sqrt{L_i}$ cannot improve its work factor by reweighting for cost. Indeed $(\sum p_i e_i)\max_i\sqrt{L_i}/p_i\ge\sum e_i\sqrt{L_i}$, with equality at norm probabilities. Ordinary randomized Kaczmarz with squared-norm sampling has contraction certified by $1-s^2/F^2$ from the orthogonal projection identity, giving the factor $\sum d_i\|A_{i,:}\|^2/s^2$. Both estimates can be poor. For a star take $A$ diagonal with first entry $h=n^{1/p}$, others one, and add $1/(10n)$ in each off-diagonal position of the first row and column. The perturbation norm is at most $1/10$, so $K_p=O_p(1)$ by singular value perturbation, but both orientations charge at least $nh$ in the accelerated certificate. For a block take $n=m^2$ and the leading $m$-square block $hI-(h-1)\mathbf1\mathbf1^\top/m$ with $h=m^{1/p}$ and identity elsewhere. Here $K_p^p\le2$ and the block alone charges at least $m^2h/\sqrt2$. Splitting into components readily helps on this example. These examples obstruct the estimates alone.

### 2.2 An embedding with a short proof

For a fixed full column rank $n\times k$ matrix $Q$, one can compute a $k\times k$ matrix $G$ satisfying
$$
 \tfrac12 Q^\top Q\preceq G\preceq\tfrac32 Q^\top Q
$$
with probability $1-\delta$ in $\widetilde O(nk+k^3)$ work. Zero-pad to power-of-two height $h<2n$ (allow $h=n$), sign the rows independently, apply a Walsh matrix, and sample $b$ rows independently uniformly with replacement. With the unnormalized Walsh matrix use their Gram matrix divided by $b$.

To prove this, analyze the normalized transform on an orthonormal basis for the column space. Each entry has tail $\Pr(|X|\ge u)\le2e^{-hu^2/2}$ by the Rademacher moment bound $\cosh x\le e^{x^2/2}$. Except with probability $\delta/2$, every row $v^\top$ satisfies $h\|v\|^2\le R=2k\log(4hk/\delta)$. Conditional on this transform the independent matrices $X=hvv^\top$ have mean $I$ and $0\preceq X\preceq RI$.

Here is an elementary trace bound to justify the sample count. For symmetric $D$ and such $X$, $f(t)=\mathrm{tr}\exp(D+tX)$ has $f'(t)=\mathrm{tr}(X\exp(D+tX))$ and $0\le f''(t)\le Rf'(t)$. Indeed in an eigenbasis of $D+tX$,
$$
 f''(t)=\sum_{ij}|X_{ij}|^2\int_0^1 e^{u\lambda_i+(1-u)\lambda_j}\,du
 \le\mathrm{tr}(X^2\exp(D+tX)).
$$
The derivative formula follows by differentiating the exponential series termwise and integrating the monomials in $u$. Integrating the differential inequality in either direction from zero gives $f(t)\le f(0)+f'(0)(e^{Rt}-1)/R$. Successive conditioning therefore bounds $\mathbb E\mathrm{tr}\exp(t\sum X_i)$ by $k\exp(b(e^{Rt}-1)/R)$. Apply Markov at $t=\log(3/2)/R$ and $t=\log(1/2)/R$ to the largest and smallest eigenvalues respectively. Each tail is at most $k e^{-b/(10R)}$. Thus $b=\lceil 10R\log(4k/\delta)\rceil$ suffices. Rounding logarithms upward by binary lengths only increases work by constants. Walsh butterflies and classical Gram formation have the claimed cost.

### 2.3 The projected solve

Set $P=I-L^\dagger L$, $Q=PH^\top$, $D=Q^\top Q=HQ$, and $y=L^\dagger b_L$. Then
$$
 x_* = y+Qz_*,\qquad Dz_*=b_H-Hy,\qquad
 s^2 I\preceq D\preceq F^2 I.
$$
Indeed $\|Qv\|=\min_u\|H^\top v-L^\top u\|\ge s\|v\|$ and the $k$ columns span $\ker L$. In particular $\|y\|\le\|x_*\|$, $\|z_*\|\le\|x_*\|/s$ by orthogonality.

Compute $\widehat y$ and each column of $\widehat Q$ by the row primitive on $b_L$ and on $L H_{j,:}^\top$, subtracting the latter outputs from the corresponding transposed rows. The errors obey $\|\widehat y-y\|\le\eta\|x_*\|$ and $\|\widehat Q-Q\|\le\eta F$ by summing squared column errors. Use the embedding on $\widehat Q$. Importantly, the product $H\widehat Q$ is never formed. Write $M=H\widehat Q$ for analysis. Let $B_0\ge F/\ell$ be at most a polynomial factor larger, and take $\eta=\rho/(10^4 B_0^4)$ for requested forward tolerance $\rho<1/2$. Then
$$
 \|D^{-1/2}(M-D)D^{-1/2}\|\le\eta B_0^2,\qquad
 0.49D\preceq G\preceq1.51D
$$
since $QD^{-1/2}$ is an isometry and $\|(\widehat Q-Q)D^{-1/2}\|\le\eta B_0$. With $z_0=0$ iterate
$$
 z_{j+1}=z_j+\tfrac12G^{-1}(b_H-H(\widehat y+\widehat Qz_j)).
$$
In the $G$ norm the linear part has norm at most
$\max_{\lambda\in[1/1.51,1/0.49]}|1-\lambda/2|+\eta B_0^2/0.98<0.7$.
At $z_*$ the additive drift is at most
$\tfrac{F}{2\sqrt{0.49}s}\eta(1+B_0)\|x_*\|\le2\eta B_0^2\|x_*\|$.
Also $\|z_*\|_G\le2\|x_*\|$ and $\|\widehat Q G^{-1/2}\|\le\sqrt2$. Summing the geometric series shows that $0.7^j\le\rho/16$ gives forward error at most $\rho$ for $\widehat y+\widehat Qz_j$. This argument allows the computed $M$ to be nonsymmetric.

The $k+1$ calls cost $\widetilde O((k+1)(n+\mathrm{nnz}(L)+F\sqrt{\sum_L d_i^2}/\ell))$. Right sides can be formed by sparse products within this cost. The embedding, factorization and remaining products cost $\widetilde O(nk+k^3+N)$. Cauchy bounds $\mathrm{nnz}(L)$ by $\sqrt{n\sum_L d_i^2}$. This proves test 2 when $\ell\asymp s$. The dense $k^3$ term could use any attained square exponent by fast SPD inversion via recursive Schur complements, but classical arithmetic suffices.

### 2.4 Removing parameter advice

Use the largest absolute entry as a starting scale for finding $a_0\in[a,2a]$ by binary shifts and squared comparisons in $O(\log(2n))$ steps. Try $\ell=a_0 2^{-j}$ for $j=0,1,\ldots$ and use $B_0=2n a_0/\ell$ (a polynomial overestimate also works). At each trial request relative residual $\xi=\epsilon\ell/(4n^2 a_0)$, using $\rho=\xi/B_0$ when converting a forward guarantee. In addition solve for independent Rademacher right sides, testing their residuals against $1/(4\sqrt n)$ and their output norms against $2\sqrt n/\ell$. For these probes request the same $\xi$. Require the actual residual tests, including the original right side. Singular trial factors or exceeded budgets count as rejection.

For any fixed unit left singular vector $u$ at $s$, a sign vector $g$ satisfies $|u^\top g|\ge1/2$ with probability at least $3/16$ by the second and fourth moments $1,\le3$ and Cauchy applied above the threshold. On such a probe the tests imply $s\ge\ell/(8\sqrt n)$. Thus $\kappa\le 8n a_0/\ell$, and $\kappa\xi\le\epsilon$ for $n\ge2$ (solve order one directly). Use $O(\log(2+j))$ probes with a sufficiently large constant so the sum of missed-detection probabilities over all trials is below $0.002$. At the first valid trial $\ell\in(s/2,s]$, all solutions meeting the requested residual automatically pass the probe norm bound. Allocate total failure below $0.003$ to the coordinate and embedding calls in a valid trial and cap the expected-work portion at $1000$ times its explicit expectation bound. The same caps apply to earlier trials, including invalid guesses. The sum through the first valid trial has the asserted high-probability cost, since $a_0/s=O(K_2)$. Later independent valid trials have uniformly small failure probability, also giving the expected bound. For completeness, applying the row result to $A^\top$ also gives a solve for $A$. At fixed trial scales fix all sampled indices and the embedding, independent of the right side. Keep the iteration counts fixed even on zero right sides. Before any residual testing the map $T$ from right side to answer for $A^\top$ is linear. Setup, cap events based on index costs and all inversions of small factors depend only on the matrix and coins. For a valid trial request relative forward tolerance $\xi/(2n B_0)$ and allocate inverse-polynomial failure to each column, with their sum below the same trial budget. This costs only logarithmic factors since residual tolerance smaller by $B_0$ suffices. A union bound over the $n$ unit right sides for the same random map gives $\|T-A^{-\top}\|\le\sqrt n\,\xi/(2n B_0 s)$ by Frobenius domination. This is an analysis only. Transpose the linear computation by running its scalar additions and multiplications by fixed coefficients backwards, accumulating each output adjoint into the inputs with the same coefficients. This computes $T^\top b$ within a constant work factor and $\|A T^\top-I\|\le\xi$. Thus the same actual residual and probe tests apply. This completes Theorem 1.

## 3. Direct-access implications of a single hard condition scale

**Hypothesis $\mathcal H_r(\alpha,\beta)$.** For fixed positive rational $\alpha$ and $\beta>2$, no randomized exact-arithmetic algorithm solves all dense systems of type $r$ with singular values in $[1,K]$, $K\asymp m^\alpha$ a known dyadic upper bound, to relative forward error $1/10$ with probability $2/3$ in $O(m^{\beta-\gamma})$ operations for any constant $\gamma>0$. Here $m$ is the core dimension. This is a worst-case conjecture, with spectral bounds supplied. We use dyadic powers rounded upward so the scale is constructible. In particular we do not infer this hypothesis from matrix multiplication or from bit lower bounds.

**Theorem 2.** Suppose a sparse solver of the requested kind exists at some fixed finite $p$ for type $r$. Then for every $0<d\le\alpha$ with $dp\le1$, the above dense class admits work
$$
 \widetilde O(m^{2+(\alpha-d)/r}).
$$
It suffices that the sparse solver work on connected symmetric matrices of order $\Theta(m^2)$ with $O(m^2)$ nonzeros, and for $r=2$ only SPD inputs are needed. Consequently $\mathcal H_2(\alpha,2+\alpha/2)$ at a single $\alpha>0$ rules out every finite $p$ for **both** sparse classes. Under that hypothesis $p=\infty$ is sharp. Likewise $\mathcal H_1(\alpha,2+\alpha)$ suffices for general systems. Rational $d$ strictly inside the range suffices for these exclusions.

**Proof.** Write $C=A$ and $f=b$ for SPD, or $C=A^\top A$ and $f=A^\top b$ for general systems. Never form the latter Gram matrix. Choose $t\asymp m^{\alpha-d}$ dyadic with $1\le t\le K$ and set $P=C+t^{2/r}I$. For SPD the sparse solver will act on $J=P$. For general systems use
$$
 J=\begin{pmatrix}tI&A\\A^\top&-tI\end{pmatrix},\qquad
 J^2=\mathrm{diag}(AA^\top+t^2 I,P).
$$
The second block of $J^{-1}(0,v)$ equals $-tP^{-1}v$. In both cases the singular values of $J$ lie in $[t,2K]$.

Pad with $m^2$ diagonal coordinates of value $t$. To ensure connectivity without assumptions on the core, use the single shear
$$
 R=\begin{pmatrix}I&0\\V&I\end{pmatrix},\qquad
 \widetilde J=R^\top\mathrm{diag}(J,tI)R .
$$
The first row of $V$ has all entries $1/q$ where $q$ is the order of $J$. Every other row equals $e_1^\top/m$. Then $\|V\|_F\le\sqrt2$, $\|R^{\pm1}\|<3$. The blocks added are $tV^\top V,tV^\top,tV$, constructible in $O(m^2)$ by the two rank-one formulas. There is a path from every core coordinate through the first appended coordinate to the first core coordinate, which connects to all remaining coordinates. The total support is $O(m^2)$ and the order is $\Theta(m^2)$. Congruence preserves definiteness. By the singular min-max principle $\sigma_i(\widetilde J)\le9\sigma_i(\mathrm{diag}(J,tI))$ and $\sigma_{\min}(\widetilde J)\ge t/9$. Hence
$$
 K_p(\widetilde J)^p\le 81^p(1+2m(2K/t)^p/m^2)=O_p(1).
$$
Solve with right side $R^\top(g,0)$ and multiply the result by $R$ before projecting. The cost per inner solve is $\widetilde O(m^2)$. All error conversions cost polynomial accuracy only. Explicitly, with $g=v$ or $(0,v)$, a relative forward error $\zeta$ gives projected absolute error at most $9\zeta\|v\|/t$, followed in the saddle case by division by $t$. Inner relative residual can first be converted to forward error by the known upper bound $162K/t$. Conversely to amplify a constant success guarantee run independent copies at sufficiently fine accuracy and select by actual padded residual. The same polynomial bound controls the conversion back. Time caps can use the promised parameter bounds. Thus with logarithmic repetitions each call supplies $P^{-1}v$ to absolute error $\delta\|v\|$ with inverse-polynomial failure probability and cost polylogarithmic in $1/\delta$. Zero inputs return zero.

For completeness, put $M=P^{-1}C$ and $a=1/(1+t^{2/r})$. These commuting SPD matrices give $aI\preceq M\preceq I$. Let $c=(1+a)/(1-a)$, $b_0=2/(1-a)$, $U=cI-b_0 M$, $h_j=T_j(c)$ for Chebyshev polynomials $T_j$ of the first kind. Starting from zero use
$$
 x_1=(b_0/c)\mathcal S(f),\qquad
 x_{j+1}=\frac{2h_j}{h_{j+1}}\big[c x_j+b_0\mathcal S(f-Cx_j)\big]
 -\frac{h_{j-1}}{h_{j+1}}x_{j-1}
$$
where $\mathcal S$ is the approximate solve. For exact solves the error is $T_j(U)(-x_*)/h_j$ by the Chebyshev recurrence. Since $\|U\|\le1$ and $h_j\ge\frac12\exp(2j\sqrt a)$, choose $l=\lceil 4/\sqrt a\rceil$ rounded upward to an integer power of two if desired.

In the recurrence for $h_j(x_j-x_*)$ each local solve error at step $j$ contributes at most $8h_j\delta\|C\|\|x_j-x_*\|$ including the first step, since $b_0\le4$. Its propagation to step $i>j$ uses the second-kind polynomial of index $i-j-1$ on $U$, of norm at most $i-j$ by the sine formula. Divide by $h_i\ge h_j$. Choosing $\delta\le1/(1000l^2 K^{2/r})$ proves inductively $\|x_i-x_*\|\le2\|x_*\|$ through step $l$, with accumulated perturbation at most $0.016\|x_*\|$. The final error is below $1/10$. Union bound the inner failures below $1/10$ using fresh coins conditional on the previous history. Each outer step has $\widetilde O(m^2)$ cost, and $l=O(m^{(\alpha-d)/r})$, proving the claim. This amplification argument is why a single hard scale suffices.

For $p=\infty$ ordinary CG on $C$ takes $\widetilde O(N\kappa^{1/r})$ by the same Chebyshev estimate and energy minimization. A residual check and the probe tests of Section 2.4 with doubling remove advice (or use the known upper bound in the promise class). This proves the asserted conditional sharpness.

### 3.1 Dense thresholds and the limits of padding

**Theorem 3.** Under $\mathcal H_r(\alpha,\beta)$ the dense target implies
$$
 p\ \ge\ (\beta-2)/(2\alpha).
$$
Indeed append $\lceil m^{1+\alpha p}\rceil$ identity coordinates, with zero right side. The moment is bounded by a constant and the cost is $\widetilde O(m^{2+2\alpha p})$. Projection cannot increase absolute error and the exact solution has zero appended part. For irrational exponents use a rational upward perturbation inside any strict separation. If $\beta=2+\alpha/r$, this yields $p\ge1/(2r)$, matching the known upper infimum. For $\beta=\min(w,2+\alpha/r)$ the exclusion is below $\min((w-2)/(2\alpha),1/(2r))$. Here $w$ is a *hypothesized hardness ceiling*. An attained multiplication upper bound alone supplies no such lower bound.

To see precisely what padding can achieve on a core with moment $\Theta(mK^p)$, let total order be $\Theta(m^{1+x})$, $x\ge0$, with unit padding and minimum one. The dense and sparse exponents respectively are
$$
 2+2x+(\alpha-x/p)_+,\qquad
 \max(2,1+x)+(\alpha-x/p)_+,
$$
assuming $\Theta(m^2)$ core support. The first is minimized at $0$ or $\alpha p$, yielding $2+\min(\alpha,2\alpha p)$. The second is minimized among $0,1,\alpha p$. For $2<\beta\le2+\alpha$ it beats $\beta$ exactly when
$$
 p<\max\{(\beta-1)/\alpha,\ 1/(2+\alpha-\beta)\},
$$
where a zero denominator gives $+\infty$. This follows by testing $x=1$ and $x=\alpha p$ individually. These pure padding bounds are prior work in the bit model, discussed below. Theorem 2 additionally uses repeated shifted solves. For example at $r=2,\alpha=1/2,\beta=9/4$, pure sparse padding excludes $p<4$, whereas Theorem 2 excludes every fixed finite $p$. Taking $w=2$ as a ceiling leaves no positive gap in this conjecture.

There is also a conditional obstruction *within* the general hub family. From a dense core of dimension $m$ append $M=\lceil m^{1+\alpha p}\rceil$ coordinates and form
$$
 \begin{pmatrix} A & \mathbf1_m\mathbf1_M^\top/M\\ 0&I_M\end{pmatrix}.
$$
This is $\mathrm{diag}(A,I)$ times a unit shear with off-diagonal norm at most one since $\|A^{-1}\|\le1$. Its averaged condition stays bounded up to constant factors. It has $m$ dense rows, all other rows singleton, and $\Theta(m^{2+\alpha p})$ entries. Thus a general solver for that family implies $p\ge(\beta-2)/\alpha$ under $\mathcal H_1$, in particular $p\ge1$ at the unsaturated conjectured exponent. The interval from 1 to 2 here remains of interest.

## 4. A sharp two-sided oracle bound

Here a query is one arbitrary real vector sent to $A$ or $A^\top$, with free exact computation between queries. Algorithms may be adaptive and randomized. The dimension, the moment budget and the type are public. No entries are supplied.

**Theorem 4.** For $E_p\le E$ the worst-case number of queries at success probability $2/3$ is, up to logarithmic factors,
$$
 Q_r(n,E)=\min\{n,1+E^{1/(1+rp)}\}.
$$
The lower bound holds for either error convention and every $\epsilon\le1/10$ with a constant depending only on $p$. The same lower bound holds when both tests must pass.

**Upper bound.** Zero the largest $k$ eigenvalues of $C$ in the error polynomial by factors $1-x/\lambda_i(C)$. These factors have magnitude at most one on the remaining spectrum. On that interval the normalized degree-$j$ Chebyshev polynomial has magnitude at most $2\exp(-2j/(\sigma_{k+1}/s)^{1/r})$ (a point interval takes one step). Their product equals one at zero. CG from zero minimizes energy error over these polynomials of total degree at most $k+j$. Indeed the normal equations restricted to the Krylov basis are the orthogonal projection in the $C$ inner product, and every candidate is $q(C)f$ of degree below $k+j$. One may implement this projection directly in the free-computation model. Energy, residual and forward error conversions lose at most a polynomial in $\kappa$. Since
$$
 (\sigma_{k+1}/s)^p\le1+E/(k+1),
$$
taking $k=\lceil E^{1/(1+rp)}\rceil$ and capping at $n$ gives the bound. One may simply reveal all columns at $n$ queries. No spectral roots are needed by the iteration. For a bound in terms of actual instance logs, stop by residual with the advice-removal probes of Section 2.4, using doubling query budgets. In the oracle model a comparable scale for $F$ can instead be found by sign probes. For $X=\|Ag\|^2$, $\mathbb EX=F^2$, $\mathbb EX^2\le3F^4$ by expanding the fourth moments, giving constant probability of $X\ge F^2/2$. A constant number of probes and Markov give constant-factor two-sided bounds with high constant probability. Alternatively the public upper bound $\kappa\le(1+E)^{1/p}$ suffices for promise complexity, with logarithm in $2+E$.

**Lower bound, step 1.** Let $Q$ have Haar distribution on $O(m)$ conditioned on either sign of $\det(-Q)$, $m\ge2$. Fewer than $m$ adaptive queries to $Q,Q^\top$ have identical transcript laws under these two distributions. To see this, think of the revealed data as an isometry between two subspaces of equal dimension $j$. A transpose answer specifies a pair in the same isometry in reverse order. Conditional on the isometry, in orthonormal complements the unrevealed map is Haar with one prescribed determinant sign by left and right rotational invariance. More explicitly, its value on any fixed unit vector is uniform on the sphere when $m-j\ge2$, since proper rotations act transitively. After this value is exposed the remaining map is uniform among the completions with the required sign by invariance under the stabilizer. This sequential construction also proves the conditional statement by induction for adaptive choices, conditioning on algorithm coins. A query in the exposed span reveals nothing. Thus the sign only becomes observable with the last independent pair.

**Step 2, a conditioning estimate without an eigenangle density.** Eliminate the last coordinate from $I-Q$ by scalar Schur complement. Writing $Q=\left(\begin{smallmatrix}U&v\\w^\top&q\end{smallmatrix}\right)$ leaves $I-Q'$ with
$$
 Q'=U+vw^\top/(1-q).
$$
Almost surely $q\ne1$ while the order is at least two by sphere uniformity. The map $Q$ sends $(x,w^\top x/(1-q))$ to $(Q'x,w^\top x/(1-q))$, so $Q'$ is orthogonal. Also $\det(-Q')=\det(-Q)$. Indeed multiply $Q-\mathrm{diag}(0,\ldots,0,1)$ on the left by $Q^\top$ to get determinant $1-q$ for the product, while direct elimination gives $(q-1)\det Q'$ for the original determinant. Equivariance under left proper rotations of the retained coordinates gives Haar measure on the resulting component. Repeating down to one coordinate proves that $I-Q$ is invertible for sign $+$, and has nullity one for sign $-$.

For sign $+$ let $Z=(I-Q)^{-1}$. Then $Z+Z^\top=I$ by multiplying through on both sides. The leading two by two block of $Z$ is the inverse of $I$ minus a Haar planar rotation by the Schur formula. Thus $Z_{21}$ has the law of $\tfrac12\cot(\phi/2)$ up to sign, $\phi$ uniform on $[0,2\pi]$, and
$\Pr(|Z_{21}|>u)\le1/(\pi u)$.
We give details on how this single heavy-tailed entry controls the operator norm. A uniform unit vector in dimension $l$ has coordinate second and fourth moments $1/l$ and $3/(l(l+2))$, by rotational invariance (expand the fourth power of the sum of two coordinates divided by $\sqrt2$, and square the sum of squares). Consequently its first coordinate has absolute value at least $1/(2\sqrt l)$ with probability at least $3/16$. By conjugation invariance the component of $Ze_1$ perpendicular to $e_1$ is uniform in direction conditional on its length. Hence
$$
 \Pr(\|Ze_1\|>L\sqrt m)\le (16/3)\,4/(\pi L)\qquad(L\ge1)
$$
using $Z_{11}=1/2$. Independently choose a uniform unit vector $v$. Conditional on $Z$, with probability at least $3/16$ we have $\|Zv\|\ge\|Z\|/(2\sqrt m)$ by projecting onto a top right singular vector. Unconditionally $\|Zv\|$ has the law of $\|Ze_1\|$. Taking $L=10^4$ gives simultaneously $\|Ze_1\|\le L\sqrt m$ and $\|Z\|\le2Lm$ with probability greater than $0.99$.

**Step 3, constant-error amplification and nonsingular instances.** Put
$$
 D=\mathrm{diag}((100\lceil\sqrt m\rceil)^{-1},1,\ldots,1),\qquad B=D(I-Q).
$$
For sign $+$ the preceding event gives $\|B^{-1}\|\le 202 Lm$ by expanding $ZD^{-1}$ as a rank-one update. For sign $-$ the null line of $I-Q$ is rotationally invariant, so a randomly oriented unit generator $u$ is uniform. The left null vector $D^{-1}u$ of $B$ has normalized overlap with $e_1$ greater than $1/2$ with probability at least $0.99$. Indeed represent $u=g/\|g\|$ for independent standard Gaussians. Condition on $S=\sum_{i>1}g_i^2$. Failure of the overlap requires $|g_1|\le\sqrt S/(100\sqrt{3m})$, of probability at most $\sqrt{2/\pi}\mathbb E\sqrt S/(100\sqrt{3m})<0.01$ after averaging.

Take $\tau=1/(10^9m)$ and form, respectively,
$$
 A_1=\begin{pmatrix}\tau I&B\\B^\top&-\tau I\end{pmatrix},\qquad
 A_2=BB^\top+\tau^2 I.
$$
Both are nonsingular for every $Q$. Singular values are $(\sigma_i(B)^2+\tau^2)^{r/2}$ with multiplicity two for type 1, so $\|A_r^{-1}\|\le\tau^{-r}$ and $\|A_r\|\le3^r$. Use right side $e_1$. For sign $+$,
$\tau^r\|A_r^{-1}e_1\|\le(202L/10^9)^r<0.01$
on the good event. For sign $-$ the left null vector, in the first block for type 1, is an eigenvector at $\tau^r$, giving score above $1/2$ on the overlap event. A relative residual at most $1/10$ changes this score by at most $1/10$, and so does a relative forward error at most $1/10$. Threshold at $1/4$. Each query to either system uses at most two queries to $Q,Q^\top$. Hence a solver using fewer than $m/2$ queries with the required success would distinguish the equally likely signs with probability at least $0.99(2/3)>1/2$, a contradiction.

**Step 4, padding.** Append $\tau^r I$ up to order $n$ and extend the right side by zeros. The score bounds are unchanged and
$$
 E_p\le 2m(3\cdot10^9m)^{rp}.
$$
Take the largest integer $m\le n/2$ satisfying this sufficient inequality with right side at most $E$. This gives the claimed order whenever $m\ge2$. For the bounded remaining range, at least one query is necessary by scalar multiples of the identity with disjoint acceptable answers. The proof uses continuous distributions only for a lower bound. If random query budgets are allowed in expectation, truncation at a sufficiently large constant multiple preserves a distinguishing advantage.

In particular, $E=\Theta(n)$ gives bounded $K_p$ and polynomially many queries, even though a full matrix is available in one pass in the direct model. The padded family has $O(n+m^2)$ nonzeros. Taking $m$ of order $\min(\sqrt n,n^{1/(1+rp)})$ also gives a polynomial gap on linearly sparse inputs for every fixed $p$. Charging an entire $T_A$ for each such query proves the claimed obstruction only under that charging rule. An algorithm reading the nonzeros can identify and process the core, and is outside this argument.

## 5. The dense exponent as a function of the moment budget

Use $w\in(2,3]$ for an attained square multiplication exponent, or take limits from above for an infimum. Define
$$
 p_c=\frac1{2r},\qquad \alpha_*=r(w-2),\qquad
 u=\max\{0,1/(rp)-2\}.
$$
We now use the published dense solver as an external theorem. The following comparison concerns polynomial exponents, allowing arbitrarily small *fixed* exponent slack. It does not absorb subpolynomial terms into tildes.

**Proposition 5.** For $K_p\le C_0 n^\theta$ with fixed $C_0>1,\theta\ge0$, the dense work exponent is at most
$$
 D_r(p,\theta;w)=\min\left\{w,\frac{w(2+u+\theta/r)}{w+u}\right\}
 =
 \begin{cases}
 w\min\{1,(1+p\theta)/(1+p\alpha_*)\},&p\le p_c,\\
 \min\{w,2+\theta/r\},&p\ge p_c .
 \end{cases}
$$
For $p\le p_c$ this exponent is also necessary under $\mathcal H_r(\alpha_*,w)$, simultaneously for all $\theta$. Here $w$ in the matching statement must be the true multiplication exponent or a common limiting upper and conjectured lower exponent. One cannot posit hardness at a loose upper bound contradicted by a better algorithm. For irrational scales use a computable dyadic scale within constants or matching limiting hypotheses. For $p>p_c$ the lower statement follows under the corresponding dense hardness at $\min(\theta,\alpha_*)$ when this is positive. At $\theta=0$ the usual explicit-input worst-case read bound applies as detailed below.

**Upper calculation.** [Dereziński and Sidford, Theorems 29 and 41](https://arxiv.org/pdf/2507.11724) give, at fixed $q>p_c$ sufficiently close to $p_c$, a bound
$$
 \widetilde O(n^2 K_{k,q}^{1/r}+k^w),\qquad
 K_{k,q}=\left(\frac1{n-k}\sum_{i>k}(\sigma_i/s)^q\right)^{1/q}.
$$
Here and below take $1\le k\le n/4$. The same analysis works up to constant factors with the other usual tail normalization. Their alternating primal and dual sketches reduce both dimensions. On SPD inputs the regularized Nyström construction uses a conceptual square root, accounting for $r=2$. In the general analysis Lemma 23 and the proof of Theorem 29 bound costs resembling $k_{i-1}^2\sqrt{\Sigma_{k_i}}/s$ times a factor growing with chain depth, with $\Sigma_j=j^{-1}\sum_{l>j}\sigma_l^2$. The SPD analogue uses eigenvalues in the tail sum and denominator $\sqrt s$. Since $\sigma_{j+1}/s\le K_p(n/(j+1))^{1/p}$, summing the resulting power series for $p<2/r$ bounds the spectral factor by $O_{p,r}(K_p^{1/r}(n/j)^{1/(rp)})$. Matching the square cost at the same rank gives $1/(rp)=2$. The change of rank and the repeated inner accuracy factors still matter. The published strict slack absorbs these via the schedule $k_i$ proportional to $n\exp(-a i^2)$ down to a cutoff. Remark 30 gives subpolynomial overhead at the general endpoint. There is no polylogarithmic endpoint inference from that remark.

For $p<q$ the tail inequality
$$
 K_{k,q}^q\le 2K_p^p\big(K_p(n/(k+1))^{1/p}\big)^{q-p}
$$
follows by pulling out the largest tail ratio to power $q-p$. For $p\ge q$ use power-mean monotonicity on the full list and $n/(n-k)\le2$. Thus the exponent for $k\asymp n^x$ is at most
$$
 \max\{2+\theta/r+u(1-x),wx\}
$$
up to arbitrarily small fixed slack by taking $q$ down to $p_c$. Balance at $x=(2+u+\theta/r)/(w+u)$, capping at one via direct solution. If $x=1$ the cutoff restriction is immaterial. This proves the formula. When $p>p_c$ one can take $q<p$ and constant $k$, obtaining the actual polylogarithmic bound.

No moment estimate is required for the fixed-$p$ upper bound above threshold. For the tradeoff one may try all dyadic cutoffs. The spectral estimates requested in the cited theorems can be tried on dyadic grids as in the proofs of their Theorems 3 and 4. In detail the Frobenius norm squared for general systems or trace for SPD bounds the top scale above and is within a factor $n$ of it. With a candidate condition upper bound $2^j$ the least scale is within a factor $n2^{2j}$ of that reference and the terminal tail scale is between the least scale and the reference for $2k\le n/2$. Allow constant factors of slack at grid boundaries. Dovetail all guesses with geometrically increasing work caps, assigning guess $j$ a fraction proportional to $(j+1)^{-2}$ split evenly over its finite grids and cutoffs. Stop by actual residual. For forward error also use the probe certification of Section 2.4 at the guessed least scale, with summable failure budgets over guesses and restarts. A constant-factor correct guess incurs only logarithmic overhead. For the promised moment class one may simply use $\kappa\le n^{1/p}K_p$ and request polynomially smaller residual.

**Lower calculation.** At $p\le p_c$ and $\theta<\alpha_*$ take an $m$-core at scale $\alpha_*$ and total dimension
$$
 n\asymp m^{(1+p\alpha_*)/(1+p\theta)}.
$$
With unit padding $K_p^p\le1+O(m^{1+p\alpha_*}/n)$. A sufficiently large constant in $n$ ensures the prescribed budget, including $\theta=0$. Hence a strictly smaller exponent than $w(1+p\theta)/(1+p\alpha_*)$ yields a strictly sub-$w$ core solve. Constructing a dense padded array need not incur extra time if its size exceeds the allowed cost. Supply entries on demand by index tests, or observe $D_r>2$ below the critical $p$ for $w>2$. At $\theta\ge\alpha_*$ use the same core with constant-factor padding. For $p>p_c,\theta>0$ the scale $\min(\theta,\alpha_*)$ already suffices with at most constant-factor padding. Strict gaps permit rational perturbations of the padding powers. For the dense read bound use $I$ versus $I+a(e_ie_j^\top+e_je_i^\top)$ at a uniformly hidden unordered off-diagonal pair, with fixed $0<a<1$ small enough for $K_p\le C_0$. With all-ones right side the solutions differ by $a\sqrt2/(1+a)$, so an accuracy smaller than $a/(10\sqrt n)$ separates them. On the identity transcript $o(n^2)$ probes hit the hidden pair with probability $o(1)$. The equal mixture gives success at most $1/2+o(1)$ for either convention, since both least singular values exceed a fixed positive constant (take $a<1/2$). This is an array-access lower bound counting probes.

**Multiplication dependence.** For $K_p=O(1)$ and $p<p_c$ the excess over two is
$$
 \frac{(w-2)(1-2rp)}{1+(w-2)rp}.
$$
The strict upper thresholds are independent of $w$, even with classical arithmetic. For $w=2$ as an infimum direct inversion gives exponent two for all $p$, but a polylogarithmic quadratic algorithm would require a correspondingly strong upper bound. An actual $\widetilde O(n^2)$ multiplication algorithm gives that bound by block inversion of SPD matrices, and for general matrices by forming and solving normal equations. There would then be infimum zero and no smallest positive $p$ in the dense problem. In the displayed DS tradeoff the terminal operation is square on order $k$ and the repeated applications are matrix-vector products. A rectangular exponent $\omega(1,x,1)$ for an $n$ by $n^x$ times $n^x$ by $n$ product does not replace $wx$ there. Even embedding a $k$-square product into that shape is no faster at the level of true exponents since $\omega(1,x,1)\ge x\omega$ by restriction. These observations apply to this reduction only.

## 6. Literature and reproducibility

* [Simons workshop list, v3, pp. 12-13](https://arxiv.org/pdf/2602.05394v3) distinguishes the two access costs and separates Problem 2.5 from Definition 2.5 and Problem 2.6. Its DS25 reference is **Michał Dereziński and Aaron Sidford**. [Their paper](https://arxiv.org/abs/2507.11724) also gives the Schatten exponent in Theorem 45, equal for $r=1,\theta=0,p<1/2$ to the exponent calculated above. [Musco, Netrapalli, Sidford, Ubaru and Woodruff](https://arxiv.org/abs/1704.04163) give spectral sum algorithms and hardness results. We do not use a converse from Schatten estimation to solving.
* [Lee and Sidford, Theorem 7](https://arxiv.org/pdf/1305.1922) assume uniformly bounded row cost relative to the average and get the SPD square root of the mean eigenvalue ratio. [Allen-Zhu et al.](https://proceedings.mlr.press/v48/allen-zhuc16.html) develop accelerated nonuniform coordinate sampling. [Scott and Tůma](https://link.springer.com/article/10.1007/s11075-018-0478-2) study dense-row Schur complements. [Subspace-constrained Kaczmarz](https://arxiv.org/abs/2309.04889) and [constrained coordinate descent](https://arxiv.org/abs/2506.09394) are related projection approaches. Theorem 1 combines implicit light solves, a sketched projected Gram and a change of orientation for the large-hub regime.
* [Dereziński, Musco and Yang, Theorem 7.1](https://arxiv.org/pdf/2405.05865) study a conditional outlier obstruction. [Liu, Nguyen, Peng and Yang, Theorem 1.1](https://yangpliu.github.io/pdf/faster-solvers-sparse-spectral-outliers.pdf) give a bit bound with a row cap, polynomial conditioning and a bounded tail ratio. The local KE-01 package addresses outlier counts and weighted support costs. The local diagonal preconditioning package addresses optimal diagonal congruence. Neither theorem is a premise here.
* The [July 31 manuscript hosted by Yang P. Liu](https://yangpliu.github.io/repo/averaged-condition-hardness/paper.pdf), listed in [the repository](https://yangpliu.github.io/repository.html), explicitly credits a machine-generated argument from padding observations by Junzhao Yang. It already obtains the two padding thresholds in Section 3.1 under its bit hypothesis, excluding all finite sparse $p$ if hardness holds at arbitrarily small positive scales. Our one-scale SPD conclusion uses a shifted reduction and an arithmetic hypothesis. The latter is not established by that manuscript.
* [The matrix-vector complexity of Ax=b](https://arxiv.org/abs/2602.04842), especially Theorems 1.1 to 1.4 and the hidden Haar argument, and [A Simple Complexity Lower Bound for Solving Ax=b](https://arxiv.org/abs/2609.10874) concern randomized oracle complexity. Section 4 gives its own dimension-controlled parity argument and excess-moment promise. We make no priority claim for the individual ingredients.
* The benchmark $2.371339$ from [More Asymmetry Yields Faster Matrix Multiplication](https://arxiv.org/abs/2404.16349) was followed by [a reported $2.371177$](https://arxiv.org/abs/2608.16884) and [a reported $2.37115924$](https://arxiv.org/abs/2610.10593). These are upper-bound reports, not a value of the true exponent. No numerical certificate is assumed in the proofs.

Run `python3 -IB verify.py`. Optimized modes `python3 -IBO verify.py` and `python3 -IBOO verify.py` must exit 2. The deterministic checks use exact rational identities, a fixed pseudorandom stream for small floating examples, explicit coordinate states alongside lazy states, and a finite signed-permutation parity analogue. The examples rebase lazy states for floating arithmetic, use a small sampled Walsh embedding, and use damping $5\cdot10^{-4}/m$ for the selected rotations to limit numerical cancellation. The theorem uses smaller damping and exact arithmetic. These checks exercise formulas and examples. They do not prove asymptotic complexity, validate external papers, simulate a Haar continuum, or establish a hardness hypothesis.
