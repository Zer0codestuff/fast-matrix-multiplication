# RA-15. A two-scale upper bound and two adaptive obstructions

Research draft, 27 December 2026. **Partial solution for the unrestricted oracle.** The one-start result below is a separate, restricted theorem. All logarithms are natural. Constants are deliberately loose. No numerical experiment is used as a proof.

## 1. Statements

Use the square two-sided exact oracle and relative norm error in the [catalog](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/randomized-and-low-rank-approximation/RA-15/README.md). Each product costs one. Algorithms and outputs are measurable, with unrestricted exact arithmetic and independent random bits or real randomness. Throughout, $n\ge2$, $0<\varepsilon<1/2$, and the required probability is 0.99 for every real matrix. Put $L=1+\log n$. For finite $p\ge1$ put
\[
 a=\max(1,(p\varepsilon)^{-1/3}),\qquad H=1+\log a,\qquad R=a H^{2/3},
\]
\[
 B=\min(\sqrt p\,a,\varepsilon^{-1/2}),\quad
 F=B H^{2/3},\qquad
 D=\min(p,\sqrt{pL},L/\sqrt\varepsilon).
\]
At infinity set $B=F=1/\sqrt\varepsilon,\ D=L/\sqrt\varepsilon$. Thus $B=p^{1/6}\varepsilon^{-1/3}$ when $p\varepsilon\le1$. When $p\varepsilon\ge1$, $F=B\le D$.

**Theorem A (adaptive).** With $c=e^{-300}$ and $C=10^7$,
\[
 c\max\{\min(n,B),\min(\sqrt n,D)\}
 \le q_p(n,\varepsilon)\le C\min\{n,\max(F,D)\}.                 \tag{1}
\]
In particular this gives an exact constant-factor answer for $n\le B$, and for $F\le D\le\sqrt n$. The latter includes a transition from $p$ through $\sqrt{pL}$ to $L/\sqrt\varepsilon$ as the dimension and accuracy vary. At infinity it suffices that $n\varepsilon\ge L^2$ for the log law. For $1\le p\le2$ the uniform bounds reduce to
\[
 \Omega(\min(n,\varepsilon^{-1/3}))\quad\text{and}\quad
 O(\min(n,\varepsilon^{-1/3}(1+\log(1/\varepsilon))^{2/3})).
\]

**Theorem K (one start).** Count depth in individual products. Keep the same pointwise success requirement. Fix one random vector independently of the input and generate alternating products starting with $A^T$ (or $A$). Require the output on symmetric inputs to belong to the span of the start and its successive powers through the budget. Coefficients may be chosen with full knowledge of the matrix for the lower bound. In this restricted model the complexity is between $c\min(n,\max(F,D))$ and $C\min(n,\max(F,D))$. The upper algorithm uses only its actual transcript, returning the normalized start in the all-zero case. The lower proof also applies to the larger class with this span constraint only on symmetric inputs.

**Unresolved.** For example, at $p=2$ and $n\gg F$, (1) leaves a factor $H^{2/3}$. At infinity with $B<n$ and $\sqrt n<D$, the lower bounds need not match the cap or the logarithm. A degree lower bound with one starting vector cannot by itself rule out an adaptive improvement. In particular (1) does not identify the exact unrestricted saturation threshold everywhere.

## 2. Source audit

* [Bakshi and Narayanan, v1](https://arxiv.org/abs/2304.03191v1), Introduction, Theorems 1.1 and 1.5, Question 1.11, and the block lower bound. The introductory spectral statement omits a dimension qualification. The proof uses $n=\Omega(\varepsilon^{-2.01})$ and a divisibility assumption in the block construction. The introductory finite upper bound reads $O(p\varepsilon^{-1/3}\log(1/\varepsilon))$ with probability 0.99. Section 7 focuses on constant $p$ and uses $Cp\varepsilon^{-1/3}\log(p/\varepsilon)$ in the polynomial existence argument. Dimension independence does not remove that accuracy logarithm.
* [Bakshi, Clarkson and Woodruff](https://arxiv.org/abs/2202.05120), Theorem 5.1, and [Zhang et al., v2](https://arxiv.org/abs/2609.35840v2), Theorem 3.1, Proposition 3.2 and final upper-bound section. For rank one the inherited cost is $O((p^{1/6}\varepsilon^{-1/3}+\sqrt p)\log(n/\varepsilon))$ in its stated range up to order $(\log n)/\varepsilon$, with spectral conversion above that range. The uniform polynomial lower rate for $p\ge2$ is $\min(n,B)$ for sufficiently small accuracy parameter at confidence $2/3$. Below two the proposition allows norm-dependent constants. Its well-conditioned compression step uses the minimum derivative of $x^{p/2}$ on a fixed positive interval. On $[b,1]$ for $0<b<1$ and $1\le p\le2$ that derivative is at least $1/2$, and $(1+\varepsilon)^p-1\le3\varepsilon$. There is no singular endpoint in this step.
* The catalog update is dated November 26. A bounded search for later arXiv revisions, RA-15 solutions and subsequent query results found no full resolution. This is not a priority claim. Below we rederive the needed bounds, including an elementary finite version of the rank-one Wishart argument of Zhang et al. The polynomial cutoff and weighted interpolation arguments are given in full.

## 3. Output and error certificates

Write the squared singular values as $\lambda_i$ in decreasing order, normalizing $\lambda_1=1$ for analysis. On zero input return any unit vector. For unit $v$ the squared residual singular values, with one zero removed, are the eigenvalues $\rho_i$ of the compression of $A^TA$ to $v^\perp$. The min-max principle gives $\lambda_i\ge\rho_i\ge\lambda_{i+1}$ by restricting subspaces and intersecting with the hyperplane. Taking a top vector attains the lower endpoints. Thus the finite optimal power is $Z=\sum_{i>1}\lambda_i^{p/2}$.

For a left unit vector $w$ let $\Delta=1-\|A^Tw\|^2$ and return $v=A^Tw/\|A^Tw\|$ when defined. The two diagonal blocks for the splittings along $w,v$ are a scalar $\|A^Tw\|$ and the residual (up to zero directions), since $w^TA(I-vv^T)=0$. Their combined Schatten power is at most that of $A$. Indeed in bases diagonalizing each block separately the diagonal entries of $A$ are their singular values. For an SVD $U\Sigma V^T$ the absolute diagonal entries are bounded by $\sum_j|U_{ij}V_{ij}|\sigma_j$ with row and column sums of the weights at most one by Cauchy-Schwarz. Jensen with missing weight at zero proves the claim. Consequently
\[
 \sum_i\rho_i^{p/2}-Z\le 1-(1-\Delta)^{p/2}\le p\Delta.
\]
It suffices that $\Delta\le\varepsilon Z$. A second criterion for $p\ge2$ or infinity is $\Delta\le\varepsilon\lambda_2$. In fact the total nonnegative excess $\sum_i(\rho_i-\lambda_{i+1})=1-\|Av\|^2\le\Delta$ by Cauchy-Schwarz. For $p\ge2$, moving all increments onto the largest base increases their total power gain by convexity, so the gain is at most $(\lambda_2+\Delta)^{p/2}-\lambda_2^{p/2}$. The spectral conclusion follows from $\rho_1\le\lambda_2+\Delta$. These certificates apply also to a zero tail.

The algorithm takes a standard Gaussian start $g$, forms the left Krylov space through degree $k$ in $AA^T$, and maximizes $\|A^Tw\|$ there. It knows all needed images in $2k+1$ products. If all images vanish, return the normalized start. At degree $n-1$, interpolation on distinct eigenvalues gives an exact top direction almost surely. For the unrestricted cap one may instead query all columns. Filters below are existence certificates for this same maximization, so no spectral parameters need to be learned.

Use $x=1-\lambda$. For any deterministic polynomial $P(0)=1$ of degree at most $k$, the candidate proportional to $P(I-AA^T)g$ has deficit at most
\[
 t+ g_1^{-2}\sum_{i>1:x_i>t}x_iP(x_i)^2 g_i^2.                \tag{2}
\]
Here $g_i$ are independent standard normals in a left eigenbasis. With probability at least $1-0.002-1/200>0.99$, $|g_1|\ge0.002$ and the sum is at most 200 times its expectation by the normal density and Markov. The multiplier is at most $5\cdot10^7$. Only one witness is used per input.

## 4. Filters

For $0<u<v\le1$ let
\[
 C_{m,u,v}(x)=T_m((v+u-2x)/(v-u))/T_m((v+u)/(v-u)),
 \qquad T_m(\cos t)=\cos(mt).
\]
The cosine recurrence gives $T_m(\cosh t)=\cosh(mt)$. Thus $|C|\le1$ on $[0,v]$ and at most $2e^{-2m\sqrt{u/v}}$ on $[u,v]$, since the denominator argument has inverse hyperbolic cosine $2\operatorname{atanh}\sqrt{u/v}$. If $u\le v/2$ and $x\ge v$, $|C|\le(8x/v)^m$ by the explicit hyperbolic formula. Also
\[
 J_m(x)=\frac{1-T_m(1-2x)}{2m^2 x},\quad J_m(0)=1,\qquad
 0\le J_m(x)\le\min(1,1/(m^2 x))\quad (0<x\le1).
\]
This follows by writing $x=\sin^2 t$ and using $|\sin mt|\le m|\sin t|$.

For $2\le p\le\infty$ a spectral certificate of degree at most $100 L/\sqrt\varepsilon$ follows by taking $P=(1-x)C_{m,t,1}$ with $t=\varepsilon/8$ and $m=\lceil 20L/\sqrt\varepsilon\rceil$ when $n\ge1/\sqrt\varepsilon$, and using the exact cap otherwise. Indeed if any tail point has $x_i\le t$, then $t\le\varepsilon\lambda_2/4$, otherwise drop $t$ in (2). The far sum in expectation is at most $4n e^{-28L}\lambda_2\le10^{-10}\varepsilon\lambda_2$ using $\varepsilon\ge n^{-2}$ in the non-cap branch. This proves the claimed spectral cost. In the zero-tail case the witness eliminates the tail exactly.

For finite $p$ we next give a degree bound
\[
 10^5\big(\sqrt p\, R+\min(p,\sqrt{pL})\big).                 \tag{3}
\]
Use an envelope $E(0)=1$, bounded by one on $[0,1]$. If $p\le 8L$ use $E=(1-x)^{\lceil p\rceil}$. Otherwise take $E=(1-x)$ times the product of $C_{\lceil 10p\sqrt u\rceil,u,1}$ for dyadic $u=2^j/p$, $j\ge0$, through the first $u\ge L/p$. All are below $1/4$. The geometric sum bounds the degree by $100\min(p,\sqrt{pL})$ in either branch. In the product branch, for $1/p\le x\le u_{\rm last}$ some $u\in[x/2,x]$ gives squared suppression at most $4e^{-20px}\le(1-x)^{p/2}$ using $x\le1/4$. Above that interval use $4e^{-40L}\le1/n$, and below it $(1-x)^{p/2}\ge1/2$. Consequently
\[
 \sum_{i>1} E(x_i)^2\le 2Z+\lambda_2.                        \tag{4}
\]

Set $b=1/(2p)$. On $[0,b]$, $(1-x)^{p/2}\ge1/2$ by Bernoulli applied before taking a square root. If $Z<1/4$, all tail points are beyond $b$. Use
\[
 P=E J_{\lceil 2\sqrt p\rceil} C_{\lceil 40\sqrt p\,H\rceil,b,1}.
\]
Then $x P^2\le10^{-14} E^2/(p a^3)$ on the tail, using $xJ_m^2\le1/m^2$. If $p<2$, $\lambda_2\le Z$. For $p\ge2$ one may use the larger of the two error certificates. Equation (2) with $t=0$ and (4) suffice since $1/(pa^3)\le\varepsilon$.

Suppose $Z\ge1/4$. Put
\[
 z=\min(1,Z/R),\quad t=bzR/(16a^3),\quad h=\max(bz^2,2t),
 \quad m=\lceil 40H\sqrt{h/t}\rceil,\quad M=\lceil8\sqrt p\rceil,\quad K=\lceil 8000R\rceil.
\]
Then $2t\le h\le b$ because $H\le a$, and $t\le\varepsilon Z/32$. If $Z<R$ form $V(x)=\prod_{i>1:h<x_i\le b}(1-x/x_i)$, otherwise take $V=1$. The number of factors is at most $2Rz$ when used. Define
\[
 P=E\, C_{m,t,h}\, V\, J_M^{K}.
\]
On $[t,h]$, $|V|\le1$ and $2m\sqrt{t/h}\ge80H$. All remaining tail points through $b$ are roots. For $x\ge b$ write $y=x/b\ge1$. Since $h\ge bz^2$, the logarithm of the absolute product $C V$ (with $\log 0=-\infty$) is at most
\[
 (m+2Rz)(\log(8y)+2\log(1/z)).
\]
Here $m\le160R\sqrt z+58H$ by $R^{3/2}=a^{3/2}H$, and $\sqrt z\log(1/z)\le1$. Also $z\ge1/(4R)$ and $H\log(4R)\le4R$ since $\log(4R)\le2H$ and $H^{4/3}e^{1-H}\le2$ by differentiation. Hence the display is at most $220R\log(8y)+800R$. As $J_M\le1/(32y)$, the product after $K$ factors is bounded by $e^{-80H}/y$. On every tail point above $t$ we thus have
\[
 x P(x)^2\le 10^{-14} E(x)^2/(p a^3).
\]
Since $2Z+\lambda_2\le6Z$, (2) and (4) finish the probability estimate. The degree is bounded by (3), using $M-1<8\sqrt p$, $K\le8001R$ and $H\le R$.

For $p\varepsilon\le1$ we have $\sqrt p\,R=F$ and $D=\min(p,\sqrt{pL})$. Otherwise $p>2$, $R=1$ and $\min(p,\sqrt{pL})\ge\sqrt p$, so taking the cheaper of (3) and the spectral algorithm gives the claimed cost. This proves both upper bounds with no boosting or error estimation oracle.

## 5. Adaptive lower bound at the polynomial scale

Zero products cannot suffice, even for the two coordinate rank-one projectors, since each forces a different line exactly. A hard symmetric positive semidefinite input of size $d\le n$ may be zero padded. Project the output onto the active coordinates and normalize (choose any active unit vector if the projection is zero). The active residual covariance $A(I-zz^T)A^T$ can only decrease in positive semidefinite order under this normalization. All padded queries can be simulated by truncation. This proves monotonicity for unrestricted algorithms. The argument works also for indefinite symmetric inputs.

Take $\eta=10^{-10}$ and $d=\lfloor\eta\min(n,B)\rfloor$. For $d<1000$ the zero-query observation suffices with the stated constant. Otherwise sample $X=d^{-1/2}G$ with $G$ standard Gaussian of size $d$ by $d-1$. Write $W=XX^T$ and use $A=I-W/128$. Because $A$ is symmetric both oracles are equivalent to $W$. Write $\mu$ for the least positive eigenvalue of $W$, and $\nu$ for the least eigenvalue on the compression to the output hyperplane. We show for every algorithm with $q\le d/40$ that with probability above 0.01,
\[
 \|W\|\le64,\quad \mu\ge .09/d^2,\quad \nu\le .072/d^2,        \tag{5}
\]
together with the tail estimate below. The seed can be fixed throughout.

**Fresh square block.** Remove dependent queries, orthogonalize new ones, and complete to the budget using extra orthogonal queries if needed. This is equivalent because previously answered components cost nothing. In coordinates starting with the queries, after $q$ steps one can rotate the latent columns to write
\[
 X=\begin{pmatrix}T&0\\ C&J\end{pmatrix},
\]
where $T,C$ are known from the transcript and $J$ is fresh independent Gaussian with entry variance $1/d$. To see this inductively, rotate the remaining rows to place the next query first. Conditional on the past, the hidden entries remain independent normals by orthogonal invariance. Rotate the first hidden row to its norm in the first hidden column. The remaining rows are still independent isotropic Gaussians conditional on that row, so revealing their first column preserves independence of the rest. The answer after subtracting known columns gives the squared norm and its product with that first column, determining both since the norm is positive almost surely. This proves the induction, with deterministic measurable completions by Gram-Schmidt. The base case has no exposed columns.

Choose measurably from this transcript $h=d-1-q\ge .95d$ orthonormal vectors in the output hyperplane perpendicular also to the first $q$ exposed columns, possible by dimension. Their bottom-coordinate matrix $U$ is a contraction. Restricting $X^T$ to these vectors gives just $J^TU$ after deleting the known zero rows. Conditionally it has law $d^{-1/2}G_h(U^TU)^{1/2}$ with $G_h$ standard square Gaussian. Thus $\nu\le s_{\min}(G_h)^2/d$ in this coupling, by comparing the product times its transpose.

**Elementary small-value probability.** Write $G_h=[Y,b]$. Let $\beta=(Y^TY)^{-1}Y^Tb$ and let $N$ be the signed residual along a unit normal to $Y$. Then $N$ is standard normal independent of $Y,\beta$ and
\[
 s_{\min}(G_h)^2\le N^2/(1+\|\beta\|^2),\qquad
 \|\beta\|^2\ \stackrel{\rm law}{=}\ \chi^2_{h-1}/\chi^2_2
\]
with independent chi-squares. Indeed test $(-\beta,1)$ for the first bound. Conditionally $\beta$ has covariance $(Y^TY)^{-1}$ and is centered Gaussian. Represent its squared length by $g^T(Y^TY)^{-1}g$ with fresh standard $g$. Rotate the column coordinates to align $g$ with the first axis. The first inverse diagonal entry equals the reciprocal squared distance of the first column to the others by the Schur complement, giving two remaining Gaussian coordinates. This proves the law. On $|N|\le.15$, numerator at least $.75h$ in the ratio and denominator at most $2.25$, we have $s_{\min}^2\le.0675/h<.072/d$. Its probability exceeds
\[
 .118\cdot .67\cdot .96>.075.
\]
Use the minimum density on $[-.15,.15]$, the exponential law of $\chi^2_2$, and Chebyshev with failure $2(h-1)/(.25h-1)^2<.04$ respectively.

**Global spectrum.** For $G$ of size $d$ by $d-1$, $S=G^TG$ has density proportional to $e^{-\operatorname{tr} S/2}$ on the positive definite cone. For completeness, successive orthogonalization gives an upper triangular factor $R_0$ with independent standard normal off-diagonals and diagonal chi variables with $d-i+1$ degrees of freedom in position $i$. This follows by conditioning on preceding columns and splitting each new Gaussian into orthogonal coordinates. The map $S=R_0^TR_0$ has Jacobian $2^{d-1}\prod_i (R_0)_{ii}^{d-i}$, obtained one column at a time from the preceding triangular block and the last diagonal derivative. The powers cancel the chi densities. Translating the cone by $.09 I/d$ now gives $\Pr(\mu<.09/d^2)=1-e^{-.045(d-1)/d}<.045$. Also $\Pr(\|W\|>64)<.001$. Indeed two $1/4$-nets of the unit spheres have sizes at most $9^d$ each by packing disjoint radius $1/8$ balls in a radius $9/8$ ball. Approximating both singular vectors loses at most half the norm. The Gaussian union bound is $2\cdot9^{2d}e^{-8d}$.

**Tail.** For finite $p$ set $u=p/d^2$ and let $r=\min(d-1,\lceil1/\sqrt u\rceil)$. Delete $r$ columns from $X$ to obtain $Y_0$. The expected inverse trace of $Y_0^TY_0$ is $(d-1-r)d/r$ by the same column-distance argument (a $\chi^2_{r+2}$ reciprocal has mean $1/r$ by integrating its density). Use zero for an empty matrix. Except with probability at most .005 the trace is at most $200d^2/r$. For eigenvalues $w_j$ of $X^TX$ in increasing order, the $j$th eigenvalue of $Y_0^TY_0$ in increasing order is at most $w_{j+r}$ by min-max. On (5), using $1-z\le e^{-z}$, $e^{-z}\le 1/z$ for positive $z$, and $w_j\ge.09/d^2$, the optimal power obeys
\[
 Z=\sum_j(1-w_j/128)^p
 \le e^{-.08u/128}\left(r+\frac{9\cdot128\cdot200}{u r}\right)
 \le 3\cdot10^5(1+u^{-1/2})e^{-.08u/128}.                  \tag{6}
\]
In the empty case omit the fraction throughout, otherwise $ur\ge\sqrt u$. We used $w_j-.08/d^2\ge w_j/9$. The total probability of (5) with this estimate exceeds $.075-.045-.001-.005>.01$. No independence between the global and conditional events is needed.

**Failure.** On (5), the top singular value is one, the second is at most $1-.09/(128d^2)$ and the residual spectral norm is at least $1-.072/(128d^2)$ by testing a minimizing vector for $\nu$. Since $\varepsilon d^2\le\eta^2$, this forbids spectral success. For finite $p$ all other residual powers dominate the corresponding optimal ones by interlacing. The first excess is at least
\[
 e^{-.073u/128}(1-e^{-.017u/128})
\]
by $\log(1-z)\ge-z/(1-z)$ and the exponential upper bound on the optimal first term. Dividing by (6) gives relative excess at least
\[
 10^{-10}\min(1,u^{3/2}) e^{.00005u},
\]
using $1-e^{-.017u/128}\ge .00013\min(u,1)$. For $u\le1$ the allowed excess is at most $2p\varepsilon\le2\eta^3 u^{3/2}$ because $d^3\varepsilon/\sqrt p\le\eta^3$. For $u\ge1$ it is at most $\eta^2 u e^{\eta^2 u}$, strictly smaller since $u e^{-.00004u}\le 25000$. Averaging over seeds contradicts a pointwise 0.99 guarantee. This proves the $\min(n,B)$ term, since $d/40\ge\eta\min(n,B)/80$ in the nontrivial branch.


## 6. A weighted interpolation test

Use $q\ge1$ and a symmetric diagonal matrix in hidden orthonormal coordinates. Put one eigenvalue $\sigma=e^{2g}$, $0<g\le1.5$, followed by nodes
\[
 b_j=(1+\cos(j\pi/q))/2,\qquad 0\le j\le q
\]
of multiplicities $m_j$. Pad with zeros if needed. Set $\tau=e^g$. A unit vector $v$ attaining residual spectral norm at most $\tau$ must satisfy
\[
 |v_*|^2\ \ge\ \sum_{j=0}^q \frac{\sigma^2-\tau^2}{\tau^2-b_j^2}\|v_j\|^2.         \tag{7}
\]
Indeed $v_*\ne0$ or the spike survives. For a test vector in $v^\perp$, choose arbitrary node components $z_j$ and spike coordinate $-\sum_j v_j^T z_j/v_*$. The Rayleigh inequality on that hyperplane gives (7) by taking $z_j=v_j/(\tau^2-b_j^2)$. The zero-sum case is immediate.

Let $\ell_j$ denote the cardinal interpolation coefficients at $\sigma$ for these nodes. Put $\theta=\operatorname{arcosh}(2\sigma-1)$, $y=2\sigma-1$, $t_j=2b_j-1$. Then
\[
 \theta\le 12\sqrt g,\qquad
 w_j:=\ell_j^2\frac{\tau^2-b_j^2}{\sigma^2-\tau^2}
 \le \frac{10^5 e^{2q\theta}}{(j+1)^2}.                        \tag{8}
\]
Indeed $y-1\le 26g$ by convexity on $[0,1.5]$ and $\cosh\theta\ge1+\theta^2/2$. For the cardinal polynomial use $(y^2-1)T_q'(y)$, which vanishes simply at the nodes. Its derivative there has magnitude $q^2$ inside and $2q^2$ at the endpoints by the cosine identity. Hence
\[
 |\ell_j|\le\frac{\sqrt{y^2-1}\sinh(q\theta)}{q(y-t_j)}.
\]
At $j=0$ use also $|\ell_0|\le T_q(y)$ because the signs alternate as $(-1)^j$ by the product formula and $T_q(t_j)=(-1)^j$. The weight ratio at zero is $e^{-2g}$. Elsewhere the ratio is at most $(\sigma-b_j)/(\sigma-\tau)\le(y-t_j)/(2g)$, $y^2-1\le1100g$, and $1-t_j\ge2j^2/q^2$ by concavity of sine on the first quadrant. This proves (8).

Take $s$ independent standard Gaussian starts in these coordinates. For any vector in the span of their powers of degrees $0,\ldots,q$, the spike and node coordinates have form
\[
 v_*=\xi^T P(\sigma),\qquad v_j=G_j P(b_j)
\]
for a vector polynomial of degree at most $q$. Here $\xi$ is standard Gaussian in dimension $s$, and the $G_j$ are independent $m_j$ by $s$ standard Gaussian matrices independent of $\xi$. With $m_j\ge s+2$, weighted Cauchy-Schwarz after interpolation yields
\[
 |v_*|^2\le
 \left(\sum_j w_j\,\xi^T(G_j^TG_j)^{-1}\xi\right)
 \sum_j\frac{\sigma^2-\tau^2}{\tau^2-b_j^2}\|v_j\|^2.
\]
This holds simultaneously for all coefficients. If (7) holds with $v_*\ne0$, the parenthesis must be at least one. Its expectation, by the column-distance calculation of Section 5, is
\[
 \sum_j w_j\,s/(m_j-s-1).                                    \tag{9}
\]
This bounds the probability of *any* successful vector by Markov.

**Adaptive lifting.** Randomly conjugate the diagonal matrix by a Haar orthogonal map from hidden to physical coordinates. For arbitrary $q$ adaptive products it suffices to take $s=q+1$. Here is a coupling. Fix the algorithm seed. Maintain the isometry on the span of previous queries and replies in hidden coordinates and their physical images. Conditional on it, the remaining map is uniform between the orthogonal complements. Initially this is the defining Haar law. For the next query, its known projection has known preimage. Its orthogonal component has a uniform preimage at the prescribed length, obtained by projecting a fresh independent hidden Gaussian off the known span and rescaling. If zero, use zero. Extend the isometry by this pair. Multiply the hidden query by the diagonal. Map its new perpendicular component to a uniform physical direction of the same length and extend again. Each extension leaves a uniform complement by rotational invariance under the stabilizer of the exposed vectors, which also proves induction for adaptive choices. At dimension zero there is no new component. After $i$ replies the hidden span lies in powers through $i$ of the first $i$ Gaussian starts, by induction since projection subtracts only known vectors. Expose the output as one final query without a reply, giving the assertion. A zero start cannot generate a unit output in its power span. For the one-start theorem, any fixed nonzero start under Haar rotation is distributed as a rescaled Gaussian, so $s=1$ suffices regardless of coefficient selection.

## 7. The dimension logarithm

Take $1/\infty=0$ in logarithmic ratios. Let $d=n$ at infinity or when $\log n\le p$, and otherwise $d=\lfloor e^p\rfloor$. Use $g=\varepsilon+(\log d)/p$ with the fraction zero at infinity. The hard spectrum has at most $d-1$ nonzero tail entries bounded by one. Finite success implies spectral residual at most $(1+\varepsilon)d^{1/p}\le\tau$ and spectral success does too. Directly
\[
 D\le 4(\log d)/\sqrt g.
\]
Indeed for $d=n$ use $L\le 2.45\log n$ and $\sqrt{a+b}\le\sqrt2\max(\sqrt a,\sqrt b)$, and for $d<n$ use $\log\lfloor e^p\rfloor\ge p/2$ and $g\le1.5$. Also $D\le p$ in the latter case.

For $d<e^{100}$ the unit bound gives at least $e^{-101}\min(n,D)$, since either $n=d$ or $p<101$. Otherwise take any integer $1\le q\le10^{-10}\min(\sqrt n,D)$ for the adaptive case, or $1\le q\le10^{-10}\min(n,D)$ for one start. In the former, $q\le10^{-10}\sqrt d$ even when $d<n$, by $D\le p\le 2\log d\le\sqrt d$. In the latter $q\le10^{-10}d$. Let $S_q=\sum_{j=0}^q 1/(j+1)$ and choose
\[
 m_j=s+2+\left\lfloor \frac{d}{4 S_q(j+1)}\right\rfloor.
\]
Including the spike takes at most $1+(q+1)(s+2)+d/4\le d$ in both cases. Orient the entire padded matrix by Haar conjugation. Then (9) is bounded by
\[
 4\cdot10^5 e^{2q\theta} s S_q^2/d
 \le 4\cdot10^5 d^{.001-1/2}(1+\log d)^2<.01.
\]
Here $s\le\sqrt d$, $2q\theta\le96\cdot10^{-10}\log d$ and the last bound decreases for $\log d\ge100$. If no positive integer fits, the unit bound suffices. This proves the remaining part of Theorem A and the $D$ term of Theorem K, in each case with constant at least $e^{-101}$.

## 8. The extra logarithm for one start

It remains to lower bound $\min(n,F)$ for one start when $p\varepsilon<1$. Now $F=\sqrt p\,a H^{2/3}$ and $D\ge\sqrt p$. If $a<e^{160}$, $F\le e^{166}D$, so Section 7 suffices. If $n<e^{160}$ use one product as a lower bound. Otherwise let $A_0=\min(a,n)\ge e^{160}$, take $s=1$, and take any
\[
 1\le q\le10^{-10}\min(n,F),\quad
 m_j=4+\left\lfloor\sqrt{A_0}/(j+1)^2\right\rfloor,\quad
 g=100\varepsilon(1+q/\sqrt p+\sqrt{A_0}).
\]
The dimension used is at most $1+4(q+1)+2\sqrt{A_0}\le n$. Again use a Haar orientation on all $n$ coordinates. Since $1-b_j\ge j^2/q^2$, monotone integral comparison gives
\[
 Z=\sum_j m_j b_j^p\le 4(1+q/\sqrt p)+2\sqrt{A_0}.
\]
In this section the spike is unnormalized. We have $pg\le 300 H^{2/3}/a^2<1$, using $p\varepsilon=a^{-3}$. By interlacing, residual power exceeds the optimum by at least the top residual singular value to the power $p$ minus one. Thus success forces that first power to be at most $1+2p\varepsilon Z\le e^{pg}$, proving the necessary spectral test.

For clarity, $2q\theta\le .001\log A_0$. When $n\ge a$ this follows from $q\sqrt g\le10^{-10}\sqrt{300}\, H$ and $H\le2\log a$. When $n<a$ use $g\le300 n/a^3$ and $q\le10^{-10}n$ instead. For $r=j+1$, $1/(m_j-2)\le\min(1,r^2/\sqrt{A_0})$. Splitting at $\lfloor A_0^{1/4}\rfloor$ bounds the sum of $r^{-2}/(m_j-2)$ by $3A_0^{-1/4}$, by comparison to the integral of $x^{-2}$. Consequently (9) is at most $3\cdot10^5 A_0^{.001-1/4}<.01$. This completes Theorem K.

Replacing $s=1$ here by $q+1$ would require adding order $q^2$ dimensions and many more near-top singular values. That changes $Z$ and the necessary spike size. This is precisely where this proof fails to give the same logarithmic factor in Theorem A.


## 9. Reproduction and limits

Run `python3 -IB verify.py` in this directory. The deterministic replay uses only the standard library. The reference run reports 39,529 finite checks in 37 groups. Both `-O` and `-OO` must exit with status 1 before any test. Rational arithmetic checks polynomial recurrences and interpolation. Floating-point checks independently diagonalize compressions, run alternating Krylov queries, evaluate the filters in log scale, check the edge and heat estimates, reconstruct adaptive Gaussian factor columns, complete partial isometries, replay adaptive replies, and test the resulting span inclusions. The large-parameter checks evaluate scalar bounds without allocating exponentially large matrices.

These checks can falsify individual estimates or implementation choices. They do not prove a distributional identity, a continuum inequality, a success probability, or an unrestricted lower bound. Those claims depend on the arguments above. No independent peer review or formal verification has been performed.

