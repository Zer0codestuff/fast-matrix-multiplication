# Spectral rank-k queries with selective products and finite spectra

Research draft. Partial result for RA-14. All logarithms are natural. The arithmetic model is exact, with measurable choices and independent real randomness. No conditioning or finite precision guarantee is implicit.

## 1. Results and attribution

Let $N=\min(m,n)$, $1\le k<N$, $0<\varepsilon<1/2$, and write
\[
 s=\sqrt\varepsilon,\quad X=N/k,\quad L=\log(eX),\quad y=Xs,\qquad
 F=(k/s)\log(1+y),\quad U=\min(N,kL/s).
\]
Each product with the input or its transpose costs one. Success means a rank-$k$ orthoprojector $P$ on the right with $\|A(I-P)\|\le(1+\varepsilon)\sigma_{k+1}(A)$ in operator norm. A basis and a projector are interchangeable. The optimum is $\sigma_{k+1}$ by the singular value decomposition and dimension counting on the first $k+1$ right singular vectors.

**Theorem 1 (unrestricted, explicit version of Holden v5).** For success probability at least .99 on every input,
\[
 \max(k,e^{-1100} F)\ \le Q^*_\infty\le \min(N,10^5 U).
\]
In particular $F\ge(\log 2)\min(N,k/s)$. The estimate is sharp to universal factors for $y\le 1$ and for $s\ge X^{-1/2}$, as well as for bounded $X$. More generally a fixed positive power lower bound $y\ge X^a$ suffices with constants depending on $a$. Indeed $\log(1+y)/y$ decreases and $\log(1+y)\ge a\log X$ in the last case. This rules out a general additive rank plus dimension logarithm, even for constant accuracy as $k=X\to\infty$.

**Theorem 2 (selective products, determinant bound).** Count an innovation on a symmetric input whenever the next query lies outside the span of earlier queries and replies. The output is unrestricted. In square dimension $N$, for any integer $h\ge0$, let $B=h+k$. If
\[
 q<e^{-1200}\min\{N/B,kL/s\},                                      \tag{1}
\]
there is a law of symmetric inputs on which the probability of success **and** at most $h$ innovations is at most $1/4$. In the main range $X\ge e^{1000}, B\le X^{.01}$ the constant in (1) can be replaced by $10^{-6}$. The determinant argument charges one degree per individual product across all $k$ directions, even with arbitrary data-dependent mixing and unequal depths. Thus in the range $BkL/s\le N$ the logarithmic lower bound holds for this selective class. For example take $h=1024k$, $k\to\infty$ with $\log k=o(\log X)$ and $s=2048 k L/X$. The bound is of order $N/k$, versus the unrestricted bound of order $N\log(kL)/(kL)$ and the earlier degree-$q$ innovation test of order at most $N/k^2$ here. The Gaussian upper algorithm below uses at most $512k$ innovations on square symmetric inputs in its sketch branch. The square lower result transfers to padded inputs if innovations are counted in the active square simulation. In fact projecting a dependent query onto the active coordinates preserves its linear dependence on earlier projected queries and replies.

**Theorem 3 (fully charged blocks, Holden v6 rate).** The optimal budget in a deterministic-width fully charged block model is $\Theta(U)$. On square symmetric inputs, start with an input-independent frame of width $b$, and allow $d$ rounds, charging $b$ per round, with products on vectors in the initial span plus earlier rounds' replies. Outputs may be arbitrary. The lower bound even allows all powers through $d$ of every start as information. We give a short proof allowing any width, including $b<k$. The analogous rectangular statement uses alternating products starting on the smaller side and the same restriction on the active square simulation. The exact column or row cap is included. This is a separate model from Theorem 2.

**Theorem 4 (compressed evaluation on finite spectra).** Let $D$ bound the number of distinct eigenvalues, including zero if present, of the smaller normal matrix. Given this bound, uniformly on the promised class there is an exact-arithmetic algorithm using at most
\[
 \min\{N,\ 10^4(D+k\log(100k))\}
\]
products with success at least .99. With the multiplicity profile known in sorted order the second cost is at most $10(D+k)$, also valid without that information if the largest singular value has multiplicity at least $k$ under a promise. The values themselves need not be known. Without a supplied bound one can use the actual count in the second cost and $2N$ in place of $N$ in the cap. A single sequence evaluates several different divided differences, with coefficients chosen at very different scales. This gives an explicit fast algorithm on certain nodal hard inputs for prefix arguments. It does not improve the worst-case $D=N$ bound. Section 7 also gives a matching regime for the flat leading plateau promise.

**Theorem 5 (same-promise separation).** Suppose $N\ge2k$, $2\le D\le N$. Restrict to at most $D$ distinct squared singular values on the smaller side and largest singular value of multiplicity at least $k$. The optimal fully charged block cost on this class is
\[
 \Theta(\min\{U,kD\}).
\]
For $s\le k/D$ the unrestricted cost is $\Theta(D+k)$. In particular $N=k^3$, $D=k^2$, $s=k^{-2}$ give costs $\Theta(k^3)$ and $\Theta(k^2)$ on exactly the same class. The faster algorithm uses at most $4k+2$ innovations on square symmetric inputs. More generally, if $X\ge e^{1000}$, $1025k\le X^{.01}$ and $D\le N/(1025k)$, then for **every** $s$ the optimal cost with at most $1024k$ innovations on square symmetric inputs is
\[
 \Theta\big(k+\min\{D,kL/s\}\big).
\]
The proof in Section 8 combines the determinant and divided-difference arguments. These statements concern a promise on the input, without any promise that the algorithm knows the distinct values.

### Prior results checked

* The [RA-14 catalog](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/randomized-and-low-rank-approximation/RA-14/README.md) poses the square problem. [Musco and Musco, Theorem 1 and Algorithm 2](https://arxiv.org/pdf/1504.05477) give the block Krylov $O(\log(\text{dimension})/s)$ iteration scale. [Bakshi and Narayanan, Question 1.10 and Theorem 1.1](https://arxiv.org/html/2304.03191v1) discuss growing rank and the rank-one obstruction. The rank-one proof uses sufficiently large dimension, in particular $\Omega(\varepsilon^{-2.01})$ in the block argument.
* [Zhang et al., v2, Theorem 3.1 (6)](https://arxiv.org/html/2609.35840v2#S3) establish the unrestricted rectangular polynomial rate $\min(N,k/s)$ at confidence $2/3$ for sufficiently small $\varepsilon$, allowing polylogarithms above. Exact rank recovery already extends that lower rate qualitatively to the remaining accuracies. Their rectangular Gaussian completion motivates the conditioning below.
* [Holden v5, Theorem 1.1 and Appendix B](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/holden-ra14-v5-2026-09-13/report.tex) already gives the stronger square $F,U$ bracket and the dimension-sensitive upper bound. [Holden v6, Theorem 2.2](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/holden-ra14-v6-2026-09-13/report.tex) gives the full-block characterization. We reproduce those rates with a Gaussian proof of the posterior estimate, an elementary least singular value estimate, a simpler flat-spike postprocessor and one common oversampled block. No rate priority is claimed for Theorems 1 or 3.
* [Holden, September 14, Sections 5 to 7](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/holden-further-2026-09-14/RA-14/manuscript.tex) controls a joint event with a bounded innovation count via a full prefix, with an exponential in $qs$. Theorem 2 uses an exponential in $qs/k$ after taking a determinant root, retaining a dimension condition. Our local [RA-15 proof](../../../results/ra15-schatten-to-spectral-two-scale-and-adaptive-obstructions/PROOF.md), Sections 5 to 7, uses weighted interpolation for one output. Its rank-one adaptive spectral lower bound is weaker than v5 in part of the transition. The selective argument below needs simultaneous output columns. Theorem 4 uses the actual query sequence, without granting a full prefix.

## 2. Elementary reductions and upper bound

Padding a symmetric $N$-square hard input by zeros costs no extra products. Truncate each query and pad the reply. Project the output columns onto the active coordinates and extend their span to dimension $k$ there. Every active vector perpendicular to the extended span was perpendicular to the original output after padding, so success passes to the simulation. For the upper bound use $M=A^TA$ if $n\le m$ and $M=AA^T$ otherwise. A product costs two. In the latter case a left basis $Z$ gives a right basis containing the range of $A^TZ$ at cost $k$, extending if necessary. On its orthogonal complement $Ax$ is perpendicular to $Z$, so the residual bound transfers. Reading the smaller number of rows or columns costs $N$.

Exactly $k$ queries suffice and are necessary under the rank-at-most-$k$ promise. Use $k$ Gaussian inputs to $A^T$ for sufficiency. For necessity use the symmetric input $GG^T$ of size $N$ with $G$ standard Gaussian of size $N$ by $k$. After $t<k$ independent queries, the Schur completion proved in Section 3 (with factor width $k$) writes the range as the sum of the $t$ known independent columns and the embedding of a fresh Gaussian $(k-t)$-plane in the last $N-t$ coordinates. The known columns project invertibly to the first $t$ coordinates. A transcript-determined $k$-plane containing them intersects the last coordinates in dimension $k-t<N-t$ and therefore contains the fresh plane with probability zero. Remove redundant queries and average over the seed. This also supplies a symmetric rank law for use below.

Here and below a sphere in dimension $a$ has an $\eta$-net of size $(1+2/\eta)^a$ by packing disjoint balls of radius $\eta/2$. For a Gaussian $\Omega$ of width $b=256(k+1)\le N$, partition its rows in an eigenbasis after $r=k$ or $k+1$. With probability at least .999 both splits have full top row rank and
\[
 \|\Omega_2\Omega_1^\dagger\|\le\sqrt{N/k}.
\]
Indeed on a $1/8$-net in dimension $r$ the top transpose has norms between $.75\sqrt b$ and $1.25\sqrt b$ except with probability $2\cdot17^r e^{-b/20}$ by the chi-square Chernoff bound $\exp[-b(u-1-\log u)/2]$ for the relevant one-sided squared ratio $u$. This follows by optimizing the Gaussian integral $(1-2t)^{-b/2}$. Net approximation gives upper and lower bounds $10\sqrt b/7,4\sqrt b/7$. Nets on both sides bound the lower block norm by $(4/3)\sqrt{20N}$ except with probability $2\cdot17^{2N}e^{-10N}$, using scalar Gaussian tails and a loss of at most a quarter of the norm. These bounds imply the claim.

Use exact recovery if $b>N$ or $1/s\ge X$. Otherwise generate the block through degree $2d+1$ in $M$, $d=\lceil 20 L/s\rceil$. Put $\delta=\varepsilon/4$, $c=\lambda_{k+1}(M)$ in decreasing order, and compute the $(k+1)$st Ritz value $\mu$ on the space through degree $d$. It lies in $[(1-\delta)c,c]$. For $c>0$ put $t=(1-\delta)c$ and use the witness $\pi(z)=T_d(2z/t-1)$, where $T_d(\cos u)=\cos(du)$ and $T_d(\cosh u)=\cosh(du)$ by the same recurrence. On $[0,t]$ its modulus is at most one, and above $c$ it is increasing with
\[
 \pi(c)^2\ge e^{4d\sqrt\delta}/4\ge X/\delta
\]
by $2\operatorname{atanh}\sqrt\delta\ge2\sqrt\delta$ and $1/\varepsilon<X^2$. The graph $\pi(M)\Omega\Omega_1^\dagger\pi(\Lambda_1)^{-1}$ has identity top block for $r=k+1$. In its quadratic form for $M-tI$, those top rows contribute at least $\delta c I$, the rows below $t$ cost at most $tX/\pi(c)^2$, and all others are nonnegative. Min-max proves the lower bound and compression gives the upper one. If $c=0$, $M\Omega$ spans the range almost surely. Thus $\mu=0$ permits exact completion.

Set $a=\mu/(1-\delta)$ in the positive case, $H=T_d(2M/a-I)$, $Q=\operatorname{orth}(H\Omega)$. Return the top $k$ right singular directions of $Q^TH$, completing if necessary. Both $H\Omega$ and $HQ$ use the same stored powers. The tail of $H$ after the first $k$ eigen-coordinates has norm at most one. Approximating $H$ by $H\Omega\Omega_1^\dagger[I\ 0]$ in this basis gives $\|(I-QQ^T)H\|^2\le 1+X$. Also $\sigma_{k+1}(Q^TH)\le1$. Hence $\|Hz\|^2\le R^2=2+X$ on unit vectors perpendicular to the output. For $v\ge0$,
\[
 v\le 1+\delta+(\delta/R^2)T_d(2v-1)^2 .
\]
Above $1+\delta$ the squared polynomial divided by $v$ increases, since $xT_d'(x)/T_d(x)=d\coth u\tanh(du)\ge1$ at $x=\cosh u>1$. At the threshold the square is at least $e^{2d\sqrt\delta}/4\ge(1+\delta)R^2/\delta$ by $2\operatorname{arsinh}\sqrt\delta\ge\sqrt\delta$. Below it the bound is immediate. Functional calculus now gives $z^TMz\le(1+2\delta)c/(1-\delta)\le(1+\varepsilon)^2 c$. The cost $2b(2d+1)+k$ fits the stated bound. Choose the exact cap whenever cheaper. On square symmetric inputs all requests after the initial block can be taken from earlier replies. In case of any zero-probability breakdown choose a fixed frame. For $b>N$ we have $X<512$, so even full recovery fits the stated bound.

## 3. A Gaussian proof of the unrestricted information bound

Work in dimension $N$ and put $r=N-k$. Start with $H=XX^T$ for a standard $N$ by $r$ Gaussian matrix $X$ (only in this section $X$ also denotes a matrix). Tilt its distribution by the product of its positive eigenvalues to the power $\nu/2$, normalized to integrate to one, with $\nu$ a positive integer. Its positive spectrum is that of $G^TG$ with $G$ standard of size $(N+\nu)$ by $r$. Indeed the Gram density for $p$ rows is proportional to $\det(W)^{(p-r-1)/2}e^{-\operatorname{tr} W/2}$ on the positive cone. Gram-Schmidt gives independent standard upper off-diagonals and diagonal chi variables with $p-i+1$ degrees of freedom in the triangular factor $R$. The map $R\mapsto R^TR$ has Jacobian $2^r\prod_i R_{ii}^{r-i+1}$ by triangular column elimination. This proves the density and tilt. Left invariance gives uniform orientation.

Fix the seed. Products on $I-H/a$ and $H$ simulate each other at known $a$. Remove dependent requests, orthogonalize and pad to a deterministic budget. After $t<r$ queries start coordinates with the query frame $V$. In the untilted law,
\[
 H=\begin{pmatrix}J&B^T\\B&BJ^{-1}B^T+S\end{pmatrix},\qquad S=YY^T
\]
where $J\succ0,B$ are known and $Y$ is fresh standard of size $(N-t)$ by $(r-t)$. Induct by rotating the next predictable remaining direction to row one, rotating that row of the hidden factor to its length times the first latent coordinate, and revealing the first column via the pivot and its cross products. Conditional on the first row the remaining rows are isotropic and independent, so the unused columns stay fresh. All completions can be chosen by coordinate Gram-Schmidt. Absolute continuity preserves nonsingularity.

Set $p=N-t$, $K=BJ^{-2}B^T$, let $Q$ be a uniform choice of frame of $\ker S$, and put $C=Q^TKQ$. The full kernel has frame
\[
 U_0=\binom{-J^{-1}B^TQ}{Q}(I+C)^{-1/2}.
\]
The product of positive eigenvalues factors as $\det J\,\operatorname{pdet}S\,\det(I+C)$. To see this, write $H=L_0\operatorname{diag}(J,S)L_0^T$ with unit lower block triangular factor having lower left block $BJ^{-1}$. Compare coefficients of $z^k$ in $\det(H+zI)$ after pulling out $L_0,L_0^T$. The remaining null block of $L_0^{-1}L_0^{-T}$ compresses to $I+C$. Thus conditional on the transcript under the tilt the density of $Q$ relative to Haar is proportional to $\det(I+C)^{\nu/2}$, since the base positive spectrum is independent of its kernel.

Here is a short replacement for the Grassmann calculation. For $\beta=1+\nu/k$ and $p>k+1$,
\[
 {\mathbb E}\,Q(I+\beta C)^{-1}Q^T\preceq
 \frac{2k}{p-k-1}I.                                           \tag{2}
\]
In an eigenbasis of $K$ take a standard Gaussian $Z$ of size $p$ by $k$ reweighted by $\det D^{\nu/2}$, with $D=Z^T(I+K)Z$, $E=Z^T(I+\beta K)Z$. In the polar decomposition $Z=QR$, $R$ positive definite, $Q$ has the required density independently of $R$, and $R^2$ is a Gram matrix with $p+\nu$ rows by the same tilt. Its mean inverse is $I/(p+\nu-k-1)$ by sign symmetry and the Schur complement. Indeed the reciprocal of an inverse diagonal is squared column distance to the other columns, a chi-square with $p+\nu-k+1$ degrees of freedom, whose reciprocal mean follows by integrating the gamma density.

Write $z=Z^Te_i$, $\kappa=K_{ii}$ and $a=Q^Te_i$. Gaussian integration by parts in row $i$ with field $E^{-1}z$ gives
\[
 \mathbb E z^TE^{-1}z\le\mathbb E\big[\operatorname{tr}E^{-1}
       +\nu(1+\kappa)z^TE^{-1}D^{-1}z\big].
\]
The omitted divergence terms are $-(1+\beta\kappa)[(z^TE^{-1}z)\operatorname{tr} E^{-1}+z^TE^{-2}z]$. The log weight contributes the displayed score. For rigor, first replace both inverses and the weight matrices by their regularizations with $\rho I$, $0<\rho\le1$. The inverse traces are dominated by $\operatorname{tr}(Z^TZ)^{-1}$ and both inverse-vector norms by its square root, since $zz^T\preceq Z^TZ$. The weight is bounded by a fixed polynomial in $1+\|Z\|$ for fixed $K,\nu$. Integrability follows from the untilted inverse mean and Gaussian decay, absorbing the polynomial into a Gaussian with doubled variance. Dominated convergence applies.

Average over $R$ first. With $F_0=(I+\beta C)^{-1}$, the trace contributes at most $k/(p+\nu-k-1)$, and the score numerator after the same denominator is removed is
\[
 \nu(1+\kappa)a^TF_0(I+C)^{-1}a
 \le \nu a^TF_0 a+\nu/\beta .
\]
For the $\kappa$ part use $\kappa aa^T\preceq C$ and the rank-one norm bound $\|F_0(I+C)^{-1}C\|\le1/\beta$. Moving the first term to the left gives
\[
 \mathbb E\,Q(I+\beta C)^{-1}Q^T\preceq 2kI/(p-k-1).               \tag{3}
\]
Sign flips kill the off-diagonal entries. We use (3) throughout.

For $\alpha=\nu/k$ set $\Phi_t=\log\det(I+\alpha U_0^TP_VU_0)$. Appending the predictable orthogonal unit vector $v$ in remaining coordinates increases it by
\[
 \log(1+\alpha v^TQ(I+(1+\alpha)C)^{-1}Q^Tv)
\]
by the graph formula and rank-one determinant lemma. Hence for $k\le N/8$, $N\ge8$, $T\le N/4$,
\[
 \mathbb E\Phi_T\le 4\nu T/N.                                       \tag{4}
\]
This holds for arbitrary adaptivity and after seed averaging.

## 4. Explicit spectral separation and conclusion

For $X=N/k>e^{500}$ we show a distribution with success probability at most $1/4$ for every algorithm with $q<e^{-1100} F$. Smaller $X$ is handled by the rank law. Append the output columns as charged queries and include any filtering specified below. All logarithms of determinants are nonnegative.

If $s\ge e^{-1000}$ take $\nu=4095N$, $A=I-H/(4096N)$. With failure below .001 all positive eigenvalues of $H/(4096N)$ lie in $[3/4,5/4]$ by the chi-square bound $2e^{-4096N/512}$ at relative deviation $1/8$ and a $1/4$-net of size $9^r$ for the symmetric quadratic form (loss at most half its norm). Success implies $U_0^TP_VU_0\succeq(55/64)I$ since the residual is at most $3/8$ and $U_0^TA=U_0^T$. Thus $\Phi_T\ge k\log X$ there. Here $T=q+k\le e^{-100} k L+k$. To ensure that the appended $k$ queries are negligible even when $\log X$ is only 500, use instead the rank law whenever $L\le10^7$ in this branch, since $e^{-1100} F\le e^{-100} kL<k$. Otherwise $T<N/4$ and (4) bounds success by $.001+4\cdot4095\,T/(k\log X)<1/4$.

For $s<e^{-1000}$ put $\nu=\lceil e^{400}\max(k,Ns)\rceil\le N$, $a=256N$, $A=I-H/a$. Except with probability below .002,
\[
 \|H\|\le 128N,\qquad \lambda_{\min}^+(H)\ge e^{-40}(k+\nu)^2/N .
\]
The first bound follows from two $1/4$-nets and $2\cdot9^{3N} e^{-16N}$. For the second let $j=k+\nu\le N$, and use independent orthogonal invariance of the eigenvectors of $G^TG$. Its least eigenvector has first squared coordinate at least $j/(4N)$ with probability at least $e^{-4j}$. Indeed represent by a normalized Gaussian, require its first coordinate between $\sqrt j$ and $2\sqrt j$ and the remaining squared sum at most $2N$ (probability at least $1/2$ for the latter by Markov). On this event a least eigenvalue smaller than the claimed threshold implies the reciprocal of the first inverse diagonal is at most $4e^{-40}j$. That reciprocal has law $\chi^2_{j+1}$, so the Chernoff bound gives probability at most $(4e^{-39})^{(j+1)/2}$. Divide by $e^{-4j}$ using independence. This proves the estimates without an imported small singular value bound.

The top eigenspace is the kernel, with eigenvalue one. The remaining eigenvalues $b$ are in $[0,1-\gamma]$ with $\gamma=e^{-50}(\nu/N)^2\ge 4\varepsilon$. Set $\tau=(1+\varepsilon)(1-\gamma)<1$. A successful output is the graph $[I;W]$ over the kernel since otherwise a top vector survives. Testing the complement $[-W^Tz;z]$ gives
\[
 (1-\tau^2)WW^T\preceq \operatorname{diag}(\tau^2-b^2).            \tag{5}
\]
Use the polynomial
\[
 J_l(x)=\frac{1-T_l(1-2x)}{2l^2x},\qquad J_l(0)=1,\qquad
 0\le J_l(x)\le\min(1,1/(l^2x))\quad (0<x\le1).
\]
Its degree is $l-1$ and the inequalities follow by $x=\sin^2 t$ and $|\sin lt|\le l|\sin t|$. Apply $J_l(I-A)$ to the output with $l=\lceil N/\nu\rceil$. By (5) the new graph norm squared is at most $4/(\gamma l^2)\le4e^{50}$ since $1-\tau^2\ge\gamma/2$ and $\tau^2-b^2\le2(1-b)$. Append these filtered columns. On success and the good event,
\[
 \Phi_T\ge k\log(1+e^{-53}\nu/k)\ge .8k\log(1+\nu/k).
\]
The total cost is at most $T=q+kl$. Write $z=\nu/k$, $G_*=N\log(1+z)/z$. If $y\ge1$ then $y\le z\le 2e^{400}y$ and $G_*\ge F/(2e^{400})$. Otherwise $e^{400}\le z\le2e^{400}$ gives the same conclusion using $F\le N$. Thus $T\le .006 G_*<N/4$ as $kl\le2N/z$ and $\log(1+z)\ge400$. By (4) success has probability at most $.002+4\cdot .006/.8<1/4$. The rank law when $X\le e^{500}$ also bounds success by zero below the claimed cost. This proves Theorem 1.

## 5. Selective products and exterior degree

Use a diagonal input in hidden coordinates conjugated by an independent Haar orthogonal map. The eigenvalue $\sigma=1+2u^2$ has multiplicity $k$, where $s\le u\le1$. Other eigenvalues lie in $[0,1]$, including one. Success at the requested accuracy implies success at $\tau=1+u^2$. If an unnormalized output basis has top block $Y_*$ and tail blocks $Y_j$ at $b_j$, then $Y_*$ is invertible and (5), rescaled by $\sigma$, is equivalent to
\[
 \sum_j a_jY_j^TY_j\preceq Y_*^TY_*,
 \qquad a_j=\frac{\sigma^2-\tau^2}{\tau^2-b_j^2}\ge\frac{u^2}{2(u^2+1-b_j)}.       \tag{6}
\]
Indeed the graph blocks are $Y_jY_*^{-1}$ and the weighted graph must be a contraction. Unlisted tail blocks may be discarded in this necessary inequality.

**Coupling.** Fix the seed. Reveal the orthogonal map on the span of the queries and replies so far, maintaining a uniform isometry on its complement. At an innovation take the hidden preimage of the new perpendicular component by projecting a fresh independent standard Gaussian off the known hidden span and rescaling. Map the new perpendicular part of the hidden reply to a uniform physical direction of the prescribed length. Each step preserves the uniform remaining map by invariance under the stabilizer of the exposed subspace. Zero components require no extension. Expose each output column by the same preimage step without a reply, allowing $k$ further starts. Preallocate the independent Gaussians and stop at excess innovations. The joint event of interest therefore implies existence of output columns of the form
\[
 Y_j=G_j P(b_j),\qquad Y_*=G_* P(\sigma)
\]
where the $G$ blocks are independent standard Gaussian with $B=h+k$ columns. Every column of $P$ is generated starting from the constant coordinate vectors in $\mathbb R^B$, using free scalar linear combinations and at most $q$ operations multiplying **one** generated vector polynomial by the variable. Projecting a Gaussian only subtracts previously generated vectors. Coefficients may depend on all observed data. For an independent starting frame one may rotate its span to the span of independent Gaussians, taking a measurable orthonormalization before mapping it to the physical frame. All coupling statements concern existence, allowing any coefficients.

**Degree lemma.** Every square minor of any collection of generated vector polynomials as columns has degree at most $q$. Initially all minors are constant. On adding the product column $zv(z)$, a minor involving it is $z$ times a linear combination of old minors by multilinearity. Minors of combinations follow by expansion with repeated columns vanishing. Thus
\[
 f(z)=\det(G_*P(z)Y_*^{-1}),\qquad f(\sigma)=1,\qquad \deg f\le q.    \tag{7}
\]
This is where individual charges enter. Bounding each column degree separately would give $kq$.

Suppose $X\ge e^{1000}$ and $B\le X^{.01}$. Set
\[
 u=\max(s,kB\log X/N),\quad l=\lceil 1/u\rceil,\quad
 d=q+10k(l-1).
\]
We may assume $q\ge1$ by the rank law. Under (1) with $10^{-6}$ we have $q\le 2\cdot10^{-6}k\log X/u$, hence
\[
 1\le d\le .011N/B,\qquad du\le .011 k\log X\le X^{.02}.
\]
Here $.011\log X\le X^{.01}$ for $\log X\ge1000$. Use $b_j=(1+\cos(j\pi/d))/2$, $0\le j\le d$, with multiplicities $4B+\lceil X^{.6}\rceil$ for $j\le X^{.2}$ and $4B$ otherwise. These fit since $k+4B(d+1)+(1+X^{.2})(1+X^{.6})\le N$. Pad with zeros.

With failure below .01 we have simultaneously
\[
 \|G_*\|\le100B,\qquad
 \|G_j^\dagger\|\le X^{-.16}\ (j\le X^{.2}),\qquad
 \|G_j^\dagger\|\le X\ (j>X^{.2}).
\]
For the first use the Frobenius second moment $kB$. For an $m_j$ by $B$ block the squared Frobenius mean of the pseudoinverse is $B/(m_j-B-1)$ by the column-distance identity. Markov and a union bound cost at most $10^{-4}+2X^{.2+.01-.6+.32}+N/X^2<.01$. All blocks have full column rank almost surely.

Write $x_j=1-b_j$. By (6) and the polynomial $J_l$ of Section 4,
\[
 |J_l(x_j)^{10k} f(b_j)|^{1/k}
 \le 100B\|G_j^\dagger\|\,\sqrt{2(1+x_j/u^2)}
             \min(1,u^2/x_j)^{10}\le X^{-.10}.
\]
Use one for the minimum at zero. In the first range the last two factors after the pseudoinverse are together at most two. In the second, $x_j\ge(j/d)^2$ by sine concavity, so $x_j/u^2\ge X^{.36}$ and the combined factor is at most $2X^{-9.5\cdot .36}$. The determinant estimate uses $|\det R|^{1/k}\le\|R\|$.

The scalar polynomial $J_l(1-z)^{10k}f(z)$ has degree at most $d$ and modulus at least one at $\sigma$, since $J_l(-v)\ge1$ for $v\ge0$ by the hyperbolic identity. The cardinal weights $\ell_j$ at $\sigma$ alternate in sign by the product formula. Thus $\sum|\ell_j|=T_d(2\sigma-1)\le e^{3du}$, since $\cosh(3u)\ge 1+4u^2$. Interpolation gives $1\le e^{3du}X^{-.10k}<1$, impossible. This proves the main range.

For the other parameters, if $X<e^{1000}$ use the rank law. If $B>X^{.01}$ and $y\le B$, $F\ge N/(1+y)\ge N/(2B)$. If $y>B$ then $F\ge .009 k L/s$ for $X\ge e^{1000}$. Section 4 applies, proving Theorem 2. In particular substituting $h=q$ cannot settle the unrestricted transition.

## 6. Fully charged blocks

The upper construction of Section 2 is a block algorithm, charging full width even for a dependent frontier. The left-to-right final map can be charged a further full round. Exact recovery takes width $N$ and one round. For the lower proof assume $bd<e^{-110}U$ with positive integers $b,d$, and allow free output directions as in the coupling. The rank law suffices if $bd<k$.

If $b<k$, use $u=s$ and a flat tail equal to one, and choose a unit spike coordinate $w$ orthogonal to the spike projections of the $b$ starts. After multiplying the output by $Y_*^{-1}$, the column combination for $w$ needs a contribution of unit inner product with $w$ from the $k$ free starts. Their spike block has norm at most $10\sqrt k$ with failure below .005 by two $1/4$-nets and $2\cdot9^{2k}e^{-25k/2}$. The total tail Gaussian block of $b+k$ columns has least singular value at least $\sqrt{N-k}/2$ with failure below .005 by the transpose version of Section 2, since $k\le bd<10^{-9}N$. Thus the tail of that combination has length at least $\sqrt{N-k}/(20\sqrt k)>2$, contradicting (6) since $a_0\ge1/2$. This uses the facts that powers are constant on the tail and that the free starts enter only after the products, so their coefficient rows are constant.

For $b\ge k$ put $R=N/b>e^{110}$ and $H_0=\log R$. By monotonicity of $b\log(eN/b)$ up to $N$, we have $ds<10^{-9}(1+H_0)$ and $d<10^{-9}R$. Use
\[
 u=\max(s,100H_0/R),\quad l=\lceil1/u\rceil,\quad
 D_0=d+2(l-1).
\]
Then $D_0\le .002R$ and $D_0u\le 2+10^{-6}H_0$. Use the cosine nodes of Section 5 with degree $D_0$, $B=b+k\le2b$, $S=\sum_{j=0}^{D_0}1/(j+1)$, and
\[
 m_j=B+2+\lfloor N/(4S(j+1))\rfloor.
\]
These fit by $k+(D_0+1)(B+2)+N/4<N$. With the output normalized to $Y_*=I$, interpolate $J_l(1-z)^2 P(z)$ entrywise. For any unit spike vector $w$ take its scalar quadratic form after multiplying by $G_*$. Cauchy-Schwarz, (6), and $J_l(1-\sigma)\ge1$ yield
\[
 1\le\sum_j \ell_j^2 J_l(x_j)^4 a_j^{-1}
                  \|(G_j^\dagger)^TG_*^Tw\|^2 .
\]
This holds even if the output depends on all data. The expected right side for fixed $w$ is bounded by
\[
 \frac{4SB}{N}\sum_j \ell_j^2(j+1) J_l(x_j)^4 a_j^{-1}
 \le \frac{64(1+H_0)}{R}(1+D_0u)e^{6D_0u}.
\]
Indeed for $j\le D_0u$ the factor after $\ell_j^2$ is at most $4(1+D_0u)$ using the uniform bound $J_l^4/a_j\le4$. Above that cutoff use $4(j+1)(D_0u/j)^6\le 8(1+D_0u)$. The cardinal sum bound finishes the estimate.

Since $H_0>110$, substitution gives a bound below .01, decreasing in $H_0$ by logarithmic differentiation of the upper envelope. Markov and averaging contradict pointwise success. No product-count factor $k$ is inferred from a single-vector degree bound.

## 7. Many filters from one sequence

We work with the smaller $N$ by $N$ normal matrix $M$ and charge two products for each multiplication. First use a Gaussian start $g$ and compute successive powers through the first dependence. With probability one its projections on every eigenspace are nonzero. The Vandermonde determinant then shows that the dependence occurs at degree $D$ and gives exactly the monic product over the distinct eigenvalues. Recover these by exact computation. By cardinal interpolation on the same powers recover $w_\lambda=\|\Pi_\lambda g\|^2$ for every spectral projector $\Pi_\lambda$. The eigenvalues are sorted in decreasing order. Here $D$ in the construction denotes the actual count. To handle a zero tail, first query $A^T$ on $k+1$ Gaussian vectors. If the images have rank at most $k$, they span the row space almost surely and we return its exact orthonormal completion. Henceforth assume rank above $k$. Let $c_0$ be the smallest strictly positive eigenvalue and $c_1$ the largest. We will approximate some exact top $k$ basis in operator norm to control the residual even if the cutoff falls inside an eigenspace.

**Quotas.** If multiplicities are supplied assign to each eigenvalue its number of occurrences among the first $k$ positions, and zero otherwise. For the leading plateau promise assign $k$ at the largest value alone. In both cases the total $R_0$ is $k$. Otherwise inspect at most the first $k$ distinct positive values. Write $a_\lambda$ for the unknown multiplicity. With probability at least .999, simultaneously there,
\[
 a_\lambda\le 4w_\lambda+L_0,\qquad
 w_\lambda\le 4a_\lambda+L_0,\qquad L_0=\lceil 64\log(100k)\rceil .
\]
Indeed $w_\lambda$ has law $\chi^2_{a_\lambda}$, so for $a_\lambda>L_0$ use the lower Chernoff bound at ratio $1/4$, and use the moment at $1/4$ for the upper tail. A union bound costs at most $k(e^{-.3L_0}+e^{-L_0/4})$. Assign $r_\lambda=\min(k,\lceil 4w_\lambda+L_0\rceil)$ in this order, stopping immediately after the sum reaches $(18+6L_0)k$, or at the end of the list. All other quotas are zero. Then $R_0=\sum r_\lambda\le(19+6L_0)k$ deterministically. On the good event every group through the cutoff has been reached. Indeed the true dimension strictly before the cutoff is less than $k$, so even the sum of its upper bounds $16a_\lambda+5L_0+1$ is below the stopping level. Quotas cover the needed multiplicities.

**Evaluation identity.** Put $v_\mu=\max(1,r_\mu)$ for every distinct value including any zero. For $\lambda$ with positive quota and $0\le j<r_\lambda$ use
\[
 p_{\lambda j}(z)=(z-\lambda)^j
             \prod_{\mu\ne\lambda}\left(\frac{z-\mu}{\lambda-\mu}\right)^{v_\mu}.
\]
All degrees are at most $D+R_0-1$. Define $\partial_{\mu,0}p=p$ and
\[
 \partial_{\mu,i}p(z)=
 \frac{p(z)-\sum_{t=0}^{i-1}p^{(t)}(\mu)(z-\mu)^t/t!}{(z-\mu)^i}.
\]
This is a polynomial, with the removable value understood. For $i\ge1$ it satisfies
$\partial_{\mu,i}(zp)=z\partial_{\mu,i}p+p^{(i-1)}(\mu)/(i-1)!$.
Choose independent standard Gaussian vectors $g_0,g_{\mu i}$, $1\le i<r_\mu$, fresh after the spectral discovery. For a common $0<\eta<1$, consider the linear map
\[
 \mathcal L(p)=p(M)g_0+
   \sum_{\mu}\sum_{1\le i<r_\mu}\eta^i(\partial_{\mu,i}p)(M)g_{\mu i}.
\]
The product rule just given means $\mathcal L(1)=g_0$ and each $\mathcal L(z^{t+1})$ is $M\mathcal L(z^t)$ plus a known linear combination of the fresh vectors. Thus all the listed polynomials use just one product per increase in maximum degree. No oracle for projectors or polynomial coefficients of the unknown matrix is needed.

For $i\le j$ with $\mu=\lambda$ the quotient is exact division by $(z-\lambda)^i$. Its evaluations on the spectrum vanish unless $i=j$, in which case they give $\Pi_\lambda$. For $\mu\ne\lambda$ all indicated quotients are exact divisions retaining a root at $\mu$. If $j=0$ they can contribute at $\lambda$ with size $O(\eta)$, and if $j>0$ they vanish everywhere. Consequently
\[
 Y_{\lambda j}=\eta^{-j}\mathcal L(p_{\lambda j})
       =\Pi_\lambda g_{\lambda j}+E_{\lambda j},\qquad g_{\lambda 0}=g_0 ,
                                                                    \tag{8}
\]
where each remaining term carries a positive power of $\eta$. This is precisely where exact arithmetic is used. Outside the listed eigenvalues the polynomials can be arbitrarily large.

**Choosing the scales and reading ranks.** For an explicit choice set
\[
 b_0=10^{-5}/(R_0+1)^2,\quad
 a_0=b_0\min(1/8,\varepsilon c_0/(100c_1)).
\]
Compute $K_0$ by summing, over all outputs and all their remaining terms in (8), the maximum absolute value of the quotient polynomial on the known spectrum times the norm of its starting vector. Take $\eta=\min(1/2,a_0/(1+K_0))$. This guarantees that the matrix of all errors has norm at most $a_0$. The ideal columns at each node, through its first $\min(a_\lambda,r_\lambda)$ positions, have least singular value at least $b_0$ jointly except with probability .001. Indeed for $t$ such columns project to any $t$ coordinates of that eigenspace. The resulting standard square Gaussian has least singular value at least the minimum column distance to the other columns divided by $\sqrt t$, by testing the largest coordinate of any unit coefficient vector. Each distance has law $|N(0,1)|$. A union bound over the groups costs at most $R_0^{3/2} b_0$. Independence across groups is unnecessary. The same lower bound holds for every shorter prefix.

In decreasing order take successive columns within each group until the group's prefix would have least singular value below $b_0/2$, or until its quota is exhausted. Stop globally at $k$. If a prefix exceeds the true dimension it has ideal least singular value zero, so the perturbation bound detects this. If there are insufficient columns on a failure event, complete arbitrarily. On the good event the selected ideal columns have mutually orthogonal group ranges and combined least singular value at least $b_0$. Their span $S$ is an optimum. For every unit vector in $S$ use coefficients of norm at most $1/b_0$ to see that its distance to the returned span $T$ is at most $a_0/b_0$. Hence for a unit vector perpendicular to $T$ its projection onto $S$ has norm at most $a_0/b_0$. Its Rayleigh quotient is at most $\lambda_{k+1}+c_1(a_0/b_0)^2\le(1+\varepsilon)^2\lambda_{k+1}$ since $\lambda_{k+1}\ge c_0$. Orthonormalization and the smaller-side conversion complete the algorithm.

The actual cost before capping is at most $k+1+2D+2(D+R_0-1)+k$. For a supplied upper bound on $D$ use that bound and the deterministic quota budget to choose full recovery in advance whenever cheaper. With no supplied bound, switch to reading the entire input before any query that would take cumulative cost above $N$. The total is then at most twice the uncapped bound and at most $2N$. The stated constants cover this doubling.

**Consequences.** For $2k+2\le D_{\max}\le N$, restrict to inputs with at most $D_{\max}$ distinct squared values on the smaller side and a flat leading plateau of multiplicity at least $k$. If $s\le k/D_{\max}$, the minimax cost is $\Theta(D_{\max}+k)$. To justify the lower bound here one needs a flat-top hard law, since the rank law in Section 2 need not have equal singular values. Take an active square of size $d=D_{\max}-1$, padding by zeros. If $d/k>e^{500}$, use the small-accuracy tilted law of Section 4 with $\nu=\lceil e^{400} k\rceil$ (the small-accuracy proof uses only $\gamma\ge4\varepsilon$ and $\nu\le d$ here). To ensure the plateau promise even on the rare bad spectra, condition on the good event, which has probability at least .998. The same proof gives a constant times $d$ lower bound when $ds/k\le1$. For bounded $d/k$ we give the following simpler argument.

Take a random orthoprojector of rank $k$ in dimension $2k$, padded by zeros. A query reveals at most one direction in each of its range and kernel. By orthogonal invariance the remaining range is uniform in the complement of the exposed pair of spans, with dimension $k-t$ in dimension $2(k-t)$ after $t$ informative queries. Indeed the next nonzero remaining query has both components nonzero almost surely, and conditioning on their images leaves invariance under all rotations fixing them. Before $k$ queries a fixed output cannot contain the unknown range almost surely. This proves $\Omega(k)$ whenever $N\ge2k$. This applies throughout the stated range. The upper bound follows from the promised plateau algorithm.

For a concrete selective improvement on nodal spectra, take $N=k^3$, $D_{\max}=k^2$, $s=k^{-1}$ and a flat leading plateau. The cost is $\Theta(k^2)$ even when the nodes themselves are unknown. The all-input upper bound is of order $k^2\log k$. This is a promise comparison only. In particular a hard instance with just $O(N/k)$ distinct values and a flat plateau cannot force order $N$ queries for growing $k=o(N)$ in this model.

## 8. Proof of the same-promise separation

**Rank and unrestricted bounds.** The random projector at the end of Section 7 has just two distinct squared values. Its $k$ lower bound and the plateau algorithm handle $D<2k+2$ as well. This completes the unrestricted assertion for $s\le k/D$. On a symmetric input, the preliminary rank queries use at most $k+1$ innovations. Discovery uses only its first start, as each next product uses the last reply. In the compressed chain, the initial $g_0$ and all the added combinations belong to a fixed space of dimension at most $k$. At every step the preceding reply is already exposed, so the added combination belongs to the enlarged span after the request. An innovation strictly increases the dimension of that fixed space intersected with the exposed span. Thus this phase costs at most $k$ innovations. Even charging $k$ more for output conversion gives at most $4k+2$. Use the uncapped chain here to retain the innovation bound.

**Fully charged upper bound.** Besides Section 2, one may start with $k$ Gaussian columns and apply powers of $M$ through degree $D$ with a final image for compression. Cardinal interpolation of the largest eigenvalue shows that the resulting space contains $k$ independent leading directions almost surely. The top $k$ Ritz values therefore equal the largest eigenvalue, so the maximizing Ritz vectors are exact. If the matrix is zero return any frame. The alternating block cost with conversion is at most $(2D+3)k$.

**Fully charged lower bound.** Suppose $bd<e^{-110}\min(U,kD)$. For $bd<k$ use the projector law. For $b<k$ use the two-value law of Section 6, with $u=s$. Here the last $k$ starts contribute constant polynomial rows only, because they enter after the final product. For $b\ge k$, repeat Section 6 with
\[
 u=\min\{1,\max(s,100H_0/R,100H_0/D)\}.
\]
In this branch $D>e^{110}$ since $bd\ge k$. We have $du\le10^{-6}H_0$ by $d<e^{-110}\min(R,D)$ and the bound on $ds$. If $u<1$, $2(l-1)\le .02\min(R,D)/H_0$ and for $u=1$ the term is zero. Thus $D_0\le .002\min(R,D)$ and all the probability estimates are unchanged. The constructed spectrum has at most $D_0+2\le D$ distinct values since padding uses the zero node. It has the required flat top. This proves the matching fully charged bound.

**Selective upper bound.** Use the cheaper of the uncapped plateau algorithm and the Section 2 sketch on the stated range. If $1/s\ge X$, then $D\le kL/s$ and the plateau algorithm suffices. Otherwise the sketch is available because $X\ge e^{1000}$. Its width is at most $512k$. Both choices obey the innovation constraint.

**Selective lower bound.** Take $B=1025k$ and suppose $q<10^{-6}\min(D,kL/s)$. Below $k$ queries the projector law suffices. Otherwise $D>10^6$ and Section 5 works with
\[
 u=\min\{1,\max(s,k\log X/D)\}.
\]
Indeed $qu\le 2\cdot10^{-6} k\log X$. For $u<1$ we have $10k(l-1)\le10D/\log X$ and for $u=1$ it vanishes. Hence $d\le .011D\le .011N/B$ and $du\le .011 k\log X$. The determinant law again uses at most $d+2\le D$ distinct values. This proves the asserted lower bound together with the separate $k$ obstruction.

The separation exploits an exact cancellation at every listed node. It persists with arbitrary coefficient choices in the fully charged model, including adaptive choices between rounds. It gives no right to replace a general spectrum by nearby nodes, since the evaluation coefficients can diverge as the accuracy increases.

## 9. Limits and replay

At $k=1$, $s=(\log N)/N$, the unrestricted bounds still run from order $N\log\log N/\log N$ to $N$. More generally a growing rank with $s=(\log X)/X$ leaves the analogous gap. The determinant test needs at least the start width in multiplicity at each of its nodes. The divided-difference method needs a known or discoverable finite annihilating polynomial. Neither condition is free on general adaptive inputs. These results leave two proposed alternatives with different statuses. At $N=k^2$ and fixed accuracy the lower bound is $\Omega(k\log k)$, excluding both $O((k+\log X)/s)$ and $O((k/s)\log(1+N/k^2))$. For $s=\log X/X$, the available argument does not decide if adaptive algorithms can reach $O(F)$, or if every algorithm needs order $U$. In particular the factor-$k$ separation in Theorem 5 cannot be extrapolated to all inputs. Neither priority nor independent peer review is claimed.

Run `python3 -IB verify.py` in this directory. The reference run gives 10,576 checks in 69 groups. Both `python3 -IBO verify.py` and `python3 -IBOO verify.py` must exit with status 2 before testing. The deterministic checks exercise finite identities and numerical inequalities, including actual selective polynomial circuits. They cannot establish a probability law, universal inequality or adaptive lower bound by sampling.

