# Finite two-line transfer, a signed upper bound and a barrier for SP-07

Local research note, 27 December 2026. Run `python3 -IB verify.py` (or `bash replay.sh`). The checker uses only integers and rational numbers, rejects optimized Python and checks the quantitative estimates below. It does not formally verify the mathematical argument. No search program or external data is required.

For two equally sized complex normal matrices let $d_\infty$ be the minimum over permutations of the largest matched eigenvalue distance, counting multiplicities. Write $w(E)=\max_{\|x\|=1}|x^*Ex|$ and $\|E\|$ for the Euclidean operator norm. Let $C$ and $C_w$ be the suprema of $d_\infty$ divided by these norms (operator norm first), over all finite orders and unequal inputs.

**Results.**
$$
1.0373054176426<C\le C_w\le 189/100,
\qquad \sqrt2\le C_w.
$$
The upper estimate is strict for each positive matching distance. The lower estimate for $C$ uses a specified finite algebraic pair of order $2\cdot10^{500}$. The size is an artifact of generous error budgets. The example is defined by a formula and certified by uniform estimates. It would be impractical to materialize. The lower estimate for $C_w$ uses a much simpler family. Neither sharp constant is determined.

A further theorem below rules out obtaining a constant smaller than $100/61$ from the indicated scalar Fourier gap and planar speed relaxation, even with a smooth sphere lift, its joint derivative energy bound and all its ordinary Gram positivity constraints. This includes the target $\pi/2$. The barrier does not apply to the full matrix problem.

## 1. A finite chain with an exact one-label deficit

Use $N$ cells with orthonormal coordinates $r_j,l_j$, $0\le j<N$. Put
$$
a(x)=\pi\max(0,\min(1,2x-1/2)),\quad
d(x)=\cos a(x),\quad s(x)=\sin a(x),\quad
\lambda(x)=\max(0,\min(1,4x,4-4x)).
$$
Thus $s\ne0$ implies $\lambda=1$. Write $d_j=d(j/N)$ and similarly for $s,\lambda$. Let $B_0,C_0$ be nonnegative heights. Define $A_0$ on the pairs $(r_j,l_{j-1})$, $1\le j<N$, and $B$ on $(r_j,l_j)$ by
$$
 A_{0,j}=2jI+\frac i2\left[B_0 I+C_0
 \begin{pmatrix}d_j&s_j\\s_j&-d_j\end{pmatrix}\right],
\quad
 B_j=(2j+1)I+\frac i2\left[-B_0 I+C_0
 \begin{pmatrix}d_j&-s_j\\-s_j&-d_j\end{pmatrix}\right].
$$
At $j=0,N$ keep just the existing coordinate of the indicated $A_{0,j}$, respectively $r_0,l_{N-1}$. Each has imaginary part $(B_0+C_0)/2$. The real symmetric blocks square to the identity before scaling and shifting. Both matrices are normal. For any unitary $U$ set $A=UA_0U^*$. Select one upper eigenvalue per even vertex of $A$ and one lower eigenvalue per odd vertex of $B$. Their counts are $N+1$ and $N$. Any permutation pairs at least one selected label on each side with each other, hence
$$
 d_\infty(A,B)\ge\sqrt{1+(B_0+C_0)^2}. \tag{1}
$$
This count survives all the modifications below.

### Numerical radius

Take $B_0=0,C_0=1,U=I$. The real part $X$ of $A-B$ is $\operatorname{diag}(-1,1)$ per cell. Its imaginary part is an off-diagonal matrix $Y$ connecting only opposite types, plus a diagonal of norm at most $\pi/N$ by the Lipschitz bound on $d$. Each row and column of $Y$ has absolute sum at most one, so $\|Y\|\le1$ by weighted Cauchy-Schwarz. Since $XY+YX=0$, $(uX+vY)^2\le I$ for real $u^2+v^2=1$. Maximizing the real projection of each scalar numerical value gives $w(A-B)\le1+\pi/N$. Thus $C_w\ge\sqrt2$ by (1). Already $N=40000$ gives a quotient above $1.414$. This argument concerns the numerical radius only.

## 2. Transfer of the stationary phase to finite normal matrices

The continuous phase optimization is adapted from [Holden, Sections 5 to 7](https://raw.githubusercontent.com/ajt60gaibb/OpenProblemsInNLA/main/references/holden-sp-continuations-2026-09-14/SP-07/report.tex). The finite deficit, the two distinct tapers, the unitary finite implementation and the error estimates below supply a transfer. In particular we never infer a finite Hall obstruction from a matching on the full infinite lattice.

Use the following exact numbers.
$$
 b=296277/500000,\quad c=74553/200000,\quad
 F(v)=\big[(1-c|\cos(\pi v)|)^2-b^2\big]^{-1/2},
\quad T=\int_0^1 F(v)\,dv,
$$
$$
 R=26337525286023148827872/10^{22},\qquad B_0=bR,\quad C_0=cR.
$$
We will verify $2<R\le T<R+10^{-22}<3$ and $R^2(1-b^2)>1$. Let $r(z)$ invert $z=T^{-1}\int_0^r F(v)\,dv$ on $[0,1]$ and extend by $r(z+1)=r(z)+1$. Define the periodic real function
$$
 \psi(t)=\pi(r(t/(2\pi))-t/(2\pi)).
$$
Then $p=1+2\psi'=T/F(r)$ and
$$
 \sqrt{p^2+(bT)^2}+cT|\cos(t/2+\psi)|=T. \tag{2}
$$

### Frozen computation

For the moment use all cells on the integer lattice with $d,s,\lambda$ frozen at one common argument. Encode a finitely supported sequence by $\sum_j v_j e^{ijt}$. Squaring and integrating over a period with normalized measure gives exactly its squared norm by orthogonality. Thus multiplication by a matrix function costs at most its maximum pointwise norm. The common linear part $2j$ acts as $-2i\partial_t$. Write $Z=\operatorname{diag}(1,-1)$. The real parts in this representation are $-2i\partial_t+I-Z$ and $-2i\partial_t+I$. The upper off-diagonal of the imaginary part of $A_0$ is $C_0s e^{it}/2$, that of $B$ is $-C_0s/2$.

For $V=\exp(i\lambda\psi Z)$ the differential expression $VA_0-BV$, multiplied on the right by $V^*$ after cancellation of derivatives on the input, is
$$
 -(1+2\lambda\psi')Z+i(B_0 I+D),
 \qquad D_{11}=D_{22}=0,\quad D_{12}=\overline{D_{21}}
 =C_0s(1+e^{i(t+2\lambda\psi)})/2.
$$
The sign follows from the term $2iV'V^*$. By the triangle inequality the norm is at most
$$
 \sqrt{(1+2\lambda\psi')^2+B_0^2}+C_0s|\cos(t/2+\lambda\psi)|.
$$
If $\lambda=1$, (2) bounds this by $T$. Otherwise $s=0$, and $1+2\lambda\psi'$ lies between 1 and $p$. Both endpoints have squared value at most $T^2-B_0^2$. The bound $T$ holds in every frozen cell. This separation of the two transitions permits a literal termination at both ends.

### Algebraic prescription for the phase

Set
$$
 M=10^{50},\quad D_*=10^{180},\quad K=2048,\quad
 L=10^{95},\quad N=10^{500}.
$$
Use $\pi_-$ from the lower Machin enclosure below. Replace $F$ by its left step samples on the $D_*$ equal intervals of $[0,1]$, normalize by their integral and invert the resulting piecewise linear distribution function to get $r_*$. For $z_j=j/D_*$, $0\le j<D_*$, use samples $v_j=\pi_-(r_*(z_j)-z_j)$. Define
$$
 P(t)=\sum_{|k|<M}(1-|k|/M)e^{ikt}
 \frac1{D_*}\sum_{j=0}^{D_*-1} v_j e^{-2\pi ikz_j}.
$$
This is real by conjugate symmetry. The coefficients are algebraic since the trigonometric samples use roots of unity and the inversion uses linear interpolation of algebraic data. This formula, including the enormous sums, specifies the example without any arbitrary rounding oracle.

Here are uniform error details. Since $(1-c)^2-b^2>1/25$, we have $1\le F\le5$ and Lipschitz constant $\le4c\cdot125<200$. The step error is at most $200/D_*$. Normalizing the cumulative integrals changes the distribution by at most twice that error divided by $T$ (subtract the two numerators first, then use that the step cumulative fraction is at most one). The inverse has Lipschitz constant at most $T$, giving sample error at most $2000/D_*+\pi-\pi_-$. Also $r'=T/F(r)\le3$ has Lipschitz constant at most $1800$, so $|\psi|\le4$, $|\psi'|\le2$, and the Lipschitz constants of both $\psi,\psi'$ are at most 200. The Riemann sum for each coefficient adds at most $4(2+4M)/D_*$.

For Fourier coefficients evaluated by integration the displayed polynomial is the convolution with $M^{-1}|\sum_{j=0}^{M-1}e^{ijt}|^2$, by expanding the square. This nonnegative kernel has normalized integral one and mass outside $|t|<\delta$ on $[-\pi,\pi]$ at most $4/(M\delta)$ by $|\sin(t/2)|\ge|t|/\pi$ and the geometric sum. Differentiation moves to the function under the integral. With $\delta=10^{-25}$ both uniform errors are therefore bounded by
$$
 200\delta+32/(M\delta)+2M^2\big(2000/D_*+\pi-\pi_-+4(2+4M)/D_*\big)<10^{-20}.
$$
Replacing $\psi$ by $P$ in the frozen computation costs at most $(2+C_0)10^{-20}$. Including $T-R$, the bound is below $R+10^{-19}$.

### Finite implementation and norm proof

On all integer cells let $G$ be convolution with symbol $iP(t)Z$. It is skew-Hermitian, has bandwidth at most $M$ in cells, and norm at most 5. Let $\Lambda$ be the diagonal of $\lambda_j$ on both coordinates. Put $W=\Lambda G\Lambda$ and $q(W)=\sum_{k=0}^K W^k/k!$. Use the restriction to $0\le j<N$ and define
$$
 U=q(W)(q(W)^*q(W))^{-1/2}.
$$
The positive square root is algebraic by diagonalizing the positive matrix over algebraic numbers. For clarity, orthonormal eigenbases here and elsewhere follow by taking an eigenvector of a normal matrix, observing it is an adjoint eigenvector by equality of the shifted matrix and adjoint norms on every vector, and inducting on its reducing orthogonal complement. Gram-Schmidt in algebraic eigenspaces preserves algebraicity. Thus this is a finite algebraic normal pair.

For $\|W\|\le5$ the exponential error is at most $\tau=2\cdot5^{K+1}/(K+1)!<10^{-3000}$ by a geometric tail. The exponential is unitary by the power series, so every singular value of $q(W)$ lies within $\tau$ of 1, proving invertibility and $\|U-q(W)\|\le\tau$. The same truncation at a frozen symbol $i\lambda^2PZ$ costs at most $\tau$ in value and $2(K+1)\tau$ in derivative by summing $3\cdot 5^{k-1}/(k-1)!$ for $k>K$. Use the frozen computation with parameter **$\lambda^2$** throughout. It has exactly the same allowed transitions. The frozen operator $q(W)A_0-Bq(W)$ has norm at most $R+10^{-19}+4L\tau$ since the derivative enters with factor 2 and the bounded parts of the two symbols have combined norm below 10. Only finite trigonometric polynomials acting on finite sequences are needed for this norm inference.

Extend the variable blocks to all integer cells using the same functions, and write $S=q(W)A_0-Bq(W)$. The finite cells reduce all three operators since $s_0=s_N=0$ and $\Lambda$ vanishes outside. The bandwidth of $S$ is at most $w_*=2KM+1$. For any input supported in $L$ consecutive cells beginning at $j_0$, replace both matrices by their translates by $-2j_0 I$, which cancels in $S$. On the window enlarged by $w_*$ on either side these translated matrices have norm at most $5L$ as maps on supported vectors. Freeze at $j_0/N$. All products in $S$ can be computed by compressing to this enlarged window, because intermediate supports have expanded by at most $KM+1$.

Each of $W,A_0,B$ on the window differs from its frozen counterpart by at most $200L/N$. Indeed the parameter arguments differ by at most $2L/N$ including paired vertices, $a$ is $2\pi$-Lipschitz, $\lambda$ is 4-Lipschitz, and the two factors $\Lambda$ cost at most $2\cdot5\cdot4\cdot2L/N$. For the imaginary blocks use the sum of the changes of sine and cosine times $C_0/2<1$. The polynomial changes by at most $200\cdot200L/N$ by telescoping powers and $\sum_{k\ge1} k5^{k-1}/k!<200$ (sum through index 12 and bound the rest geometrically). Since both polynomial norms are below 2 the extra loss is bounded by
$$
 2\cdot5L\cdot200\cdot200L/N+ 4\cdot200L/N<10^{-100}.
$$
Thus on every such window the norm bound is $D_0=R+10^{-19}+2\cdot10^{-100}$.

For any finitely supported input, restrict it successively to each interval of $L$ cells. Each output coordinate agrees with the full output on the interior of each such interval at distance at least $w_*$ from the ends. Summing squared estimates gives $(L-2w_*)\|Sx\|^2\le LD_0^2\|x\|^2$. Finally replacing $q(W)$ by $U$ on the finite cells costs at most $8N\tau<10^{-100}$. We conclude
$$
 \|A-B\|=\|UA_0-BU\| < R+10^{-18}.
$$
With (1), the exact squared comparison yields $C>1.0373054176426$.

### General transfer theorem

More generally, for any real $b,c\ge0$ with $b+c<1$, define $F,T$ as above using those parameters. Then
$$
 C\ge\sqrt{(b+c)^2+T^{-2}}.
$$
Indeed use $R=T$. Since $F\ge(1-b^2)^{-1/2}$, the frozen bound still holds with non-strict inequalities. For every fixed choice of parameters $F$ is bounded, bounded away from zero and Lipschitz, so $\psi$ and $\psi'$ are Lipschitz. For any prescribed positive tolerance choose a finite Fejer polynomial for $\psi$ with Fourier coefficients evaluated by integration, taking $M$ large with $\delta=M^{-1/2}$. The error estimate above, with the corresponding fixed Lipschitz constants, makes the frozen bound arbitrarily close to $T$.

For clarity on the order of limits, fix this polynomial. Let $K$ tend to infinity through integers, $L=K^3$ and $N=K^{10}$. The truncated exponential and its first derivative converge faster than every reciprocal power of $K$ by the same factorial tails with a fixed bound on the symbol. In particular multiplying the polar replacement error by $N$ still gives a vanishing error. The bandwidth divided by $L$ goes to zero. On local windows the sum bounding the change of the exponential polynomial is bounded independently of $K$ by the convergent exponential series at that fixed symbol bound. The freezing error is consequently at most a fixed multiple of $L^2/N$, tending to zero. The same window sum and (1) prove the assertion by letting the tolerance decrease to zero. Every member has the exact finite label count. The separately specified algebraic pair above avoids taking a limit for the displayed strict numerical lower bound.

### Rational integration details

The checker encloses $\pi=16\arctan(1/5)-4\arctan(1/239)$ by 180 terms and the first omitted term of each alternating series, obtained by integrating the geometric expansion. Twice applying the tangent doubling formula gives $120/119$ at $4\arctan(1/5)$, and the difference with $\arctan(1/239)$ has tangent 1 in the first quadrant. Use the resulting lower rational endpoint for $\pi_-$. Symmetry and $x=\tan(u/2)$ after changing cosine to sine on a quarter period give
$$
 T=\frac2\pi\int_0^1\frac{2\,dx}{\sqrt{(1+x^2-2cx)^2-b^2(1+x^2)^2}}.
$$
On each of 48 equal intervals write $x=m+y/96$, $-1\le y\le1$, and the quartic as $p_0(1+u(y))$, $u(0)=0$. The sum $\rho$ of the absolute coefficients of $u$ is checked below 1. The expansion of $(1+u)^{-1/2}$ through power 20 uses coefficients $(-1)^j\binom{2j}{j}/4^j$ by differentiation, bounded in modulus by 1. Its uniform error is at most $\rho^{21}/(1-\rho)$. Integrate monomials exactly. The square roots of $p_0$ are bracketed by adjacent multiples of $10^{-36}$ using integer square root, and interval contributions are rounded outward on that grid. These operations certify the claimed $R$ and all scalar comparisons in Section 2.

## 3. Upper bound from a signed radial polynomial

Scale by a positive matching distance to make it 1. In the bipartite graph joining eigenvalue labels at distance strictly below 1 take a maximum matching. Starting at unmatched left labels, follow unused edges to the right and matched ones back. No unmatched right label can be reached since flipping an augmenting path would increase the matching. All neighbors of the reached left set are reached, and each reached right label is matched to a distinct reached left label. Thus the reached left set and the unreached right set have total size greater than the order. Call them $I,J$. Their eigenbasis spans contain a common unit vector $x$ by dimension. All cross distances between them are at least 1.

For a real unit direction $e$ let $H_A(e)=e_1\operatorname{Re}A+e_2\operatorname{Im}A$ with Hermitian real and imaginary parts, and similarly for $B$. In the real Hilbert space of vector functions with normalized circle average and real inner product put
$$
 y(t,e)=e^{itH_B(e)}e^{-itH_A(e)}x,\qquad
 h(t)=\operatorname{avg}_e\operatorname{Re}(x^*y(t,e)).
$$
The path is unit and its speed is bounded by $w(A-B)$ since differentiating puts $i(H_B-H_A)$ between the unitary factors and the norm of the Hermitian difference is bounded by that numerical radius. Its derivative is orthogonal to the path, giving $|h'|\le w(A-B)\sqrt{1-h^2}$ by projecting out the path component of $x$. Applying the chain rule to $\arccos((1-\epsilon)h)$ and letting $\epsilon\downarrow0$ shows that $\theta=\arccos h$ starts at zero and is $w(A-B)$-Lipschitz. Expansion in the eigenprojections gives
$$
 h(t)=\sum_{i\in I,j\in J}\operatorname{Re}\langle Q_jx,P_ix\rangle J_0(t|a_i-b_j|).
$$
Here $J_n(t)=\sum_{m\ge0}(-1)^m(t/2)^{2m+n}/(m!(m+n)!)$. The angular average of $e^{it\cos u}$ equals $J_0(t)$ by expanding the exponential and taking the constant term of each power of $(e^{iu}+e^{-iu})/2$.

### Test family and tail

For $u=|z|^2\le1$ define
$$
 K_j(z)=\frac1{j!}\left(\frac{d}{du}\right)^j[u^j(1-u)^{3+j}],
$$
and extend by zero. These functions are continuous at the boundary. With Fourier convention $(2\pi)^{-1}\int e^{-iv\cdot z}K_j(z)\,dz$ and $t=|v|$,
$$
 t\widehat K_j(t)=8(j+1)(j+2)(j+3)J_{4+2j}(t)/t^3.
$$
Indeed the radial integral is $\frac12\int_0^1 K_j(\sqrt u)J_0(t\sqrt u)\,du$. After $j$ integrations by parts the moment against $u^m$ vanishes for $m<j$ and otherwise equals $(-1)^j\binom mj m!(3+j)!/(m+4+j)!$ before the factor $1/2$, using repeated integration by parts on the beta integral. Substitution gives the formula.

Let $A_j$ be the twelve integers in `upper()`, $0\le j\le11$, and form $K=10^{-6}\sum A_jK_j$, $k=t\widehat K=\sum b_nJ_n(t)/t^3$ with the coefficients defined by the preceding formula. They are fixed rational data. For $n\ge1$ put
$$
 S_n=J_0^2+2\sum_{q=1}^{n-1}J_q^2+J_n^2.
$$
The series gives $J_0'=-J_1$, $J_n'=J_{n-1}-nJ_n/t=nJ_n/t-J_{n+1}$, so $S_n'=-2nJ_n^2/t$ by cancellation. Also $|J_n|\le(t/2)^n/n!$ for $t\ge0$ by induction from $|J_0|\le1$ and $(t^nJ_n)'=t^nJ_{n-1}$. These facts yield by Cauchy-Schwarz, for $n\ge p>1$,
$$
 \int_0^\infty |J_n|t^{-p}dt\le
 \frac{a^{n-p+1}}{2^n n!(n-p+1)}
 +\frac{a^{1-p}}{\sqrt{2n(2p-2)}}\qquad(a>0).
$$
Thus $k$ is integrable. Minimizing over integers 1 through 31 and using $|(J_n/t^3)'|\le |J_{n-1}|/t^3+(n+3)|J_n|/t^4$ gives $\int|k'|<35$.

For completeness the radial inversion follows by inserting $e^{-\epsilon |v|^2/2}$ in the inverse integral. Interchanging the integrals convolves $K$ with $(2\pi\epsilon)^{-1}e^{-|z|^2/(2\epsilon)}$. The Gaussian formula follows by squaring the integral at zero and using polar coordinates, then differentiating in the frequency and integrating by parts to get the first-order Gaussian equation. The convolution tends to $K$ by continuity and the vanishing Gaussian mass outside every fixed disk. Integrability permits removal of the factor by first truncating the tail. Hence $\int_0^\infty k(t)J_0(t|z|)dt=K(z)$, which vanishes for $|z|\ge1$. Consequently
$$
 \int_0^\infty k(t)h(t)dt=0. \tag{3}
$$

Assume $w(A-B)\le d=100/189$. At $T=224$ put $E_n=\sqrt{S_n(T)/(8nT^4)}$. The same Cauchy-Schwarz calculation bounds the absolute tail for $J_n/t^3$ by $E_n$. Alternatively use $J_n=(n-1)J_{n-1}/t-J_{n-1}'$ and integrate by parts against $h/t^3$. The debit for (3) after $T$ is at most
$$
 \sum |b_n|\min\{E_n,\ |J_{n-1}(T)|/T^3+(d+|n-4|/T)E_{n-1}\}.
$$
The boundary at infinity vanishes by $S_n\le1$. The checker uses series through index 360 with first omitted term errors, decreasing thereafter by the term ratio, and square roots rounded upward on a $2^{-60}$ grid.

### Exact control with a common time shift

Write $H=120$, $a=1/H$, $\eta=da$, $Q=2^{60}$ and $m=HT$. Let $W_i$ be the integral of $k$ on $[ia,(i+1)a]$. Replace $k$ on each cell by its mean. The total error against $h$ is at most $35da^2/8$. Indeed on one cell the covariance integral is
$$
 a^{-1}\int_{s<t}(k(s)-k(t))(h(s)-h(t))\,ds\,dt.
$$
Insert $|h(t)-h(s)|\le d(t-s)$ and integrate $|k'|$ between $s,t$. At interior position $x$ measured from the left the resulting weight is $dx(a-x)/2\le da^2/8$ (here $d$ is the speed).

The mean-kernel integral equals the average over $0\le u<a$ of $\sum W_i h(ia+u)$. Average also over one common $0\le v<1$ and set
$$
 j_i=\lfloor\theta(ia+u)/\eta+v\rfloor.
$$
Adjacent states differ by at most one. All lie between 0 and $J=\lfloor4/\eta\rfloor+2$. Averaging $\cos(j_i\eta)$ over $v$ gives linear interpolation with error at most $\eta^2/8$ by the second derivative bound (Taylor expand at the interpolated argument, so the first-order terms cancel). The initial state is 0 or 1, with fraction of 1 at most $u/a$, hence at most one half after averaging. These averages are deterministic integrals.

The integer weights $w_i$ are differences of floors at scale $Q$ of the antiderivative truncating each Bessel series through index 360. Explicitly the term for $n,j$ at time $t$ is
$$
 \frac{b_n(-1)^j t^{2j+n-2}}{(2j+n-2)2^{2j+n} j!(j+n)!}.
$$
The sum of absolute first omitted terms at $T$ is below $1/Q$ and omitted series decrease in modulus, giving $|W_i-w_i/Q|\le4/Q$. Horner evaluation uses common integer denominators. The checker verifies $\sum |w_i|/Q<7/5$. The cosine floors $c_j$ at scale $Q$ through degree 40 have error at most $2/Q$ after rescaling, by the Taylor bound $5^{42}/42!$ through degree 41.

Starting with zero terminal costs, update backwards by $V_i(j)=w_ic_j+\min_{|l-j|\le1}V_{i+1}(l)$ within the state range. This gives minimum costs by conditioning on the next state. For $V=V_0$ the lower bound for (3) is
$$
 \frac{V(0)+\min(V(0),V(1))}{2Q^2}
 -\frac{35d}{8H^2}-\frac{4m}Q-\frac75(\eta^2/8+2/Q)
 -\text{tail debit}> 1/10000.
$$
The checker obtains a surplus of at least $142425140/10^{12}$ by downward rounding. This contradicts (3). Undoing scaling gives $d_\infty<1.89w(A-B)$ for positive distance. Zero distance is immediate, and $w(E)\le\|E\|$ follows from Cauchy-Schwarz.

## 4. A planar obstruction to the speed method

There is extra information from the operator norm. Put $E=A-B=X+iY$ with Hermitian $X,Y$. For the full plane use $y(u)=e^{iH_B(u)}e^{-iH_A(u)}x$. Normality makes the real and imaginary parts commute within each matrix. Thus
$$
 \|\partial_1 y\|^2+\|\partial_2 y\|^2\le \|E\|^2
$$
by $X^2+Y^2=(E^*E+EE^*)/2$. Also $\|(\partial_1\pm i\partial_2)y\|\le\|E\|$ directly. At the origin the circular average has $-h''(0)\le\|E\|^2/2$ by differentiating the unit norm twice. The following example tests even these constraints.

Use the radii and rational weights $(r_j,a_j)$ specified by `barrier_data()`. The two adjusted entries enforce $\sum a_j=1$, $\sum a_jr_j^2=0$, and $1\le r_j\le15$. Define $f(t)=\sum a_jJ_0(r_jt)$ and $D=61/100$. We certify
$$
 f(t)^2+(f'(t)/D)^2<1\quad(t>0). \tag{4}
$$
With $M_j=\sum|a_i|r_i^j$, put $c=-\sum a_ir_i^4/64$, $e=M_6/2304$. On $[0,1/8]$ the expansion is $1-ct^4$ with error at most $et^6$ and derivative error at most $6et^5$ by the alternating series for both tails ($15t\le15/8$). At $s=1/8$ the checker verifies $c>es^2$, $(c+es^2)s^4<1$ and
$$
 (4c+6es^2)^2s^2/D^2<(c-es^2)(2-(c+es^2)s^4),
$$
which proves (4) there by factoring $1-f^2$.

From $1/8$ to 16 evaluate the index-390 polynomials and their derivatives on the grid $i/256$. Their combined error in the two coordinates of (4) is below $1/Q$ by the first omitted terms at argument 240 (for the derivative use the differentiated monomial and $16\ge1$ at the maximum). The angular representation gives $|f^{(j)}|\le M_j$. Linear interpolation of the vector therefore costs at most $(M_2+M_3/D)/(8\cdot256^2)$. Every polynomial grid vector has norm below one minus both allowances by exact squared comparison. For $t\ge16$ monotonicity of $S_1$ bounds the vector norm by
$$
 \sum |a_j|(r_j/D)\sqrt{S_1(16r_j)}<91/100.
$$

Now $y(u)=(f(|u|),\sqrt{1-f(|u|)^2})$ is a real unit vector in $\mathbb C^2$. It is smooth at the origin since the radicand begins with $2c|u|^4$, $c>0$, and is analytic in $|u|^2$. Its radial speed is at most $D$, its tangential derivative vanishes, and both complex derivative bounds hold at speed $D$. It has $f''(0)=0$. Its values and derivatives have positive semidefinite Gram matrices for every collection of times and directions because they are actual vectors. Its first component is the transform of a signed sum of normalized circles of radii at least 1. Thus it annihilates every disk-supported continuous test with integrable Fourier transform, including anisotropic tests, by the same inversion argument. The same holds for any other test whose identity follows solely from that support gap.

This excludes a conclusion $1\le C' D$ for $C'<100/61$ from these data alone. In particular $D\pi/2<1$. The example is a relaxation witness. It need not admit finite spectra, the matrix exponential factorization, the full operator-valued translation laws or the projection overlap structure. Those are possible sources of additional constraints. No counterexample to a $\pi/2$ matrix upper bound follows.

## 5. Scope and prior checks

* [Holbrook (1992)](https://doi.org/10.1016/0024-3795%2892%2990047-E) refuted constant one. [Tang v2](https://arxiv.org/abs/2609.09177v2) gives the truncated singular-value bound. The [live SP-07 file](https://raw.githubusercontent.com/ajt60gaibb/OpenProblemsInNLA/main/eigenvalues-and-inverse-problems/SP-07/README.md) dated November 28 further reduces the smaller singular-value weights and still labels the problem partial.
* [Holden’s report](https://raw.githubusercontent.com/ajt60gaibb/OpenProblemsInNLA/main/references/holden-sp-continuations-2026-09-14/SP-07/report.tex) and [review](https://raw.githubusercontent.com/ajt60gaibb/OpenProblemsInNLA/main/references/holden-sp-continuations-2026-09-14/SP-07/independent-review.md) give the strongest finite lower certificate located, $20000000/19281027$ in order 193. Its stationary quotient at the same parameters as here was already computed there. The novelty sought in Section 2 is the missing finite transfer. The prior order-193 certificate is a literature comparison only.
* The starting local signed-angular proof in the repository at revision `88f494b79` gives $200/103$. The present proof uses its Hall vector and angular control. The 12-polynomial test, shifted interpolation, integration-by-parts tail and obstruction are separate calculations. No optimality of the kernel is claimed.
* The search also covered [Parusiński and Rainer](https://arxiv.org/abs/2603.23056), the [JFA Fourier extrapolation problem](https://doi.org/10.1016/0022-1236%2889%2990095-5), [2025 extremal-function work](https://arxiv.org/abs/2504.05205), [its higher-dimensional counterpart](https://arxiv.org/abs/2608.22198), and searches for FoCM, JFA and arXiv follow-ups. These comparisons do not establish priority or improve the auxiliary extrapolation constant. No normal path is assumed. The requested universal upper threshold $\pi/2$ remains out of reach here.
