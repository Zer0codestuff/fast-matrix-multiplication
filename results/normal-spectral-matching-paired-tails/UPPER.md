# Two upper bounds from one tail estimate

## 1. The two paths

Divide both matrices by their positive matching distance, so the distance
is now one. Write $H_A(u)=u_1\mathrm{Re}\,A+u_2\mathrm{Im}\,A$ with
Hermitian real and imaginary parts. For a unit vector $x$ put

```math
y(u)=e^{iH_B(u)}e^{-iH_A(u)}x,\quad
v(t)(e)=y(te),\quad m(t)=\int_{S^1}v(t)(e)\,de,
```

with normalized circle measure. In the circle $L^2$ space $v$ is a unit
vector and $m$ its orthogonal projection onto constants. Normality makes
the two parts of each matrix commute. Differentiating gives directional
speed at most $\|H_E(e)\|\le w(E)$ for unit $e$, and the sum of squared
coordinate speeds is at most $J(E)^2$. In particular $v$ has speed at most
either bound. We use two different consequences of failed matching.

* **Operator norm.** For a radial continuous filter $W$ vanishing at radii
  at least one, put $k(t)=t\widehat W(t,0)$ in the planar Fourier convention
  with factor $1/(2\pi)$ and phase $-iu\cdot z$. If $k$ is integrable,
  Fourier inversion identifies the map $x\mapsto\int_0^\infty k(t)m(t)\,dt$
  in the input and output eigenbases with
  $[W(\beta_j-\alpha_i)(G^*F)_{ji}]$, where $F,G$ are the unitary
  eigenbases. Every determinant term vanishes. Choose a unit kernel vector.
* **Numerical radius.** Hall's theorem gives two sets of spectral labels
  with total size greater than the order and all cross distances at least
  one. Take $x$ in the intersection of their spans, of norm one.
  Then $g(t)=\mathrm{Re}\langle x,m(t)\rangle$ satisfies
  $\int_0^\infty k(t)g(t)\,dt=0$ by the same inversion on the zero block.
  Its angle $\theta(t)=\arccos g(t)$ starts at zero and is $w(E)$-Lipschitz
  by spherical distance in the realification of the circle space.

In both cases the integrand multiplying $k$ is a contraction $z(t)$ of
a unit path, with zero weighted integral. Denote the assumed speed bound by
$D<1$. In the first case we assume $J(E)\le D$, in the second $w(E)\le D$.

## 2. A sharp leading tail estimate

On a block $[l,r]$ of length $\pi$ centered at an integer multiple $u$ of
$\pi$, pair $u-x$ with $u+x$. Spherical distance is at most $2Dx$,
so the chord after projection is at most $2\sin(Dx)$ for $0\le x\le\pi/2$.
Consequently

```math
\left\|\int_l^r \sin(t)z(t)\,dt\right\|
\le 2\int_0^{\pi/2}\sin x\sin(Dx)\,dx
=\pi M(D),\qquad M(D)=\frac{2D\cos(\pi D/2)}{\pi(1-D^2)}.
```

For the weight $t^{-2}$ first use the constant $r^{-2}$. The remainder
costs at most $2(l^{-2}-r^{-2})$ since the absolute sine integrates to
two. The constant part costs at most $M(D)\int_l^r t^{-2}dt$.
Sum from $U=573\pi/2$ and charge the initial segment from $T=900$ to $U$
at full magnitude. This gives

```math
\left\|\int_T^\infty \frac{\sin t}{t^2}z(t)\,dt\right\|
\le \frac{M(D)}{T}+\frac{U-T+2}{T^2}.
```

The leading coefficient is optimal for the speed hypothesis alone.
Take $\phi(t)=D\arcsin(\sin t)$ and the unit path
$(\sin\phi(t),\cos\phi(t))$. The first coordinate attains equality
on every unweighted block. Its product with $\sin t$ is periodic
of mean $M(D)$, so subtracting the mean and integrating the bounded
primitive by parts gives a weighted remainder $O(T^{-2})$. Smooth
periodic mollification of the angle preserves the speed limit and
approaches the same coefficient. This sharpness argument concerns
the tail estimate alone.

## 3. Two filters and their common error calculation

Use $W=(1-a)(1-|z|^2)_+^{3/2}+a(1-|z|^2)_+^{5/2}$.
As in [the earlier proof, Section 3](../normal-spectral-matching-below-one-point-four-nine/PROOF.md),
its marginal divided by $2\pi$ on $[-1,1]$ is

```math
P(s)=\tfrac3{16}(1-a)(1-s^2)^2+\tfrac5{32}a(1-s^2)^3 .
```

Integrating $t\int P(s)\cos(ts)\,ds$ by parts gives $k=-f'$ with

```math
f(t)=-3(1-a)\frac{\cos t}{t^2}+(3-18a)\frac{\sin t}{t^3}
-45a\frac{\cos t}{t^4}+45a\frac{\sin t}{t^5}.
```

The checker verifies the removable value $f(0)=1$, the canceled negative
powers, and the coefficients $d_j=2(-1)^{\lfloor j/2\rfloor}P^{(j)}(1)$
of $k$ multiplying $t^{-j}$ times sine for even $j$ and cosine for odd $j$.
Only $2\le j\le6$ occur, so $k$ is integrable. Multiply the bound of
Section 2 by $|d_2|$ and add $\sum_{j=3}^6 |d_j|/((j-1)T^{j-1})$
to obtain the tail debit $B_T$.

Take cells of width $b=1/H$ and uniform cell means $z_i$.
Let $V_2$ bound $\int_0^\infty|k''|$. On $[0,5]$ integrate
$(t+2)\int P$. Beyond five differentiate the elementary expansion twice,
sum absolute values and integrate each power separately.
On a cell $I$ the supremum of $|k'|$ is at most the absolute endpoint
slope plus $\int_I|k''|$. Symmetrizing the covariance gives

```math
\left\|\int_I k(t)(z(t)-z_I)\,dt\right\|
\le\frac{D\sup_I|k'|}{2b}\int_I\int_I|s-t|^2\,ds\,dt
=\frac{Db^3}{12}\sup_I|k'|.
```

With $K=10^{17}$ enclose $Kf(ib),Kk(ib)$ to within two units by integers
$F_i,C_i$. Write $\kappa_i=(F_i-F_{i+1})/K$ and $N=TH$. Thus

```math
\left\|\sum_i\kappa_i z_i\right\|\le
\epsilon=B_T+\frac{Db^2}{12}
\left(\frac{\sum_i|C_{i+1}-C_i|+4N}{K}+bV_2\right)+\frac{4N}{K}.
```

For reproducibility, `samples` uses the degree-32 Taylor rotation at
$b$ truncated on the grid $1/B$, $B=10^{48}$. Each Taylor remainder
is below $1/B$. Truncation adds less than one grid unit per coordinate,
giving rotation error below $3/B$. The running modulus stays below
two by induction, since each step including coordinate floors adds
at most $8/B$ error and $8N<B$. The code checks
$8NK\sum_j|c_j|H^j<B$ for both coefficient lists before the final
floor, which proves the two-unit enclosure. Machin's identity with
alternating series bounds encloses $\pi$. The even Taylor polynomial
through degree 32 bounds cosine from above on $[0,4]$ by the
alternating remainder, also used to bound $M(D)$.

## 4. Constant-mode correction for the operator estimate

Take $H=48$, $a=29/125$, $D=100000/148975$. Use the unchanged lists
$p,q$ from [the previous certificate](../normal-spectral-matching-below-one-point-four-nine/verify.py)
in units of $10^{-11}$. Write $v=m+h$ with $h$ mean zero in angle.
Let $L$ be the weighted path Laplacian with edges $q_i$ plus diagonal
$p_i$. Let $\ell_i,r_i$ be the incident edge weights, duplicating the
nearest weight at either boundary. Put

```math
A_i=\left(\frac{6i^2+4i+1}{12\ell_i}+\frac{6i^2+8i+3}{12r_i}\right)^{-1},
\qquad L_q=\sum q_i+(q_0+q_{N-2})/2.
```

The [circle energy estimate, Section 2](../normal-spectral-matching-below-one-point-four-nine/PROOF.md)
holds for any $D$. Polar differentiation and the circle Poincare
inequality give $\|v'\|^2+t^{-2}\|h\|^2\le D^2$. Integrate against the
linear interpolant of the edge weights, extended constantly over the
first and last cells. Cauchy-Schwarz for adjacent
cell means using triangular weights, and for $h$ using the reciprocal
interpolant bounded by the interpolation of reciprocals, yield

```math
\sum q_i\|v_{i+1}-v_i\|^2+\sum A_i\|h_i\|^2\le D^2b^2L_q,
\qquad 1-D^2b^2/12\le\|v_i\|^2\le1 .
```

The second estimate is the within-cell variance bound. Use
$\delta=6/100000$ and $R=3092/10$. The two certified positive forms are

```math
L+\mathrm{diag}(A_i),\qquad
L_\delta+R\kappa\kappa^T,\quad L_\delta=L+\delta e_0e_0^T .
```

The extra payment $\delta\|m_0\|^2\le\delta$ permits a smaller penalty
on the tail error. Applying the forms to $h_i$ and $m_i$ respectively
and summing gives a nonnegative quantity bounded above by $-\Delta$,
where the checker proves

```math
\Delta=-\sum p_i-\delta-R\epsilon^2
-D^2 b^2\left(L_q-\tfrac1{12}\sum\min(p_i,0)\right)>4\cdot10^{-6}.
```

For the first form all tridiagonal pivots are positive. The shifted
matrix $L_\delta$ has one negative pivot and
$1/R+\kappa^TL_\delta^{-1}\kappa<0$. These signs imply the second
positive form by the two Schur complements of the block matrix with
top block $L_\delta$, last column $\kappa$ and corner $-1/R$.
`certify` uses [the earlier outward elimination, Section 5](../normal-spectral-matching-below-one-point-four-nine/PROOF.md)
on the $10^{-70}$ grid in both orders, shifting only the radial pivot
at original index zero. Both runs give the same negative sign.
The contradiction proves $d_\infty<1.48975J(E)$ after rescaling.

## 5. Numerical radius

Take $H=110$, $a=553/5000$, $D=10000/18803$ and $\eta=D/H$.
Apply Section 3 with $z=g$. Use independent uniform shifts
$u\in[0,b)$ and $s\in[0,1)$, shared across all cells. Then
$j_i=\lfloor\theta(ib+u)/\eta+s\rfloor$ changes by at most one
between neighbors. All states fit the table because $\theta\le\pi$.
The initial state is zero or one and its probability of being one
is at most $\mathbb E[u/b]=1/2$.

Put $w_i=K\kappa_i$ and let $c_j$ approximate $K\cos(j\eta)$ within
two units by the Taylor bound above and integer truncation.
Backward minimization from zero terminal costs uses

```math
V_i(j)=w_i c_j+\min_{|\ell-j|\le1}V_{i+1}(\ell).
```

Averaging over the phase shift linearly interpolates cosine, costing
at most $\eta^2/8$ by the second derivative bound. Averaging over time
gives the cell means. Thus the following checked inequality contradicts
the upper bound $\epsilon$ on the magnitude of the weighted sum.

```math
\frac{V_0(0)+\min(V_0(0),V_0(1))}{2K^2}
-\left(\eta^2/8+2/K\right)\sum_i|\kappa_i|-\epsilon>12\cdot10^{-6}.
```

Rescaling gives $d_\infty<1.8803w(E)$ whenever the distance is positive.
