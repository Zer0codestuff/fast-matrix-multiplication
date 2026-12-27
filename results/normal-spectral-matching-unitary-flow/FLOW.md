# A unitary-flow certificate for spectral matching

For equally sized complex normal $A,B$ write $E=A-B$. We prove

```math
d_\infty(A,B)<1.43\,\|E\|,\qquad
d_\infty(A,B)<1.88026\,w(E)
```

whenever $d_\infty>0$. The norm is the Euclidean operator norm and
$w(E)=\max_{\|x\|=1}|x^*Ex|$. The first proof needs both complex
coordinate derivatives of the entire unitary map. The second uses
the [earlier scalar argument](../normal-spectral-matching-paired-tails/UPPER.md)
on a finer grid.

## 1. Matching and the radial filter

Rescale by the positive matching distance, so it equals one. Put
$H_A(u)=u_1\operatorname{Re}A+u_2\operatorname{Im}A$, using Hermitian
parts. For $u=t(\cos\theta,\sin\theta)$ set

```math
Y(t,\theta)=e^{iH_B(u)}e^{-iH_A(u)},\qquad y=Yx,\qquad a=P_0y
```

for a constant unit input $x$, where $P_0$ is projection onto the constant
Fourier mode in circle $L^2$ with normalized measure. For the operator
estimate suppose $\|E\|\le D=100/143$. Use the filter

```math
W(z)=(1-h)(1-|z|^2)_+^{3/2}+h(1-|z|^2)_+^{5/2},\qquad h=7/25 .
```

In the planar convention $\widehat W(u)=(2\pi)^{-1}\int W(z)e^{-iu\cdot z}\,dz$
put $k(t)=t\widehat W(t,0)$. Section 3 of the
[paired-tail proof](../normal-spectral-matching-paired-tails/UPPER.md)
gives $k\in L^1$ and

```math
k(t)=t\int_{-1}^1 P(s)\cos(ts)\,ds,\qquad
P(s)=\tfrac3{16}(1-h)(1-s^2)^2+\tfrac5{32}h(1-s^2)^3 .
```

With unitary eigenbases $F,G$ of $A,B$ and respective labels $\alpha_i,\beta_j$,
Fourier inversion gives the matrix of $x\mapsto\int_0^\infty k a\,dt$
in these bases as $[W(\beta_j-\alpha_i)(G^*F)_{ji}]$. Every determinant
term vanishes because each permutation contains a distance at least one.
There must be a unit input for which the integral is zero. We prove that
every unit input gives a norm greater than $10^{-4}$.

## 2. A moving angular operator

Use real inner products given by the real parts of complex inner products.
Let $Y$ also denote its multiplication operator. In the following
identities the angular derivatives act on smooth circle functions.
For $t>0$ define

```math
Q=-i\partial_\theta,\quad R=YQY^*,\quad H=Y_tY^*,\quad
J=(Q-R)/t=-iY_\theta Y^*/t .
```

The operator $H$ is skew-adjoint, $J$ is self-adjoint and
$R'=HR-RH$. Since the two Hermitian parts of each normal matrix
commute, differentiating $Y$ in the two Cartesian coordinates puts
$-i\operatorname{Re}E$ and $-i\operatorname{Im}E$ between the same
two unitary factors. Polar differentiation therefore gives

```math
\|H+J\|,\ \|H-J\|\le D. \tag{1}
```

Indeed the two combinations use $E$ and $E^*$ up to phases.
This is where the proof uses the operator norm. In particular
$\|H\|\le D$ and $y'=Hy$, $Ry=0$.

For parity bookkeeping replace $Y(t,\theta)$ by
$Y(t,\theta)\oplus Y(t,-\theta)$ and $x$ by $(x,x)/\sqrt2$.
The norm of the constant-mode integral is unchanged. Under reflection
of the circle followed by exchange of the summands, $y$ is even,
$H$ preserves parity and $Q,R,J$ reverse parity. Both bounds in (1)
hold on the doubled space.

Split $y=a+e+u$ into modes $0$, $|j|=1$, $|j|\ge2$. Here $u$ denotes
the high-mode part for the rest of the proof. Put $f=Qe$, so $Qf=e$.
Define the constant-mode memory $z(t)=\int_0^t \widetilde k(s)a(s)\,ds$
using the polynomial approximation in Section 3. Introduce

```math
X=(a,e,u,z),\qquad d_i=t\langle X_i,Jf\rangle\quad(i=0,1,3).
```

The product rule for $Q-R=tJ$ gives the key identity

```math
\begin{aligned}
d_i'={}&t\big(\langle X_i',Jf\rangle+\langle JX_i,f'\rangle\big)
 +\langle HX_i,e\rangle+\langle QX_i,Hf\rangle\\
 &-t\big(\langle HX_i,Jf\rangle+\langle JX_i,Hf\rangle\big).
\end{aligned} \tag{2}
```

In fact $-\langle X_i,R'f\rangle=\langle HX_i,Rf\rangle+
\langle RX_i,Hf\rangle$. For the three indicated indices $QX_i$ is
respectively $0,f,0$. This relation couples the motion of the chosen
column to that of other vectors under the same unitary.

## 3. The short integral

Take $T=241/50$ and divide $[0,T]$ into 64 equal cells of width $b=T/64$.
At endpoints and midpoints use the degree-35 Taylor sum for $k$ at
zero rounded down to a multiple of $10^{-14}$. Interpolate these three
values quadratically on each cell to obtain $\widetilde k$.
Write $\mu_j=\int_{-1}^1 s^{2j}P(s)\,ds$. The Taylor remainder is at most
$\mu_0 T^{37}/36!<10^{-14}$ by expanding cosine through degree 35.
The sum of absolute Lagrange basis values is at most two.
The third derivative of $k$ is bounded by $(3+T)\mu_1$, and the integral
of $|x(x-1/2)(x-1)|$ on $[0,1]$ is $1/32$. Thus

```math
\int_0^T |k-\widetilde k|
\le T\big((3+T)\mu_1 b^3/192+4\cdot10^{-14}\big)
<0.0000021. \tag{3}
```

The continuous piecewise quadratic vector $p$ in [flow.txt](flow.txt)
defines the potential

```math
V(t)=p(t)\cdot
(1,\|e\|^2,\|u\|^2,\|z\|^2,\langle a,z\rangle,d_0,d_1,d_3).
```

The data give $V(0)=72344909/2000000000$ and $V(T)=\|z(T)\|^2$.
At zero, $e=u=z=0$ and $tJ$ vanishes by (1). We certify $V'\ge0$
on each open cell. Here are all the ingredients of [flow.py](flow.py).

* Work with the even list $(a,e,u,a',e',u',Ha,He,Jf,z,Hz)$ and the
  odd list $(f,f',Hf,Ja,Je,Ju,Jz)$. Use $Hu=a'+e'+u'-Ha-He$,
  $z'=\widetilde k a$, and replace the constant one in $p'_0$'s term
  by $\|a\|^2+\|e\|^2+\|u\|^2$. Apply (2) to the last three coordinates.
* Add arbitrary multiples of 34 zeros. The three groups $(a,a',z)$,
  $(e,e')$, $(u,u')$ are pairwise orthogonal across groups. The Gram
  matrices of $(f,f')$ and $(e,e')$ agree. Also $\langle f,Hf\rangle=0$,
  the symmetric part of $[\langle X_i,HX_j\rangle]$ vanishes, and
  $\langle X_i,Jf\rangle=\langle JX_i,f\rangle$.
* Put $S=Ja+Je+Ju$. Since $tS=Qy=f+Qu$, the inner products of
  $tS-f$ with $f,f'$ vanish. Add multiples of these two zeros.
* Subtract nonnegative combinations of the three tests below. For a
  matrix test this means the trace pairing with a positive semidefinite
  multiplier. Write $\operatorname{Gr}$ for the real Gram matrix.

```math
\begin{aligned}
&D^2\operatorname{Gr}(X,f)-\operatorname{Gr}\big((H+J)(X,f)\big)\succeq0,\\
&t^2\|S\|^2-\|f\|^2-4\|u\|^2\ge0,\\
&\operatorname{Gr}(RZ)-[\langle RZ_i,Z_j\rangle]_{ij}\succeq0,
\qquad Z=(a,e,z,f).
\end{aligned}
```

The first follows from (1), the second from the frequencies of $u$.
For the third, $R$ is unitarily equivalent to $Q$ and $j^2-j\ge0$
for all integer $j$. Its listed images are $-tJa,f-tJe,-tJz,e-tJf$.

Each file row contains 372 integers in units of $10^{-11}$. In order
the blocks have (Bernstein degree, number of entries per coefficient)
$(2,8),(5,34),(4,2),(5,15),(3,1),(3,10)$. They give the potential,
the two groups of equality multipliers and the three tests above.
Symmetric matrices are stored by successive upper-triangular columns.
The checker verifies shared endpoint values of $p$ and positive
definiteness of each test multiplier coefficient.

After these operations the derivative is bounded below by the sum of
two quadratic forms on the even and odd lists. Their matrix coefficients
have degree at most five in the local cell coordinate. In particular
$t\,p_j\widetilde k$ has degree at most five. The function `form` returns
twice the matrices with the common integer scaling retained. Evaluating
at $0,1/5,\ldots,1$ and inverting the rational Bernstein evaluation
matrix recovers all coefficients exactly. Fraction-free elimination
verifies positive definiteness of all 768 matrices. The Bernstein basis
is nonnegative throughout the cell. The numerical optimization that
found the multipliers plays no part in this test.

Hence $\|z(T)\|\ge\sqrt{V(0)}>0.19019$.

## 4. Tail and numerical radius

The [integer dynamic program](dynamic.py) reuses the sample enclosures
and sine-pair tail estimate of [Sections 2, 3 and 5](../normal-spectral-matching-paired-tails/UPPER.md).
For clarity, let $H_0$ be a mesh denominator, $T_1$ the final cutoff,
$\eta=D/H_0$ and $K_0=10^{17}$. For a real projection of a unit path
of speed at most $D$, its angle to a fixed unit vector is $D$-Lipschitz
by spherical distance. Use common independent uniform shifts of time
within a cell and of angle within one mesh step. Rounding the shifted
angle down gives successive integer indices differing by at most one.
The expected cosine is the linear interpolation of cosine at the two
adjacent grid points, within $\eta^2/8$ of the true value.

With integer cell weights $w_i$ and integer approximations $c_j$ to
$K_0\cos(j\eta)$ the backward minimum is

```math
V_i(j)=w_i c_j+\min_{|\ell-j|\le1}V_{i+1}(\ell)
```

with zero terminal values. Divide the resulting minimum by $K_0^2$.
The sample error includes the infinite tail and the variation allowance
for the whole grid, which also bounds any suffix. Add the rounding
allowance $(\eta^2/8+2/K_0)\sum|w_i|/K_0$ on the retained cells.

For the operator tail take $H_0=100$, $T_1=900$ and the first complete
sine block starting at $573\pi/2$. Keep only cells from $T$ onwards.
The initial angle is free. Apply the lower estimate to the negative
unit direction of the tail integral, viewed as a constant angular
vector against $y$. This proves

```math
\left\|\int_T^\infty k a\,dt\right\|<0.190068 .
```

Together with (3), the full norm exceeds
$0.19019-0.0000021-0.190068>10^{-4}$, contradicting Section 1.

For the numerical radius take $D=100000/188026$, $h=553/5000$,
$H_0=320$, $T_1=3184$ and start the complete sine blocks at $2027\pi/2$.
Assume $w(E)\le D$ for the speed there. Hall's theorem at distance
strictly below one gives two label sets whose sizes sum to more than
the order, with all cross distances at least one. Their spectral
subspaces have a common unit vector $x$. Fourier inversion gives
$\int_0^\infty k(t)\operatorname{Re}\langle x,a(t)\rangle\,dt=0$.
The scalar angle now starts at zero and the radial speed is at most
$w(E)$. The first index is zero or one, with probability of one at
most $1/2$ by averaging the time shift. Thus the starting lower bound
is $(V_0(0)+\min(V_0(0),V_0(1)))/(2K_0^2)$. After all error allowances
the checker proves a margin above $5.6\cdot10^{-7}$. This contradicts
the zero integral and finishes the second estimate after rescaling.
