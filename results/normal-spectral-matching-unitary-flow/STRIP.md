# A finite four-channel construction

We prove $C_{\rm normal}>1.03756$. The [two-line construction](../normal-spectral-matching-two-line-and-barrier/PROOF.md)
suggests pairing neighboring cells and varying the basis slowly. Here two
additional coordinates allow a path of rank-two projections. The selected
labels occupy four different heights. The bound on the [two-line
model](../normal-spectral-matching-paired-tails/TRANSFER.md) does not
apply to this path.

## 1. The finite labels

Use the exact decimal values

```math
s=0.963520,\quad c=0.366643,\quad w=-0.956230,\quad
P=2.59774,\qquad \varepsilon=0.000011.
```

Write
$A_d=\operatorname{diag}(s,s-c,2s+w,-s)$,
$B_d=\operatorname{diag}(0,c,2s,-s-w)$.
The subscript denotes diagonal form. Number the four coordinates from
zero. Put

```math
S(d)=
\begin{pmatrix}p&iq\\q&-ip\end{pmatrix}\oplus I_2,
\qquad p=\sqrt{(1+d)/2},\quad q=\sqrt{(1-d)/2}.
```

We specify a continuous parameter path in Section 4. Write $d_j=d(j/n)$
for its signed tilt parameter, equal to $+1$ near the left end and $-1$
near the right. Take $n$ cells indexed by $0\le j<n$, with coordinates
$r_j,l_j,u_j,v_j$. Define two normal matrices $A_0,B$ of order $4n$.

* On $(r_j,l_{j-1})$ use real part $2jI$ and imaginary part $P$ times
  the first two coordinates of $S(d_j)A_d S(d_j)^*$ for $1\le j<n$.
  The two singletons $r_0,l_{n-1}$ at real positions $0,2n$ have
  imaginary part $Ps$.
* On $(r_j,l_j)$ the second matrix uses real part $(2j+1)I$ and imaginary
  part $P$ times the first two coordinates of $S(-d_j)B_d S(-d_j)^*$.
* In both matrices $u_j,v_j$ have real parts $2j+1,2j$ respectively.
  Their imaginary parts are $P$ times entries 2 and 3 of the corresponding
  diagonal list.

All blocks have scalar real part. Conjugate $A_0$ by a unitary $U_n$ to
obtain $A$. Select the $2n+1$ labels of $A$ at heights $Ps,-Ps$ and
the $2n$ labels of $B$ at heights $0,2Ps$. Their real parts are even
and odd respectively. In any matching at least one pair has both labels
selected. Consequently

```math
d_\infty(A,B)\ge\sqrt{1+P^2s^2}. \tag{1}
```

We will obtain $\limsup_n\|A-B\|\le P(1+\varepsilon)$, allowing a
sequence of increasing orders. The strict rational comparison in
[strip.py](strip.py) then gives the claim in finite dimension.

## 2. A path of reflections

Let $X$ swap two coordinates and set
$J=\operatorname{diag}(1,-1)\oplus X$ and $b=B_d-sI/2$. Then
$A_d=sI-JB_dJ$. For $d=\sin r$, $g=\cos r$, $|r|\le\pi/2$, define

```math
Q_0=
\begin{pmatrix}
g\cos\phi&\sin\phi+i d\cos\phi\\
\sin\phi-i d\cos\phi&-g\cos\phi
\end{pmatrix}\oplus X.
```

Let $R_{ij}(x)$ act on the ordered pair $i,j$ by the rotation with first row
$(\cos x,-\sin x)$. The integer lists `ALPHA`, `BETA`, `GAMMA` in the
checker specify the angles

```math
\alpha=10^{-6}\sum_j a_j\sin((2j+1)\phi),\quad
\beta=10^{-6}\sum_j b_j\cos(2j\phi),\quad
\gamma=10^{-6}\sum_j c_j\cos((2j+1)\phi)
```

with indices starting at zero. For $0\le m\le1$ let

```math
L=R_{02}(m\beta)R_{13}(m\alpha)R_{23}(m\gamma),\qquad
Q=LQ_0L^*,\qquad W=QJ.
```

Here $Q$ is a Hermitian involution, so $W$ is unitary. With subscripts
denoting derivatives put $K=Q_\phi$ and $D=Qb+bQ$. Then
$QKQ=-K$ and $QDQ=D$. The cost we need to control is

```math
\|v W_\phi+W A_d-B_d W\|=\|v K-D\|. \tag{2}
```

It is even and convex in the real speed $v$, so decreasing a nonnegative
speed preserves any upper bound.

It suffices to check $0\le\phi\le\pi/2$ and $r\ge0$. Negating $r$
conjugates the entries. For $Z=\operatorname{diag}(-1,1,-1,1)$ the
specified parities give $Q(\pi-\phi)=-Z\overline{Q(\phi)}Z$. The
derivative has the opposite transformation sign. Thus (2) is unchanged
under reflection of $\phi$ at fixed speed. Extend the speed by reflection
and with period $\pi$. Under translation by $\pi$ we have
$Q(\phi+\pi)=-T Q(\phi)T$ with $T=\operatorname{diag}(-1,-1,-1,1)$.

## 3. Certifying the speed

We first vary $r$ from 0 to $1/10$ with $m=1$, then vary $m$ from
1 to 0 with $r=1/10$. Divide the angle interval into 2400 equal pieces
and these parameter intervals into 40 and 300 pieces respectively.
One edge is shared. At every vertex the checker computes a positive
speed, rounded down, such that (2) is at most one.

**Vertex test.** In the frame of $L$, put $H=L^* b L$ and
$\Omega=L^* L_\phi$. The two matrices are
$D=Q_0 H+H Q_0$ and $K=(Q_0)_\phi+[\Omega,Q_0]$ in this frame.
The checker forms them using Arb complex balls. Both $A=I\pm D$
are positive definite. Indeed it checks that the coefficients of
$\det(xI+A)$ are strictly positive, excluding every nonnegative root.
The Hermitian matrix $A^{-1/2} K A^{-1/2}$ anticommutes with $Q_0$,
so its spectrum has the form $\pm h_1,\pm h_2$. Thus

```math
\det(A+v K)=a-b_1 v^2+c_1 v^4
=a(1-v^2 h_1^2)(1-v^2 h_2^2).
```

Compute $a=\det A$, $c_1=\det K$ and $b_1=a+c_1-\det(A+K)>0$.
The admissible speeds from zero end at

```math
\sqrt{2a/(b_1+\sqrt{b_1^2-4ac_1})}.
```

This includes a zero $h_i$. The exact discriminant is nonnegative, so
taking the absolute value of its ball enclosure before the square root
is valid. Use the smaller of the two lower endpoints, rounded down on
the $10^{-10}$ grid. This enforces both signs of (2).

**Between vertices.** Use bilinear interpolation of the vertex speeds.
The checker proves $0<v\le0.81$ and bounds the absolute first partial
derivatives in $\phi,r,m$ by $0.65,0.35,0.40$ respectively, wherever
they apply. The reciprocal is convex on positive numbers. Therefore
the mean of $1/v$ over $\phi$ is bounded at each parameter by the
largest composite trapezoidal mean of the reciprocal vertex speeds
in any parameter row. Integer ceilings on the same grid certify

```math
\frac1\pi\int_0^\pi \frac{d\phi}{v(\phi)}\le2.597712520<P. \tag{3}
```

Here and below the mean includes the reflected half of the interval.

For each of the three angle series let its $j$-th weight be the sum
of absolute coefficients times frequency to power $j$, including
the factor $10^{-6}$. Let $a_j^*$ be the larger weight of $\alpha,\beta$
plus the weight of $\gamma$. Write $A_j=a_j^*$, and use $A_{\alpha,j},A_{\beta,j}$ for the individual weights. The maximum is valid
because the first two rotations are on orthogonal planes. Product
differentiation bounds the first three $\phi$ derivatives of $Q$ by

```math
q_1=1+2A_1,\quad q_2=q_1^2+2A_2,\quad
q_3=q_1^3+6q_1 A_2+2A_3 .
```

For example the rotation pair has derivatives bounded by the coefficients
of $\exp(\sum_{j\ge1} \max(A_{\alpha,j},A_{\beta,j})x^j/j!)$
times the corresponding factorial, by differentiating each rotation
on its own plane. Multiply these majorants for the factors of $L,L^*$
and use $\exp x$ for $Q_0$. The same first derivative estimate applies
after one or two $r$ derivatives since these act only on $Q_0$.
For $j=1,2$ one has

```math
\|\partial_m^j Q\|\le (2A_0)^j,\qquad
\|\partial_\phi\partial_m^j Q\|
\le q_1(2A_0)^j+2j A_1(2A_0)^{j-1}.
```

Indeed each $m$ derivative inserts a rotation generator times its angle.
A $\phi$ derivative either differentiates the original factors or one
of the inserted generators with its angle.

With $\rho=2\|b\|$, the pure second derivatives of $vK-D$ on each
rectangle are therefore bounded by

```math
\begin{aligned}
B_\phi&=(\rho+1.30)q_2+0.81q_3,\\
B_r&=\rho+(0.70+0.81)q_1,\\
B_m&=(\rho+0.81q_1)(2A_0)^2+0.81\cdot8A_1A_0
 +0.80(2A_0q_1+2A_1).
\end{aligned}
```

Linear interpolation in a coordinate of width $h$ costs at most
$h^2B/8$ by the scalar interpolation remainder applied to unit matrix
elements. The two interpolation operators are contractions, so the costs
add. The checker bounds their sum by $0.000009146418<\varepsilon$.
This bounds (2) by $1+\varepsilon$ throughout both rectangles.

## 4. Finishing the transition

At $m=0$ the two blocks give (2) explicitly as

```math
\max\left\{\sqrt{(s-c)^2+v^2}+c\cos r\,|\cos\phi|,\ |w|\right\}.
```

Indeed the first block of $D$ is $(c-s)Q_0-c\cos r\cos\phi\,I$
on those coordinates, where $K$ is an anticommuting involution.
Keeping the last speed function fixed while increasing $r$ to $\pi/2$
can only decrease the cost. There, interpolate the speed to the
constant $1/P$. The checker verifies $(s-c)^2+P^{-2}<1$ and $|w|<1$.
Convexity of (2) and of the reciprocal keeps both bounds valid,
with (3) now allowing equality at $P$.

Take the reverse of these stages from $r=\pi/2$ to 0, then follow
their conjugates to $r=-\pi/2$. Parameterize each stage linearly on
equal consecutive subintervals of $[1/4,3/4]$ and hold the endpoint
values constant outside. This defines the continuous family in the
cell variable $x$, including $d(x)=\sin r(x)$.

For each $x$ put $\tau=\pi^{-1}\int_0^\pi v^{-1}\,d\phi\le P$.
Let $\phi(x,t)$ invert $t=(2/\tau)\int_0^\phi v^{-1}\,du$ with $v$
evaluated at $u$. This is continuous in $x,t$, continuously differentiable
in $t$ with continuous derivative, and increases by $\pi$ when $t$
increases by $2\pi$. Since $2\phi_t/P=\tau v/P\le v$, equation (2)
still holds with this actual speed. In the constant end regions
$\phi=t/2$ and $L=I$.

## 5. From frozen symbols to finite unitaries

Encode sequences as $\sum_j f_j e^{ijt}$, so $2j$ acts as
$\mathcal D=-2i\partial_t$. Freeze the cell parameters at $x$.
Put $D_l=\operatorname{diag}(1,e^{-it},1,1)$,
$F_A=D_l S(d)$, $F_B=S(-d)$,
$X_A=\operatorname{diag}(0,0,1,0)$ and
$X_B=\operatorname{diag}(1,1,1,0)$. The frozen operators are

```math
F_A(\mathcal D+X_A+iP A_d) F_A^*,\qquad
F_B(\mathcal D+X_B+iP B_d) F_B^* .
```

The factor $e^{-it}$ places the second component of pair $j$ at
cell $j-1$. Use the multiplier

```math
U=F_B e^{-itX_B/2} W e^{itX_A/2} F_A^* .
```

The diagonal phases cancel the real offsets when taking $UA_0-BU$.
Its frozen norm is bounded by the supremum of
$\|2i W_t+iP(W A_d-B_d W)\|\le P(1+\varepsilon)$, by the product
rule and (2). All identities with $\mathcal D$ may first be applied
to trigonometric polynomials.

To see periodicity and implementability, factor
$W=L(Q_0J)(J L^*J)$. With $L=I$ direct multiplication gives
$U=\operatorname{diag}(e^{i(\phi-t/2)},e^{-i(\phi-t/2)},1,1)$.
The extra factors on its left and right are respectively $L$ conjugated
by $F_B e^{-itX_B/2}$ and $J L^* J$ conjugated by $F_A e^{-itX_A/2}$.
Each rotation is an exponential of its angle times a fixed skew
matrix. Under $t\mapsto t+2\pi$ exactly the angles $\alpha,\gamma$
change sign. Their conjugated generators also change sign, since they
join unequal offsets, on the right after the exchange by $J$. Thus $U$
is a product of exponentials of periodic skew-Hermitian generators
continuous in $x,t$ together with their $t$ derivatives. All generators
vanish in the constant end regions.

Here are details justifying the finite passage.

1. Approximate the generators and their $t$ derivatives uniformly by
   taking Fejér means in $t$. The derivative commutes with convolution
   and uniform convergence follows from uniform continuity and the
   approximate identity property on the circle. These means preserve
   skew symmetry and the zero end regions. Products of exponentials
   converge with one derivative by the power series. Thus the frozen
   error can be made arbitrarily small.
2. For each fixed trigonometric generator $\sum_k G_k(x)e^{ikt}$
   use blocks $G_{p-q}((p+q)/(2n))$ in row $p$, column $q$. This is
   exactly skew-Hermitian by $G_{-k}=-G_k^*$. For large $n$ there is
   no coupling through the ends, by fixed bandwidth and the zero end
   regions. Exponentiate these matrices and take the indicated product
   for $U_n$. The resulting matrix is exactly unitary.
3. For the norm estimate only, replace these exponentials by Taylor
   polynomials of fixed large degree. The errors in the product and
   its commutator with $\operatorname{diag}(2jI)$ tend uniformly to zero
   as the degree increases. In fact each generator has norm at most
   $\sum_k\sup_x\|G_k(x)\|$ by the shift decomposition, and the commutator
   has the analogous bound weighted by $2|k|$. A power of degree $h$
   contributes at most $h$ times the latter bound times the first to
   power $h-1$. The factorial tails converge. The remainders of $A_0,B$
   after removing the common $2jI$ are uniformly bounded. This proves
   uniform approximation of the whole difference and also applies to
   the frozen symbols.
4. The resulting difference has fixed bandwidth $w_*$ and can be
   extended to all integer cells, using the constant end values.
   The finite block reduces the extension because the boundary pairs
   are diagonal. On vectors supported in any interval of $L_*$ cells
   the difference is uniformly approximated as $n\to\infty$ by its
   frozen version at the left endpoint divided by $n$. Indeed the
   finitely many shifts in each product sample arguments within
   $(L_*+O(1))/n$ of that value. All coefficient functions are uniformly
   continuous and the commutator contributes only fixed shift weights.
   Parseval bounds the frozen norm by its maximum symbol norm.
   Restrict a finitely supported input to every such interval and sum
   the squared estimates. Each input coordinate is counted $L_*$ times.
   Each output agrees with the full output on the interior, contributing
   $L_*-2w_*$ copies. The norm loss is at most
   $\sqrt{L_*/(L_*-2w_*)}$.

First fix the two approximations to any desired accuracy, then choose
$L_*$ large and finally $n$ large. This yields finite pairs satisfying
(1) with norm arbitrarily close from above to $P(1+\varepsilon)$ or
smaller. Since $\sqrt{s^2+P^{-2}}/(1+\varepsilon)>1.03756$ strictly,
some finite pair has ratio above $1.03756$. The argument supplies no
small order for such a pair.
