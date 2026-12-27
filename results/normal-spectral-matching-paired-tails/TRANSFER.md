# How far can the two-line transfer go?

## 1. The transfer value

For $b,c\ge0$, $b+c<1$, put

```math
T(b,c)=\frac{2}{\pi}\int_0^{\pi/2}
\frac{du}{\sqrt{(1-c\cos u)^2-b^2}},
\qquad F(b,c)=\sqrt{(b+c)^2+T(b,c)^{-2}}.
```

The [finite two-line transfer theorem, Section 2](../normal-spectral-matching-two-line-and-barrier/PROOF.md)
gives $C_{\rm normal}\ge F(b,c)$ for every such pair. It uses a finite
chain with one extra selected label on the even side and approximation
of a periodic phase by a finite-band unitary construction. The general
transfer theorem is the only input about finite realization here.
In particular, we invoke its limit over finite orders, without assigning
a specific order to the new witness.

We prove

```math
1.03730541764380 < \sup_{b,c} F(b,c) < 1.03730541764381 .
```

Only the left inequality transfers to a bound on the matrix constant.

## 2. A stationary obstruction beyond opposite diagonal phases

Here is the precise class to which the right inequality also applies.
Let $X,Y,Z$ be the Pauli matrices, so for $a\in\mathbb R^3$ the matrix
$a\cdot\sigma=a_1X+a_2Y+a_3Z$ satisfies
$(a\cdot\sigma)(b\cdot\sigma)=(a\cdot b)I+i(a\times b)\cdot\sigma$.
Let $e=(1,0,0)$ and $V(t)$ be any continuously differentiable
$2\pi$-periodic unitary of order two. Set

```math
W(t)=V(t)e^{itZ/2},\quad n(t)\cdot\sigma=W(t)XW(t)^*,
\quad H(t)=2iW'(t)W(t)^* .
```

Here $n$ is a periodic unit vector. Take nonnegative heights $B,C_A,C_B$,
write $C=(C_A+C_B)/2$, and define cost and selected separation by

```math
P=\max_t\left\|H(t)+i\left(BI+\frac{C_A n(t)+C_B e}{2}\cdot\sigma\right)\right\|,
\qquad S=\sqrt{1+(B+C)^2}.
```

These are the frozen central block and selected-label separation from
the two-line model with separate off-diagonal heights. Indeed the
real part of the frozen difference is $2iV'V^*-VZV^*=H$,
and conjugating the matrix with upper off-diagonal $e^{it}$ gives
$n\cdot\sigma$. The selected heights differ by $B+C$ at horizontal gap
one. The result below bounds this particular ratio $S/P$.

**Proposition.** If the loop $n$ visits both $e$ and $-e$, then
$S/P\le\sup F$. This covers all diagonal phase pairs with zero total
determinant winding. Their individual windings are $k,-k$, so the
upper off-diagonal of $W X W^*$ has winding $1+2k$ and traverses the
whole unit circle. The proposition also allows nondiagonal mixing
subject to the two visits.

**Proof.** Write $H=h_0 I+h\cdot\sigma$ and
$y=(C_A n+C_B e)/2$. For a unit vector $a$ perpendicular to $y$,
let $q=h\cdot a$. We claim

```math
P\ge \sqrt{B^2+q^2}+|y|.
```

In fact the square of the norm at that point is
$h_0^2+|h|^2+B^2+|y|^2+2|h_0h+By-h\times y|$ by the Pauli product
identity. Apply a
norm-preserving reflection. When $y\ne0$, conjugate by the Pauli
matrix in direction $y$ (a half-turn fixing $y$), take the adjoint
and negate. This keeps the imaginary part and sends the real part
to $-h_0 I+(h-2(h\cdot\hat y)\hat y)\cdot\sigma$.
Average the original and reflected matrices. Convexity of the norm
bounds the average by $P$ and its real part is exactly the component
of $h$ perpendicular to $y$. The squared norm formula now gives
$(\sqrt{B^2+|h_\perp|^2}+|y|)^2$, proving the claim. For $y=0$
the claim follows by diagonalizing $H$.

Let $r=\arccos(n\cdot e)$. This angle is Lipschitz as a spherical
distance. From $n'=h\times n$ we obtain
$|r'|=|h\cdot(n\times e)|/|n\times e|$ away from the poles.
This direction is perpendicular to $y$. At the poles $r'=0$ almost
everywhere on the corresponding level sets. Also

```math
|y|^2=C^2\cos^2(r/2)+\frac{(C_A-C_B)^2}{4}\sin^2(r/2).
```

It follows that $P\ge\sqrt{B^2+(r')^2}+C\cos(r/2)$ almost everywhere.
In particular $P\ge B+C$ by the visit to $e$. For $P'>P$, integrate
the speed inequality over the two arcs going from $0$ to $\pi$ and
back, using the primitive of the reciprocal maximum speed. This costs
at least

```math
2\pi\ge 2\int_0^\pi\frac{dr}{\sqrt{(P'-C\cos(r/2))^2-B^2}}
=\frac{2\pi}{P'}T(B/P',C/P').
```

Hence $S/P'\le F(B/P',C/P')$. Let $P'$ decrease to $P$. The loop
has positive cost because it visits distinct poles. This proves the
proposition.

Conversely, for given $b,c$, set $P=T(b,c)$, $B=bP$, $C_A=C_B=cP$.
Choose an increasing phase $r$ from zero to $2\pi$ with
$r'=\sqrt{(P-C|\cos(r/2)|)^2-B^2}$. The traversal time is exactly
$2\pi$ by the defining integral. Set $V=\exp(i(r-t)Z/2)$.
Now $H=-r'Z$ and $|y|=C|\cos(r/2)|$, perpendicular to the real
Pauli direction. The cost is identically $P$ by the same norm formula.
Thus the supremum for the stated stationary class equals $\sup F$.

The two visits matter. We have no proof that every stationary loop or
every finite Hall obstruction can be reduced to this class.

## 3. Certifying the continuous optimization

The integrand of $T$ is log-convex in $(b,c)$, because its logarithm
is minus one half the sum of the logarithms of the positive affine
functions $1-c\cos u\pm b$. In particular it is convex, hence so is
$T$. At a rational point $(b_0,c_0)$ let $g,h$ be its two partial
derivatives and $a=T(b_0,c_0)-gb_0-hc_0$. With $s=b+c$ this gives

```math
T(b,c)\ge a+gb+hc\ge\min\{a+gs,a+hs\}.
```

For each line $L$ in the minimum, positivity on a closed interval follows
from the endpoints. On such an interval $s^2+L(s)^{-2}$ is convex.
It suffices to check both expressions at both endpoints. A finite list
of strict upper bounds gives a uniform strict bound on the supremum,
even at the open boundary $s=1$.

Each row of [tangents.txt](tangents.txt) gives the right endpoint and
the two coordinates of the point of tangency, all in units of $10^{-16}$.
The first interval starts at zero and the next starts at the preceding
endpoint. [transfer.py](transfer.py) checks strict ordering, complete
coverage up to one and all 252 comparisons. The points were chosen
numerically near minima at fixed sum. No optimality assumption enters
the checks.

The lower witness uses $(b,c)=(5925540497628352,3727654794129231)/10^{16}$.
To enclose the integral and derivatives, replace cosine by sine by
reflection, then set $x=\tan(u/2)$, $t=2x/(1+x^2)$, $z=1-ct$ and
$v=z^2-b^2$. The three integrands on $[0,1]$ including the normalization
are

```math
\frac{4}{\pi(1+x^2)\sqrt v}\left(1,\frac b v,\frac{tz}{v}\right).
```

Differentiation under the integral holds locally since $b+c<1$.
Arb integration uses 128-bit working precision and checks the analytic
branch of the square root on complex boxes. The verifier requires finite
enclosures and strict ball comparisons throughout.
