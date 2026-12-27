# The sharp spectral matching constant in order three

For complex normal matrices let $d_\infty$ be the minimum over bijections between the eigenvalue lists, with multiplicities, of the largest paired distance. Write $\Vert\cdot\Vert$ for the spectral norm.

**Theorem.** The exact order-three constant is

```math
\boxed{C_3=\sqrt{28/27}.}
```

All extremal pairs with positive matching distance are equivalent to the pair in Section 5 under simultaneous unitary similarity, a common complex affine change of the eigenvalues with nonzero slope, and possibly simultaneous complex conjugation.

In any dimension, suppose a unit vector belongs both to an $A$-spectral subspace supported on at most two eigenvalues and to a $B$-spectral subspace supported on at most two eigenvalues. If every cross distance between these two sets is at least $\delta$, then

```math
\delta\le\sqrt{28/27}\,\|A-B\|.
```

In particular this covers Hall obstructions with at most two distinct values on each side.

[Tang, Section 3, question 2](https://arxiv.org/html/2609.09177v2) asks whether the Krause lower bound is sharp in order three. The [November 28 SP-07 update](https://raw.githubusercontent.com/ajt60gaibb/OpenProblemsInNLA/main/eigenvalues-and-inverse-problems/SP-07/README.md) gives $C_3\le\sqrt{7/5}$. [Holden, September 13](https://raw.githubusercontent.com/ajt60gaibb/OpenProblemsInNLA/main/references/holden-continuations-2026-09-13/SP-07/report.tex) already gives a size-three reduction for the two-value Hall case and a larger ratio in dimension seven. Here we prove the sharp upper bound directly and classify equality in order three. This leaves the unrestricted dimension-independent constant open and the repository's universal bounds (most recently $941/500 = 1.882$ in [normal-spectral-matching-tight-sandwich](../normal-spectral-matching-tight-sandwich/README.md)) unchanged.

## 1. Two simultaneous norm constraints

It suffices to prove the subspace assertion for $\delta=1$ by rescaling. Indeed, for positive $d_\infty$, join eigenvalue labels at distances strictly less than $d_\infty$. A perfect matching is impossible, so Hall's theorem gives subsets on opposite sides of combined size greater than the order, with all cross distances at least $d_\infty$. The corresponding spans in orthonormal eigenbases intersect nontrivially. In order three we can trim the sizes to sum to four. A singleton on one side suffices for the bound with constant one, by expanding a common unit vector in the other eigenbasis. The other possibility has two labels on each side.

Let $E=A-B$, $h=27/28$, $e=1-h$. Assume $\Vert E\Vert^2\le h$ and a common unit vector $\xi$ with the stated separation. We will force $\Vert E\Vert^2=h$ and determine the equality data. A vector supported on a single eigenvalue on either side would give $\Vert E\Vert\ge1$. Thus its two nonzero spectral projections on each side, individually normalized, give isometries $F,G$ with two columns, eigenvalues $\alpha_i,\beta_j$, and

```math
\xi=F u=G v,\quad u,v\in\mathbb R^2_{>0},\quad \|u\|=\|v\|=1.
```

Define $Y=F^*G$, $X=\operatorname{Re}Y$ entrywise, $d_{ij}=\alpha_i-\beta_j$, $C_{ij}=X_{ij}d_{ij}$. Since $Yv=u$ and $Y^*u=v$, we have

```math
Y=uv^T+\omega u_\perp v_\perp^T,\qquad |\omega|\le1,
\qquad u_\perp=(-u_2,u_1)^T
```

and likewise for $v_\perp$. Two constraints hold simultaneously,

```math
\begin{aligned}
\|C\|&\le\|E\|,\\
J:=\sum_{ij}u_i v_j X_{ij}|d_{ij}|^2
&=\tfrac12(\|E\xi\|^2+\|E^*\xi\|^2)\le h.
\end{aligned} \tag{1}
```

The first follows by averaging $F^*EG$ and the entrywise conjugate of $F^*E^*G$. For the second, expand the two squared norms. The diagonal terms agree by $Xv=u$, $X^Tu=v$. The mixed terms average to $-2\sum u_i v_j X_{ij}\operatorname{Re}(\overline{\alpha_i}\beta_j)$. This use of both adjoints permits complex overlaps.

The weights in $J$ sum to one. Some entry of $X$ must therefore be negative. Permute the two lists so it is the lower right entry. In the new coordinates $\operatorname{Re}\omega=-s$ with $0<s\le1$, and

```math
X=\begin{pmatrix}x&y\\ z&-t\end{pmatrix},
\quad x,y,z,t>0,\qquad p=xt,\quad q=yz,\quad s=p+q.
```

Indeed $t=s u_1v_1-u_2v_2>0$, $x=u_1v_1-s u_2v_2$, and the off-diagonal entries are positive sums. The singular values of $X$ are $1,s$. Set

```math
\begin{pmatrix}a&b\\ c&d\end{pmatrix}=(|d_{ij}|^2)_{ij},
\quad T=\|C\|_F^2=x^2 a+y^2 b+z^2 c+t^2 d,
\quad P=\tfrac12[p(a+d)+q(b+c)].
```

All four squared distances are at least one. Hence $1+s^2\le T\le 2h$, so $s<1$ and $x-t=(1-s)(u_1v_1+u_2v_2)>0$. The cofactor matrix $\operatorname{cof}X$ satisfies $X+s\operatorname{cof}X=(1-s^2)uv^T$ by the displayed decomposition of $Y$. Consequently

```math
(1-s^2)J=T-2sP. \tag{2}
```

## 2. A determinant bound using planar geometry

Put $W=[p(a-d)^2+q(b-c)^2]/4$. Then

```math
|\det C|^2\le P^2-sW. \tag{3}
```

In fact $-\det C=p d_{11}d_{22}+q d_{12}d_{21}$. The squared modulus is $s(pad+qbc)-pq|d_{11}d_{22}-d_{12}d_{21}|^2$. The additive relation $d_{11}+d_{22}=d_{12}+d_{21}$ gives

```math
\begin{aligned}
|d_{11}d_{22}-d_{12}d_{21}|&=|d_{11}-d_{12}|\,|d_{11}-d_{21}|,\\
a+d-b-c&=2\operatorname{Re}\big((d_{11}-d_{12})\overline{(d_{11}-d_{21})}\big).
\end{aligned}
```

The product in the first line is at least half the absolute value in the second. Substitution and expansion give (3).

## 3. Combining the common vector with the determinant

Define

```math
R=\tfrac12(T-1-s^2),\qquad M=P-s-R,\qquad L=1-s^2.
```

We have $R>0$, since $R=0$ would force all four distances to equal one and $J=1$. From (2) and $T\le2h$,

```math
sM-(1-s)R\ge eL/2,\qquad 0<R\le (L-2e)/2. \tag{4}
```

In particular $M>0$. We claim

```math
W\ge \frac{M^2}{(1-s)^2}\left(1+\frac{M}{R}\right). \tag{5}
```

For clarity, group opposite entries of $X$ into the two pairs of magnitudes $(x,t),(y,z)$. In each pair write the magnitudes as $X_i\ge t_i>0$ (sort within the pair), and the corresponding squared distances as $1+f_i,1+g_i$. Put $k_i=X_i-t_i$, $w_i=|g_i-f_i|/2$. Then

```math
\sum k_i^2=(1-s)^2,\qquad
W=\sum (t_i^2+k_i t_i)w_i^2,\qquad
R=\tfrac12\sum (X_i^2 f_i+t_i^2 g_i)\ge\sum t_i^2 w_i.
```

The contribution to $M$ from pair $i$ is $k_i[t_i(g_i-f_i)-k_i f_i]/2$, at most $k_i t_i w_i$. By Cauchy-Schwarz and then three-factor Hölder,

```math
\begin{aligned}
M^2&\le (1-s)^2\sum t_i^2 w_i^2,\\
M^3&\le \left(\sum k_i^2\right)\left(\sum t_i^2 w_i\right)
             \left(\sum k_i t_i w_i^2\right)
\le(1-s)^2 R\sum k_i t_i w_i^2 .
\end{aligned}
```

Adding the resulting lower bounds proves (5).

Set $Z=M/R$ and $U=s(1+Z)-1$. Equation (4) gives

```math
U\ge U_0:=\frac{L}{28L-2}>0,\qquad 28L-2>0.
```

Because both squared singular values of $C$ are at most $h$, their deficits from $h$ have nonnegative product. Equations (3) and (5) give

```math
\begin{aligned}
0&\le h^2-hT+|\det C|^2\\
 &\le h^2-h(1+s^2+2R)+(s+R(1+Z))^2
       -\frac{s Z^2 R^2(1+Z)}{(1-s)^2}\\
 &=-e(h-s^2)+2(e+U)R-K R^2,\\
K&=\frac{U(1+U)(1-s^2+U)}{s^2(1-s)^2}>0.
\end{aligned} \tag{6}
```

## 4. The sharp scalar inequality

For $0<s<1$, $28L-2>0$, $U\ge U_0$, the following polynomial is nonnegative,

```math
D(s,U)=(27-28s^2)U(1+U)(1-s^2+U)-(1+28U)^2s^2(1-s)^2.
```

Its only zero in this range is $(3/4,1/2)$. Here is an exact sign proof. As a cubic in $U$ its leading coefficient is positive, and its discriminant is

```math
-108s^2(s-1)^4(4s-3)^2(28s^2-27)^2 Q(s),
\quad Q(s)=945s^4-1274s^3-129s^2+378s+81.
```

For $r=s/(1-s)$,

```math
(1+r)^4 Q\left(\frac r{1+r}\right)
=(r^2-37r)^2+122r^2+702r+81>0.
```

Also

```math
(28L-2)^3 D(s,U_0)
=(1-s)^4(28s^2-27)^2(83s^2+108s+27)>0.
```

For $s\ne3/4$ the negative discriminant gives exactly one real root, so a positive value at $U_0$ puts that root strictly to its left. For $s=3/4$,

```math
D(3/4,U)=\tfrac9{256}(2U-1)^2(80U-1),\qquad U_0>1/80.
```

This proves the claim. Since $D=784s^2(1-s)^2[e(h-s^2)K-(e+U)^2]$, the last quadratic in (6) is nonpositive by completing the square. All inequalities in (6) must be equalities. In particular $h$ is a squared singular value of $C$, and $\Vert E\Vert^2=h$. This proves the upper bound.

## 5. An attaining pair

Use the constants and real orthogonal matrix

```math
j=i\sqrt3,\quad B_0=\frac{11+5j}{14},\quad \kappa=\frac{2-j}{14},
\quad \Lambda=\operatorname{diag}(1/2,B_0-1/2,\kappa),
\quad O=\frac14\begin{pmatrix}
2&\sqrt{10}&\sqrt2\\
\sqrt{10}&-1&-\sqrt5\\
\sqrt2&-\sqrt5&3
\end{pmatrix}.
```

Take $A=\Lambda$, $B=-O\Lambda O^T$. Both are normal. The first two labels on each side give squared distances $1,1,1,13/7$. Every matching uses one of these, and swapping the first two labels and fixing the third achieves distance one. For $H=(A-B)O=\Lambda O+O\Lambda$ direct multiplication yields

```math
\det(\lambda I-H^*H)=(\lambda-27/28)^2(\lambda-1/7).
```

This attains the claimed ratio.

## 6. Rigidity in order three

Equality in Section 4 forces $s=3/4$, $U=1/2$, $Z=1$, and the double root in (6) is $R=e(h-s^2)/(e+U)=3/112$. Both inequalities used to prove (5) must be equalities. Call a pair active when $k_i>0$. By equality in Cauchy-Schwarz, $t_i w_i$ is a positive common multiple of $k_i$. By equality in Hölder, the three lists $k_i^2,t_i^2w_i,k_i t_i w_i^2$ are proportional. Thus $w_i$ is constant on active pairs and zero elsewhere, and $k_i/t_i$ is constant there. Equality in the bound for $M$ gives $f_i=0$, $g_i=2w_i$ on active pairs. Equality for $R$ forces both increments to vanish on inactive pairs. It follows that the common $k_i/t_i$ is $M/R=1$.

If both pairs were active, $s=\sum X_i t_i=2\sum k_i^2=2(1-s)^2$, impossible at $3/4$. Since $x>t$, only the diagonal pair is active. Therefore $t=1/4$, $x=1/2$, $y=z=\sqrt{10}/4$, and $a=b=c=1$, $d=13/7$. Equality in (3) makes the two nonzero increments $d_{11}-d_{12},d_{11}-d_{21}$ collinear. They point in the same direction since $a+d-b-c>0$. The ray from $d_{11}$ meets the unit circle at only one further point, hence $d_{12}=d_{21}$. After rotating to $d_{11}=1$ and possibly conjugating, $|2d_{12}-1|^2=13/7$ gives $d_{12}=B_0$. Translate to $\alpha_1=-\beta_1=1/2$. Then $\alpha_2=-\beta_2=B_0-1/2$.

The original overlap must be real. Indeed $C$ is the average of two matrices of norm at most $\sqrt h$ in (1). At a top right singular vector of $C$ they must agree, by the parallelogram identity. Their difference is

```math
2i\operatorname{Im}(\omega)\operatorname{diag}(u_\perp)(d_{ij})\operatorname{diag}(v_\perp).
```

Both diagonal factors are invertible and $\det(d_{ij})=-(1-B_0)^2\ne0$, forcing $\operatorname{Im}\omega=0$. Complete the eigenbases. Their unitary transition matrix has leading block $X$. Its last column and last row outside the corner have outer products determined by $I-X^2$, which has rank one. Choosing phases of the two remaining eigenvectors makes these entries agree with $O$. Orthogonality then fixes the last corner as well.

Finally the leading block of $\operatorname{diag}(\alpha)O-O\operatorname{diag}(\beta)$ is the symmetric matrix $C$ from the example. A left singular vector for $\sqrt h$ is

```math
w=(\sqrt{10}(1-j)/4,1)^T,\qquad CC^*w=h w.
```

The full norm bound forces $w^*$ to annihilate the top two entries of the last column, by applying the adjoint to $(w,0)^T$. Thus $\sum_{i=1}^2\overline{w_i}O_{i3}(\alpha_i-\beta_3)=0$. This affine equation has nonzero coefficient and gives $-\beta_3=\kappa$. Applying the same argument to the transpose gives $\alpha_3=\kappa$. This proves the classification.

## Exact verification

Run `python3 -IB verify.py` in this directory. The standard-library checker uses rational polynomial coefficients, clears denominators in the sign identities, and computes in $\mathbb Q(\sqrt2,\sqrt5,i\sqrt3)$ for the example. It checks the cubic discriminant, the threshold and exceptional factorizations, the quadratic reduction and auxiliary identities, orthogonality, all six matchings, both Gram polynomials, and the singular vector and completion equation. The proof of the inequalities and their equality conditions is analytic. The checker verifies the algebra and does not constitute a formalization of the proof.
