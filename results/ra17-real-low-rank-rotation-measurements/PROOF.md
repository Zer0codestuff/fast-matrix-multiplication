# One fewer real measurement by rotating the conjugate-linear part

## 1. Results

Write $\mu(d,r)$ for the minimum in [RA-17](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/randomized-and-low-rank-approximation/RA-17/README.md), with arbitrary real square matrices and uniform recovery. Put $m_0=4r(d-r)$. The following are the results of this note.

**Theorem A.** For every even $d\ge4$,
$$
\mu(d,1)\le4d-5.
$$
For $d=2^j+2$, $j\ge1$, equality holds. In particular
$$
\boxed{\mu(6,1)=19,\qquad \mu(10,1)=35.}
$$
Section 2 gives a small integer kernel for the first of these two cases. Sections 3 through 5 give an independent uniform construction, including exact rational specifications for both.

**Theorem B.** Let $c\ge1$, $u\ge0$ be integers, with $u$ even if $c=1$. Set
$$
r=1+2^{c^2}u,\qquad n=r+c,\qquad d=2n.
$$
Then, writing $h$ for the number of ones in the binary expansion of $c$,
$$
 m_0-2h+(h\bmod2)\ \le\ \mu(d,r)\ \le\ m_0-1.
$$
In particular **every power of two $c$ gives equality at $m_0-1$**, with arbitrarily large ranks at each fixed $c$. For example $(d,r)=(38,17)$ has minimum $1427$ and kernel dimension $17$. Here the minimum nonzero rank in the kernel is at least $35$. The upper bound for $u=0$ is Theorem A.

The new step relative to the Holden manuscripts is the upper bound. The lower bounds are consequences of the index calculation in Holden's archived follow-up. Section 6 includes a derivation to make the dependencies precise. No full classification or literature-wide priority is claimed.

**Kernel criterion.** A matrix of rank at most $2r$ is a difference of two of rank at most $r$ by partitioning a rank-one expansion. The converse follows by subadditivity. Thus it suffices to construct a real kernel of dimension $d^2-m$ meeting the rank-at-most-$2r$ cone only at zero. Row reduction on a basis of its Frobenius orthogonal complement gives measurements. This step preserves rationality.

**Coordinates.** Identify $\mathbb R^{2n}$ with $\mathbb C^n$. Every real operator has a unique expression $X(z)=Pz+Q\bar z$. Its real matrix and a complex matrix of the same rank are respectively
$$
 \begin{pmatrix}\Re(P+Q)&-\Im(P-Q)\\\Im(P+Q)&\Re(P-Q)\end{pmatrix},
 \qquad
 \begin{pmatrix}P&Q\\\bar Q&\bar P\end{pmatrix}.
$$
The second follows by changing coordinates from real and imaginary parts to $z,\bar z$ in the complexification. Ranks of $P,Q$ alone are complex ranks. If one part vanishes, the real rank is twice the rank of the other.

## 2. A small integer certificate in dimension six

Use $n=3$. The independent choices are
$$
 P=H+i t I,\qquad Q=\operatorname{diag}(z)+s(I+\mathbf{1}\mathbf{1}^T)+(1+i)[z]_\times ,
$$
where $H$ is any traceless Hermitian matrix, $t$ is real, $z\in\mathbb C^3$, $s\in\mathbb C$, and $[z]_\times v=z\times v$ with the bilinear cross product. The skew part recovers $z$ and the remaining symmetric part recovers $s$. The dimension is $(8+1)+2(3+1)=17$. The coordinate formula above gives integer basis matrices using the ordinary integer Hermitian basis with traceless diagonal differences. With $E_{11}-E_{33},E_{22}-E_{33}$ and unscaled real and imaginary off-diagonal units, the Frobenius Gram determinant of the 17 columns is $287079137280000$.

Every nonzero $P$ has rank at least two by Hermitian diagonalization and the trace condition. We need some more information about $Q$. Suppose $Q\ne0$ has a common nonzero vector in the kernels of $Q$ and $Q^T$. Then $z\ne0$ since $I+\mathbf{1}\mathbf{1}^T$ is invertible. The common vector is proportional to $z$ by the skew part. Hence
$$
 z_j^2+s(z_j+\textstyle\sum_i z_i)=0 .
$$
Thus $s\ne0$. Set $v=z/s$, $S=\operatorname{diag}(v)+I+\mathbf{1}\mathbf{1}^T$. The coordinates of $v$ solve the same monic quadratic. If all coincide they equal $-4$. Otherwise they are $a,a,b$ in some order with $b=-1-a$ and $a^2+2a-1=0$. All are real and none equals $-1$. Consequently $Sv=0$ and $S$ has rank two, since it is an invertible diagonal matrix plus a rank-one matrix.

On the real plane perpendicular to $v$, in an orthonormal basis the restriction of $Q/s$ is
$$
 B=D+\zeta J,\quad D=D^T\text{ real invertible},\quad
 J=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\quad
 \zeta=\pm(1+i)\|v\|.
$$
In particular $\det B=\det D+\zeta^2\ne0$ and $\det B/\zeta^2$ is nonreal. This also excludes rank one for any nonzero $Q$, since a rank-one matrix of size three and its transpose have a common kernel vector.

Assume now that the real rank is at most two and both parts are nonzero. Both ranks must be two by complexification. Hence $t=0$. The top block row and left block column in the complexification imply $\operatorname{im}Q=\operatorname{im}P$ and $\ker Q=\overline{\ker P}$. Hermiticity implies $\ker Q^T=\overline{\ker P}$ as well. Apply the preceding calculation. The common line is real up to complex span. Both parts restrict to its orthogonal plane, and a unitary scalar change on input and inverse change on output can replace $s$ by $|s|$ without changing $P$. Divide both parts by $|s|$. On the plane the linear part $A$ is traceless Hermitian with $A^2=\lambda^2 I$ and $\det A=-\lambda^2$ for some $\lambda>0$.

Vanishing of the Schur complement gives $B\bar A^{-1}\bar B=A$, hence
$$
 A B A^T=\lambda^4\bar B^{-1}.
$$
Taking skew parts and using $AJA^T=(\det A)J$ yields
$-\lambda^2\zeta=-\lambda^4\bar\zeta/\overline{\det B}$. This makes $\det B/\zeta^2=\lambda^2/|\zeta|^2$ real, a contradiction. The pure cases were already excluded. This proves the claimed integer certificate.

## 3. Rotation lemma

Let $n>r\ge1$, $c=n-r$, $a=2c^2+1$, $b=c^2$.

**Lemma.** Suppose a real $a$-dimensional subspace of complex $n$ by $n$ matrices has minimum nonzero complex rank at least $r+1$. Then $\mu(2n,r)\le m_0-1$.

**Proof.** Use two independent maps
$$
 P=A(x),\quad x\in\mathbb R^a,\qquad Q=B(y),\quad y\in\mathbb C^b,
$$
with $A$ real linear and $B$ complex linear. Start $A$ with the assumed basis, denoted by $A_0$. For $B$ take the following complex basis $B_0$. On each anti-diagonal of length $l>r$, use all $l-r$ consecutive translates of the vector $((-1)^j\binom rj)_{j=0}^r$. Their leading coordinates are distinct. They annihilate moments of orders $0,\ldots,r-1$ by finite differences, hence any nonzero vector in their span has at least $r+1$ nonzero entries by Vandermonde invertibility. The first nonzero anti-diagonal gives a triangular minor of that size after reversing the selected columns. Summing $l-r$ over these diagonals gives $c^2$. Both pure rank properties persist on an open neighborhood by compactness of the parameter spheres.

It remains to avoid mixed pairs, $x,y\ne0$. There are $N=2n^2(a+b)$ real basis coefficients. A bad pair can be normalized by setting one $x_i=1$ via common real scaling and making one $y_j$ real and nonzero. Indeed, conjugation of the real operator by scalar multiplication by $e^{i\theta}$ preserves $P$ and rotates $Q$ by $e^{2i\theta}$. Complex linearity of $B$ is essential here. The normalized parameters have $a+2b-2$ real degrees of freedom.

Real matrices of rank at most $2r$ are covered by finitely many polynomial charts $UV$, with $U$ of size $2n$ by $2r$ having a chosen identity row submatrix and $V$ of size $2r$ by $2n$. Extend the image to a $2r$-plane and choose pivot rows to see coverage. There are $D=4r(2n-r)=m_0$ free entries. For each chart and choice of $i,j$, extract $P,Q$ from $UV$ and solve for basis columns $A_i,B_j$ by subtraction and division by $1,y_j$, respectively. All other columns are free. The number of real parameters is
$$
 N-4n^2+D+a+2b-2=N-1.
$$
Thus the bad bases lie in a finite union of proper polynomial zero sets. Indeed $N$ rational functions of $N-1$ variables are algebraically dependent, with a direct counting proof below. This union has empty interior. Choose a basis pair outside it in the pure neighborhood. This gives a kernel of dimension $a+2b=4c^2+1$, as required. Section 5 specifies a rational choice without any genericity oracle. $\square$

## 4. Pure seeds and the higher-rank lift

First use size $p=c+1$ at rank threshold two. Set
$$
 A_*(x)=H+iT,
$$
with $T$ arbitrary traceless Hermitian, $H$ Hermitian in the anti-diagonal construction of Section 3 with moment orders zero and one. For $p=2$ take $H=0$. This complex anti-diagonal space is stable under adjoint, so its Hermitian part has real dimension $(p-2)^2$ by decomposition into Hermitian and skew-Hermitian parts. The total dimension is $(p-2)^2+p^2-1=2c^2+1$. If $A_*$ has rank at most one, its Hermitian part has rank at most two, forcing $H=0$. A traceless Hermitian matrix of rank at most one is zero. This proves the hypothesis of the lemma for every $n=p$, hence the upper bound of Theorem A.

For definiteness use the following integral basis. Pair the second-difference translates under transposition, using their sum and $i$ times their difference, and keep each singleton once. For $T$ use off-diagonal Hermitian units and diagonal differences $E_{jj}-E_{pp}$, $j<p$. Each real coefficient can be recovered as an entry component of $T$ or a coefficient of a second-difference translate of $H$.

For Theorem B append $u$ copies of a nonsingular complex pencil of size $2^{c^2}$ in the same $a$ real variables. Explicitly put $k=c^2$ and use
$$
 X=\begin{pmatrix}0&1\\1&0\end{pmatrix},\quad
 Y=\begin{pmatrix}0&-i\\i&0\end{pmatrix},\quad
 Z=\operatorname{diag}(1,-1).
$$
For $j=1,\ldots,k$ take $Z^{\otimes(j-1)}\otimes W\otimes I_2^{\otimes(k-j)}$ with $W=X,Y$, giving $2k$ matrices $\Gamma_l$. These Hermitian involutions anticommute by the first position where the words differ, since all later pairs commute. Then $L=x_0 I+i\sum_{l=1}^{2k} x_l\Gamma_l$ satisfies $L^*L=\|x\|^2 I$. The block diagonal pencil $A_0=A_*\oplus L^{\oplus u}$ has rank at least $2+u2^{c^2}=r+1$ off zero. Apply the lemma. This uses the complex Clifford construction only on one part of the real operator.

## 5. A deterministic rational formula

This section makes the generic step effective. The integers are intentionally very large. The formula is a finite specification, not a practical decoder. In particular use $(n,r)=(5,1)$ for a rational 65-dimensional kernel in size ten. Any fixed ordering of the bases in Sections 3 and 4 and of their real and imaginary entry components works.

**Pure stability bound.** Put
$$
 M=(2n)^{4n},\qquad \tau_0=M^{-1},\qquad
 \tau_{j+1}=\frac{(\tau_j/M)^n}{10n! M^n},\qquad
 \epsilon=\tau_{2n}/10.
$$
Normalize a pure input by maximum coordinate modulus one. The entries of the seed matrices have modulus below $M/2$ by the explicit bases (at most $2n^2+1$ summands of modulus at most $2^{n+1}$). The following observation applies to $B_0$ with $h=r+1$ or $H$ with $h=3$ if $p\ge3$.

If the maximum entry modulus is at least $\tau_0$, every perturbation of entrywise size at most $\tau_{2n}$ still has rank at least $h$. In fact, start on a diagonal with an entry of modulus at least $\tau_j$, initially $j=0$. Move to an earlier anti-diagonal with an entry of size at least $\tau_{j+1}$ if possible and increase $j$ by one. This stops with $j\le2n-2$. On the final diagonal at least $h$ entries have size at least $\tau_j/M$. Otherwise choose the $h-1$ largest. From the moment equations each of these entries is a sum over the other entries with coefficients given by the Lagrange cardinal polynomials on the chosen positions, up to sign. Their absolute values on the diagonal are at most $n^{h-2}$ by the product formula with distinct integer nodes. This contradicts the entry of size at least $\tau_j$. In the reversed minor on these $h$ entries the diagonal product has modulus at least $(\tau_j/M)^h$. Each other determinant term contains an earlier entry. Its size is at most $\tau_{j+1} M^{h-1}$. The change of the whole determinant under perturbation is at most $h!\,h M^{h-1}\tau_{2n}$ by telescoping the products. The two error bounds together are strictly smaller than the diagonal product by the recurrence.

For $B_0$ the maximum is indeed at least $\tau_0$. Convolution by $(1-z)^r$ on a diagonal is inverted in ascending order by $(1-z)^{-r}$, whose first $n$ coefficients are at most $4^n$. Thus a unit coefficient requires an entry of size at least $1/(n4^n)$. The same inversion for order two shows that if $\max|H_{ij}|<\tau_0$, the normalized unit coordinate of $A_*$ must occur in $T$, giving $\max|T_{ij}|\ge1$. This includes $p=2$.

Now $A_*$ cannot be within Frobenius distance $\tau_{2n}$ of a rank-at-most-one matrix $R$. Otherwise the observation applied to the Hermitian part of $R$ forces $\max|H_{ij}|<\tau_0$. But
$$
 \|R\|_F^2\le 2\|(R+R^*)/2\|_F^2+(\Im\operatorname{tr}R)^2
 \le 2(n\tau_0+\tau_{2n})^2+n\tau_{2n}^2<1/4 .
$$
The first inequality follows from $\operatorname{tr}R^2=(\operatorname{tr}R)^2$, the second from $\Im\operatorname{tr}A_*=0$. This contradicts $\|A_*\|_F\ge\|T\|_F\ge1$. For the lifted block matrix, a perturbation of Frobenius norm at most $\epsilon$ leaves the Clifford block invertible with inverse operator norm at most two. The Schur complement differs from $A_*$ by at most $\epsilon+2\epsilon^2<\tau_{2n}$ in Frobenius norm. This proves pure stability for both seeds under Frobenius perturbations at most $\epsilon$, including the case with no appended block.

**Avoiding every mixed chart.** Use $N$ from Section 3 and write the basis list as a vector $w_0\in\mathbb Z^N$. Define
$$
 L=2N4^{N-1},\quad R_0=\binom{N-1+3L}{N-1},\quad
 H_0=100 N^2 M,\quad C=R_0!\,H_0^{LR_0}.
$$
With $F=2+C+\lceil 10N^2/\epsilon\rceil$, use basis entries
$$
 w_j=(w_0)_j+F^{-(L+1)^{j-1}},\qquad 1\le j\le N.
$$
Their pure perturbations at normalized inputs are at most $2N/F$ in Frobenius norm. The resulting matrices can equally well be multiplied by a common denominator.

To verify the formula, on any mixed chart the coordinates of $w-w_0$ are rational functions with common denominator $2y_j$ (here $j$ is the chart's chosen real coordinate). All numerator polynomials have integer coefficients, degree at most three and sum of absolute coefficients at most $H_0$. Indeed each component of twice the inverse coordinate conversion is a signed sum of two entries of $UV$, each with at most $2r$ terms. Solving for a basis column adds at most $2(a+b)$ product terms per component before clearing denominators. Multiplication by $y_j$ and subtraction of the seed give the stated loose bound. The denominator also satisfies it.

Substitute these functions into all monomials of degree at most $L$ in $N$ variables and clear the common denominator to power $L$. There are more columns than rows in the integer coefficient matrix since
$$
 \binom{N+L}N\ge L^N/N!>(4L)^{N-1}/(N-1)!\ge R_0.
$$
Every entry is bounded by $H_0^L$. A maximal independent column set and one more column give a nontrivial integer dependence by minors on an independent row set, with coefficients bounded by $C$. Thus a nonzero polynomial in the perturbations vanishes on that chart. Substituting $t^{(L+1)^{j-1}}$ for coordinate $j$ separates all monomials by base-$L+1$ expansion. The resulting nonzero integer polynomial has leading coefficient of magnitude at most $C$. By the rational root theorem it cannot vanish at $t=1/F$. This works simultaneously for every chart. No uncomputed polynomial or search outcome enters the formula.

## 6. Matching obstruction

For completeness we derive the needed part of the index bound from [Holden's extended archive](https://raw.githubusercontent.com/ajt60gaibb/OpenProblemsInNLA/main/references/holden-ra17-continuation-2026-09-13/prior/RA17_extended_partial_resolution.zip), specifically its manuscript on index obstructions, Sections 3 through 5. We use the standard spin-c index theorem, the splitting principle, and torus localization. We give the characteristic number and its normalization explicitly.

Let $G=\operatorname{Gr}_{2r}(\mathbb R^{2n})$ be the **unoriented** Grassmannian, with tautological bundle $S$ and orthogonal complement $Q_G$. A kernel of dimension $\kappa$ restricts injectively to the complementary plane at every point, since a map killing that plane has rank at most $2r$. Thus
$$
 \mathbf{1}^\kappa\oplus E\simeq 2n Q_G,\quad
 t=\operatorname{rank}E=4nc-\kappa,\qquad
 TG\oplus(S\otimes S)\simeq 2nS .
$$
In particular for an optimal kernel $\mu=4nr+t$. Put $v=w_1(S)=w_1(Q_G)$. Both $E,TG$ are orientable and their second Stiefel-Whitney classes are respectively $nv^2,(n-1)v^2$. Indeed the degree-two part of $w(2nS)$ is $\binom{2n}2v^2$, likewise for $Q_G$, and the roots of $S\otimes S$ give $\sum_{i<j}(b_i+b_j)^2=v^2$ for the line roots $b_i$ of $S$. The complexification of $\det S$ has torsion first Chern class reducing to $v^2$, since its underlying real plane is two copies of that line. Hence both spin-c structures can be chosen with torsion determinant.

For an oriented real bundle with formal roots $\pm x_i$ put $\mathcal C=\prod_i\cosh(x_i/2)$ and $\widehat A=\prod_i (x_i/2)/\sinh(x_i/2)$. These classes are stable. The spin weights give Chern character $2^{\lfloor t/2\rfloor}\mathcal C(E)$ for the full spinors of $E$, since the determinant factor is rationally one. The twisted spin-c index theorem therefore gives
$$
 2^{\lfloor t/2\rfloor}J\in\mathbb Z,\qquad
 J=\int_G\widehat A(TG)\mathcal C(S)^{-2n}.
$$
For $t\equiv2\bmod4$, half this number is also integral. Indeed the difference of the two half-spin characters is $e(E)/\widehat A(E)$ by the signed product of spin weights, and $H^t(G;\mathbb Q)=0$ by the even/even Grassmannian presentation in [Carlson, Corollary 2.3](https://arxiv.org/abs/1611.01175). Each half has integer index. For $t=0$ the full character means the trivial line.

Write $u_i=x_i^2$ for the $r$ Pontryagin roots of $S$. On the top component of a symmetric series $f$, integration up to orientation sign is
$$
 \frac1{r!}[u_1^{n-1}\cdots u_r^{n-1}]
 f(u)\prod_{i<j}(u_i-u_j)^2 .
$$
Indeed, rotate $n$ mutually orthogonal two-planes. Each $r$-subset $I$ gives one fixed point, with tangent weights $z_i\pm z_j$ for $i\in I,j\notin I$ up to orientation convention. The Euler denominators are $\prod_{i\in I,j\notin I}(z_i^2-z_j^2)$ up to a common sign by permutation of the two-planes. See [He, Sections 2 and 5](https://arxiv.org/abs/1609.06243). Apply ordinary Lagrange coefficient extraction at nodes $z_j^2$ in each variable to the displayed product of total degree $r(n-1)$. Terms exceeding $n-1$ in any variable have another exponent below $n-1$ and contribute zero. Repeated nodes vanish, internal differences cancel and $r!$ counts orderings. This gives exactly the localization sum.

The identity for $TG$ gives the integrand
$$
 \prod_i(x_i/\sinh x_i)^{2n-1}
 \prod_{i<j}\left(\frac{2(\cosh x_i-\cosh x_j)}{x_i^2-x_j^2}\right)^2.
$$
Indeed the nonzero root pairs for $S\otimes S$ have representatives $2x_i$ once and $x_i\pm x_j$ twice for each pair. The coefficient formula now has a squared Vandermonde in $2\cosh x_i$. Expanding both determinants, permuting variables and canceling $r!$ gives, up to sign,
$$
 J=\det_{0\le i,j<r}\left[2^{i+j}\binom{(i+j-1)/2}{n-1}\right].
$$
The moment of order $b$ is the residue of $(2\cosh x)^b\,dx/(\sinh x)^{2n-1}$ at zero, evaluated by $z=\sinh x$. This proves the formula including its powers of two.

Set $N'=n-1$, $m_+=\lceil r/2\rceil$, $m_-=\lfloor r/2\rfloor$. Odd moments here vanish. Extracting powers of two and splitting parities gives
$$
 |J|=2^{r(r-1)}|D_{m_+}(-1/2)D_{m_-}(1/2)|,\quad
 D_m(z)=\det_{i,j<m}\binom{z+i+j}{N'}.
$$
With rising factorials $(a)_j$, the determinant equals
$$
 \binom z{N'}^m\prod_{j=0}^{m-1}
 \frac{j!\,(z+1)_j\,(-N')_j}{(z-N'+1)_{m+j-1}} .
$$
To check it write $a=z+1,b=z-N'+1$. Remove the constant binomial from each row, then the factors $(a)_i/(b)_{m+i-1}$. The remaining entries evaluate polynomials $(a+x)_j(b+x+j)_{m-1-j}$ at $x=i$. The determinant divided by the node Vandermonde is constant by the monomial coefficient matrix. At $x=-a-i$ it is triangular with diagonal $(-1)^i i!(b-a)_{m-1-i}$, yielding the formula. All factors are nonzero for the indicated sizes.

Write $p(j)$ for binary popcount and $S_m=\sum_{j=0}^{m-1}(p(n-1-j)-p(j))$. Since $\nu_2(j!)=j-p(j)$ and each half-integer factor has valuation $-1$, the product gives
$$
 \nu_2(D_m)=-2mN'+2m(m-1)+S_m,\qquad
 -\nu_2(J)=q=2rc+r-(r\bmod2)-S_{m_+}-S_{m_-}.
$$
Thus $t\ge2q+(q\bmod2)$ for positive $q$, since the half-index excludes $t=2q$ when $q$ is odd.

For $r=1$ this gives $q=2c-p(c)$. For the family of Theorem B put $r=2v+1$ and $F(s)=\sum_{j<s,\ j\ge0}p(j)$. Then
$$
 S_{v+1}+S_v=2F(2v+c+1)-F(v+c)-F(v+c+1)-F(v+1)-F(v).
$$
For $c\ge2$, $v$ is a multiple of $2^{c^2-1}>c$, so $F(v+j)=F(v)+jp(v)+F(j)$ for $0\le j\le c+1$, and likewise at $2v$. Using $F(2v)=2F(v)+v$ yields $2v+p(c)$. For $c=1$, the assumption that $u$ is even makes $v$ even, so the same calculation applies with modulus two. Consequently $q=2rc-p(c)$ throughout. Since $m_0=4nr+4rc$, the claimed lower bounds follow. For $r=1$, $c=2^{j-1}$ gives Theorem A.

## 7. Boundaries, attribution and scope

If $2r=d$ the kernel is zero. If $2r=d-1$, a nonzero kernel member must be invertible. Oddness of the determinant in odd size rules out a two-plane by the intermediate value theorem on its circle, and the identity supplies a line. Thus the minimum is $d^2-1$ in the latter case.

For $2r=d-2$, write $\alpha=\nu_2(d)$. Holden's archived corank-one bound is $\kappa\le 2\alpha+1+(\alpha\bmod2)$. For a direct check using the same index, take the complementary two-plane with root $x$. Then $\mathcal C(S)^{-2n}=\cosh(x/2)^{2n}$ and $\widehat A(TG)=((x/2)/\sinh(x/2))^{2n}\sinh(x)/x$. Thus up to sign
$$
 J=[x^{2n-2}]((x/2)\coth(x/2))^{2n}\sinh(x)/x
 =2^{2-2n}[z^{2n-2}](1-z^2)^{-2}=n2^{2-2n}
$$
by $z=\tanh(x/2)$ in the residue. Here $t=4n-\kappa$. Applying both integrality tests gives the stated bound.

Theorem B with $c=1$ gives the matching dimension five for $\alpha=2$, in particular $\mu(12,5)=139$. For size sixteen a matching nine-dimensional nonsingular pencil is obtained as follows. In tensor words use $I=I_2,X,Z,J$ from above, with $J$ now the real skew matrix of Section 2. The seven length-three words
$$
 JII,\ XJI,\ XXJ,\ XZJ,\ ZIJ,\ ZJX,\ ZJZ
$$
are skew orthogonal and pairwise anticommute by counting distinct nonidentity letters at common positions. Prefix each by $X$ and add $JIII$. These eight matrices satisfy the same identities, so adjoining the identity gives the norm-square identity and $\mu(16,7)=247$. Neither numerical result is new relative to the archived follow-up. The upper and lower bounds still differ at $(32,15)$ and $(64,31)$ in this argument.

**Literature comparison.**

- [Rees](https://doi.org/10.1017/S030821050003064X) treats the large-minimum-rank problem and the basic rectangular dimension $(m-k)(n-k)$. [Westwick](https://doi.org/10.1080/03081088708817751) studies fixed rank. [Meshulam](https://doi.org/10.1093/qmath/36.2.225) and [Atkinson and Lloyd](https://doi.org/10.1093/qmath/31.3.253) treat maximum-rank restrictions. The varying-rank lower constraint here allows all larger ranks. [Adams, Lax and Phillips](https://doi.org/10.1090/S0002-9939-1965-0179183-6) concern nonsingular combinations. [Causin](https://arxiv.org/abs/0911.1810) gives the cofactor obstruction for corank at most one. We do not infer equality from divisibility by eight alone.
- [Xu](https://arxiv.org/abs/1505.07204) established the complex count, real equality cases and the exceptional eleven measurements at $(4,1)$. See also the [survey, Section 5](https://arxiv.org/abs/2506.17572). [Wang and Xu](https://arxiv.org/abs/1605.08034) develop the algebraic framework for generalized phase retrieval and matrix recovery. [Rong, Wang and Xu](https://arxiv.org/abs/1707.09112) distinguish recovery almost everywhere. Our kernels work simultaneously for all signals. For odd rank-one sizes this note retains, in particular, Xu's $d=2^j+1$ equality cases and gives no general improvement.
- Holden's [September 12 manuscript](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/holden-ra17-2026-09-12/writeup/RA17_exact_cases_and_bounds.tex) certifies Xu's case and proves corank families including $\alpha=1$ and $\alpha\equiv3\bmod4$. Its two gaps at 12 and 16 were already closed by the **extended archive** linked in Section 6, packaged under the [September 13 continuation](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/references/holden-ra17-continuation-2026-09-13/prior). That archive also handles $\alpha\equiv0\bmod4$ and $\alpha=2$. The [September 13 main text](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/holden-ra17-continuation-2026-09-13/writeup/main.tex) identifies the limits of the continuous odd-map and abstract frame relaxations, derives the even rank-one bound, and leaves 6 and 10 open. Sections 2 through 5 above operate directly on constant linear maps. The index inputs used in Section 6 include the [spin-c lifting criterion](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/mellor) and the [Clifford module index theorem](https://arxiv.org/abs/1911.09766).

**Verification boundary.** Run `python3 -IB verify.py` in this directory. The companion checks finite exact identities and instances, including the small pencil, the dimension and perturbation estimates, the Clifford signs, and independent computations of the index. It does not expand the very large rational formula, prove the imported index theorem, or constitute proof-assistant verification. The general proofs are above.

