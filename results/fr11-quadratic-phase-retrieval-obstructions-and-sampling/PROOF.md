# Generalized phase retrieval by polynomial sampling and projected squares

## Results and scope

Use the all-signals convention of [FR-11](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/e4d05d7e9d19c4d5b659cec1f2971b8ba4fbd4dd/frames-and-matrix-designs/FR-11). Write $m_{\mathbb F}^{(2,0)}(d)$ for the minimum under the additional requirement that **every** measurement matrix have rank exactly two and trace zero. Thus each reading is a scaled difference of two orthogonal unit-vector intensities. Count the difference as one quadratic measurement.

**Theorem 1.** For every even $d\ge4$ there is an explicit family of $4d-6$ linearly independent complex Hermitian measurements of rank two and trace zero with Gaussian-integer entries. The kernel contains positive semidefinite matrices of rank two. For $d=2^j+2$, $j\ge1$,
$$
 m_{\mathbb C}(d)=m_{\mathbb C}^{(2,0)}(d)=4d-6.
$$
In particular the unrestricted minimum in dimension four is **ten**. In dimension two both complex minima are three.

**Theorem 2.** For even $d\ge2$ there is an integral real symmetric rank-two traceless family of size $2d-2$. For $d=2^j+2$, $j\ge1$, both real minima equal $2d-2$. For $d=2^j+1$, $j\ge1$, the unrestricted real minimum is $2d-1$ and the unrestricted complex minimum is $4d-4$.

**Theorem 3.** In complex dimension eight, start with the 21 polynomial Pauli readings of Section 2. Allow arbitrary additional Hermitian measurements. Exactly four additional readings are necessary and sufficient. This gives an explicit Gaussian-integer construction of size 25 and rules out 24 whenever the measurement span contains these 21 forms. The four extra matrices can all be taken traceless of rank four.

**Theorem 4.** For every real hyperplane in the complex polynomials of degree at most $n$, $n\ge1$, phase retrieval by a real linear projection of the polynomial square needs at least $4n$ real readings. This is $2d-2$ for $d=2n+1$. In particular the minimum within this construction class in real dimension seven is **twelve**, even allowing the hyperplane and projection to vary. An integral cubic example has maximum absolute matrix entry **4**.

Theorems 3 and 4 give sharp obstructions for specific construction classes. Theorem 1 gives a two-point sampling formula. The unrestricted counts in these families are already given or implied by earlier bounds, with the low-dimensional details discussed below. I claim no new unrestricted numerical record. The simultaneous rank, trace and arithmetic restrictions are additional conclusions. The general FR-11 question remains open in this note. In particular the unrestricted intervals addressed here are $10\le m_{\mathbb R}(7)\le12$ and $24\le m_{\mathbb C}(8)\le25$.

## 1. What a kernel must exclude

Use the real Hilbert-Schmidt inner product on self-adjoint matrices. The difference $xx^*-yy^*$ has at most one positive and at most one negative eigenvalue, by restricting to $x^\perp$ and $y^\perp$, respectively. Conversely the spectral decomposition gives that form for every matrix with these inertia bounds, with zero allowed for either vector. Equality $xx^*=yy^*$ means equality up to phase, including when both vanish. Thus the forbidden nonzero kernel elements are precisely rank one and rank two of inertia $(1,1)$.

## 2. Complex measurements by sampling two polynomials

Let $d=2n$, $n\ge2$. Split a signal into coefficients of two polynomials $p,q$ of degree at most $n-1$, in ascending order, and put $v(t)=(p(t),q(t))^T$. At each integer $t=0,\ldots,2n-2$ take
$$
 D(t)=|p(t)|^2-|q(t)|^2,\qquad
 X(t)=2\Re(\overline{p(t)}q(t)),\qquad
 Y(t)=2\Im(\overline{p(t)}q(t)).
$$
At $t=0,\ldots,2n-4$ also take
$$
 B(t)=|p(t)+i p(t+1)|^2-|q(t)-i q(t+1)|^2 .
$$
The count is $3(2n-1)+(2n-3)=8n-6$. To read off actual matrices, use $a^*a$ for the squared modulus of a row $a$, and use $a^*b+b^*a$ and $-i(a^*b-b^*a)$ for the cross terms. All rows have Gaussian-integer entries. Each difference uses two nonzero orthogonal rows of equal length, and each cross term restricts on the two row directions to a nonzero scalar times a Pauli matrix and vanishes on the orthogonal complement. This proves the rank and trace statements. The coordinate projection onto the two constant coefficients lies in the kernel, since each measurement has zero trace on this plane.

**Polynomial information.** The first three readings have degree at most $2n-2$ in a real variable. They determine the full polynomials by interpolation. They give $v(t)v(t)^*$ for every real $t$, since its trace is the nonnegative square root of $D^2+X^2+Y^2$. Put
$$
 Z(t)=v(t)^*v(t+1).
$$
Expansion gives $B(t)=D(t)+D(t+1)-2\Im Z(t)$. The polynomial $\Im Z$ has degree at most $2n-4$. In fact the contribution of any pair of unequal degrees $a<b$ is a real multiple of
$$
 t^a(t+1)^b-t^b(t+1)^a,
$$
of degree $a+b-1$, and equal degrees give zero. Consequently the second set of readings determines $\Im Z$ identically.

**Removing a rational phase.** Suppose a second pair $w$ has identical readings. If $v=0$, the pointwise Gram matrices give $w=0$. Otherwise choose a nonzero component of $v$ and form the rational function $r$ given by the corresponding component of $w$ divided by it. Pointwise Gram equality gives $w=r v$ and $r\bar r=1$ as rational identities, where the bar conjugates coefficients. Indeed these hold on the real axis away from finitely many points. Put $s(t)=r(t+1)/r(t)$. Equality of the imaginary parts gives
$$
 (s-1)(s Z+\bar Z)=0
$$
after multiplying by $s$. If $h$ is the maximum component degree of $v$, then $Z$ has degree $2h$ and strictly positive real leading coefficient, the squared norm of the leading vector. Every nonzero rational $r$ has $s(t)\to1$ as $t\to+\infty$. Hence the second factor cannot vanish identically. The field has no zero divisors, so $r(t+1)=r(t)$. A periodic rational function has no finite poles, as one pole would give infinitely many. A nonconstant polynomial has nonzero first difference. Thus $r$ is a constant of modulus one. This argument covers common polynomial factors and zeros at sample nodes.

**Independence.** The first three groups are in separate Pauli directions and each spans $2n-1$ dimensions by the Vandermonde matrix on exponents $0,\ldots,2n-2$ (all sums of two indices occur). Subtracting the known $D$ terms from $B$ gives purely imaginary skew off-diagonal entries inside each coefficient block, disjoint from the other three groups. The displayed differences for $(a,b)=(0,b)$, $1\le b\le n-1$, and $(a,n-1)$, $1\le a\le n-2$, have successive degrees $0,\ldots,2n-4$ and leading coefficients $b-a$. They span all polynomials in this degree range, proving independence of the $2n-3$ evaluations.

For $d=2$ use just $D,X,Y$ on constants. Their pointwise Gram formula applies. Fewer than three readings are impossible because the derivative at a nonzero complex signal has kernel exactly the real line $i\mathbb R x$. Indeed vanishing derivative in direction $u$ gives identical readings at $x+u,x-u$, hence $xu^*+ux^*=0$, which by orthogonal decomposition gives $u\in i\mathbb R x$. The converse follows by substitution.

## 3. Other explicit sampling bounds

For complex $d\ge3$ one can always use $4d-4$ readings. Write one polynomial $p$ of degree at most $d-1$. Sample $|p(t)|^2$ at $0,\ldots,2d-2$ and $|p(t)+i p(t+1)|^2$ at $0,\ldots,2d-4$. The same interpolation and rational-phase proof works with one component. These Gaussian-integer matrices have rank one.

For real $d=2n$ identify the signal with one complex polynomial of degree at most $n-1$ by pairing real coordinates. Read the real and imaginary parts of $p(t)^2$ at $0,\ldots,2n-2$. The evaluation rows of the real and imaginary parts have equal length and disjoint supports. The matrices are integral, traceless and rank two by the difference and symmetric cross-term formulas. Equality implies equality of polynomial squares, hence equality up to sign by the integral domain property. In any real dimension the analogous single real polynomial of degree at most $d-1$ with $2d-1$ sampled squares works without the rank restriction. In real dimension two, at least two readings are necessary since the real derivative has trivial kernel by the same $x\pm u$ argument for nonzero $x$.

## 4. Lower bounds

Here are details of the obstructions, using standard foundational facts of topology (the Whitney sum formula, the projective space cohomology and K-theory rings, and the spin group representations). No table of embedding dimensions is needed for Theorems 1 and 2.

**Smooth embedding.** In dimensions $d\ge3$ the normalized measurement map on unit vectors descends to an embedding of projective space into $S^{m-1}$. The denominator is nonzero by comparison with zero, and positive scaling of a signal absorbs positive proportionality of readings. A horizontal tangent vector $u\perp x$ killed by the normalized derivative has unnormalized derivative $a\Phi(x)$ for some real $a$. Subtract $(a/2)x$ from $u$ and apply the derivative argument above. Orthogonality forces $u=0$. Compactness then gives a smooth embedding. Its image misses a point, since in equal dimensions it would otherwise be a diffeomorphism and these projective spaces are not spheres (use mod-two cohomology). Stereographic projection gives an embedding in $\mathbb R^{m-1}$.

**Real case.** Write $N=d-1$, $x=w_1(\gamma)$ for the tautological real line. The ring is $\mathbb F_2[x]/(x^{N+1})$ and $T\oplus1=(N+1)\gamma$ by identifying the tangent with homomorphisms from the line to its orthogonal complement. A Euclidean normal bundle has
$$
 w(\nu)=(1+x)^{-N-1}.
$$
For an embedding of positive codimension $c$ the top class $w_c(\nu)$ vanishes. It is the restriction of the mod-two dual of the submanifold in the ambient Euclidean space by the Thom class construction, and the ambient positive cohomology vanishes. The identical argument over the integers gives zero Euler class for an oriented normal bundle.

If $N=2^j$ with $j\ge1$, the inverse is $(1+x)^{N-1}$ by Frobenius, so codimension $N-1$ is impossible. Smaller embeddings could be padded by zero coordinates. Thus $m\ge 2N+1$.

**One beyond a power of two.** For $N=p+1$, $p=2^j\ge2$, we give an integral calculation of the configuration-space obstruction (compare [Domínguez, Theorems 4.5 and 4.7](https://morfismos.cinvestav.mx/sites/default/files/Upload/vol21-n2-1.pdf)). Let $G=\operatorname{Gr}_2(\mathbb R^{p+2})$ with tautological plane $S$, $w=w_1(S)$ and $v=w_2(S)$. This closed connected manifold of dimension $2p$ is orientable since $TG=\operatorname{Hom}(S,S^\perp)$ has first class $(p+2)w=0$.

For an orthogonal plane bundle $S$ denote by $S_l$ the plane representation in which rotations act by $l$ times their angle and the standard reflection acts by conjugation. In particular $S_2$ is the traceless symmetric endomorphisms, with the two eigenlines of a nonzero element perpendicular. Hence $B=P(S_2)$ parametrizes unordered pairs of orthogonal lines, and the double cover ordering them is the unit sphere of the tautological line, of first class $z$. An embedding of $\mathbb RP^{p+1}$ into $\mathbb R^{2p}$ would give a map $B\to\mathbb RP^{2p-1}$ by taking the line of the difference of the two images. The double cover is pulled back from the target. Thus $z^{2p-1}$ would lift to integral cohomology since the target is odd-dimensional orientable and its integral top class reduces to its mod-two top class.

In the mod-two projective bundle formula $z^2=wz$, because $S_2$ splits after the splitting principle as a trivial line plus the tensor product of the two line summands of $S$. The projection $\pi:B\to G$ is also the unit circle bundle of $S_4$ by doubling angles on the unoriented lines of $S_2$. Its orientation system is $\mathbb Z_w$, and $e(S_4)=4e(S)$ in that system. Indeed the fourth-power map from the unit circle of $S$ to that of $S_4$ respects reflections and multiplies the winding obstruction to extending a section over each two-cell by four.

Integrating a hypothetical lift along the fiber gives $c\in H^{2p-2}(G;\mathbb Z_w)$ reducing to $w^{2p-2}$ since $\pi_!(z)=1$ modulo two. By the circle Gysin sequence $4c e(S)=0$. But $H^{2p}(G;\mathbb Z)=\mathbb Z$, and
$$
 \int_G w^{2p-2}v=1\pmod2.
$$
To see the last equality pass to $P(S)$ and multiply by the first line class $a$ before integrating. With $b$ the perpendicular second line class we integrate $a^2 b(a+b)^{2p-2}$. Over $\mathbb RP^{p+1}$ parametrizing the first line, the second is in the projectivization of its orthogonal complement of rank $p+1$. The fiber integrals of $b^{p+i}$ are the degree-$i$ parts of the inverse total class $1+a$ of this complement by the projective bundle relation, and lower powers integrate to zero. The answer is therefore
$\binom{2p-2}{p-1}+\binom{2p-2}{p}$ modulo two. The first is even and the second odd by the binary expansion of $2p-2$. This contradicts $ce(S)=0$ and proves $m\ge 2p+2$.

**Complex case.** Write $N=d-1\ge2$, $\alpha=\operatorname{popcount}(N)$. We prove
$$
 m_{\mathbb C}(d)\ge 4N-2\alpha+2 .
$$
Suppose there were an embedding in $\mathbb R^{4N-2\alpha}$, padding by zeros as necessary. Its oriented normal bundle $E$ has rank $2s=2(N-\alpha)>0$ and Euler class zero. With $L$ the dual tautological complex line and $h=c_1(L)$, the stable tangent identity $T\oplus\mathbb C=(N+1)L$ follows by applying $\operatorname{Hom}(L^*,\cdot)$ to the tautological sequence. Hence $w_2(E)$ is the reduction of $(N+1)h$ and $E$ has a spin-c structure with determinant $L^{N+1}$. To see the spin-c lifting criterion directly, recall that the signs on triple overlaps for lifts of the oriented transitions to Spin represent $w_2$, and the signs for square roots of the line transitions represent $c_1$ modulo two. When they agree in cohomology one adjusts signs so that the pairs satisfy the cocycle condition modulo the diagonal sign.

For formal oriented roots $x_i$ of $E$, the two half-spin characters are
$$
 2^{s-1}e^{(N+1)h/2}\left(\prod_i\cosh(x_i/2)\ \pm\ \prod_i\sinh(x_i/2)\right).
$$
Indeed in the exterior-algebra model on $s$ generators each coordinate plane rotation has weights $\pm1/2$ according to occupation, with the parity of the number occupied selecting the half. The central circle acts by the square root of the determinant. The second product vanishes since it contains the Euler class. The first is multiplicative and stable and thus equals $\cosh(h/2)^{-N-1}$ by the tangent identity. Either character is therefore the Chern character of the rational K-class
$$
 2^{s-1}\left(\frac{2L}{1+L}\right)^{N+1}.
$$
By the projective bundle theorem $K^0(\mathbb CP^N)=\mathbb Z[u]/(u^{N+1})$, $u=L-1$. The Chern character is injective rationally since $e^h-1$ starts with $h$. Multiplication by the integral unit $L^{-N-1}$ now forces $2^{s-1}(1+u/2)^{-N-1}$ to be integral. Its highest coefficient is
$$
 (-1)^N 2^{s-1-N}\binom{2N}{N}.
$$
Its two-adic valuation is $-1$, because $v_2(k!)=\sum_{a\ge1}\lfloor k/2^a\rfloor=k-\operatorname{popcount}(k)$. This contradiction proves the bound, including $N=3$ without a smoothing assumption. Substitution of $N=2^j$ or $2^j+1$ proves the claimed complex equalities.

## 5. A sharp completion theorem in dimension eight

Write $v(t)=\sum_{j=0}^3 v_jt^j$ with $v_j\in\mathbb C^2$. After the 21 readings $D,X,Y$ at $0,\ldots,6$, we first construct a completion using the real span of
$$
 J_{ij}(v)=2\Im(v_i^*v_j),\qquad 0\le i<j\le3.
$$
Write coordinates in the order $01,02,03,12,13,23$. Use the four rows
$$
 J_{03}-2J_{01},\quad J_{03}-2J_{23},\quad
 J_{12}-2J_{23},\quad J_{02}+J_{03}+J_{12}+J_{13}-4J_{23}.
$$
These are explicit traceless Hermitian matrices by the cross-term rule in Section 2. Each consists of two identical blocks, each $-i$ times a nonzero real skew matrix whose upper triangle is the row of coefficients. Its Pfaffian is zero by substitution into $Q$ below, so each block has rank two. The simultaneous kernel in the six coordinates is
$$
 K_2=\{(t,b,2t,2t,-b,t): t,b\in\mathbb R\}.
$$

### 5.1. Exact description of the ambiguities

For two nonzero signals with the same first 21 readings we already know $w=r v$ with $r\bar r=1$. In reduced form $r=U/V$, unique factorization gives $U\mid\bar V$, and degrees coincide. Thus up to a constant phase $r=\bar V/V$. Then $V$ divides each component of $v$ and
$$
 v=f h,\quad w=\bar f h,\qquad f=A+iB,\quad A,B\in\mathbb R[t],\quad h\in\mathbb C[t]^2.
$$
Here $f=V$, $1\le l=\deg f\le3$, $\deg h\le3-l$ in the nontrivial case. Conversely any such pair has identical polynomial Gram data, and if $A,B$ are independent and $h\ne0$ it is not phase equivalent. The same converse works with $\deg f\le l$.

Let $P_{ij}=A_iB_j-B_iA_j$ and $G_{ij}=\Re(h_i^*h_j)$, extended by zero outside their indices. Then
$$
 k_{ij}=\tfrac14(J_{ij}(v)-J_{ij}(w))
       =\sum_{a,b}P_{ab}G_{i-a,j-b}.
$$
Every real positive semidefinite $G$ of size at most three occurs, since the underlying real inner product space of $\mathbb C^2$ has dimension four. In dimensions two and three every alternating matrix is decomposable ($P=A\wedge B$), by reducing it to a single alternating two-by-two block. In dimension four the same holds precisely when
$$
 Q(k)=k_{01}k_{23}-k_{02}k_{13}+k_{03}k_{12}=0
$$
since the determinant is $Q^2$ and the rank is even. This gives the following exhaustive cases for the six coordinates. For the lower bound we also retain the full vector $h$ before passing to these coordinates.

* $l=3$. The possible nontrivial differences are exactly the nonzero null vectors of $Q$.
* $l=1$. Up to a nonzero scalar the vector is
$$
 T(G)=(G_{00},G_{01},G_{02},G_{11}-G_{02},G_{12},G_{22}),\qquad 0\ne G\succeq0.
$$
* $l=2$. Write $(a,b,c)=(P_{01},P_{02},P_{12})\ne0$ and $G=\left(\begin{smallmatrix}u&v'\\v'&w'\end{smallmatrix}\right)\succeq0$ nonzero. Below use $v,w$ for the scalar entries $v',w'$. Then
$$
 F_G(a,b,c)=(ua,ub+va,vb,uc+vb+wa,vc+wb,wc),
 \qquad Q(F_G)=(uw-v^2)(ac-b^2).
$$
For each such $G$ the map $F_G$ is injective. For $u>0$ the first, second and fourth entries recover $a,b,c$ in order. For $u=0$ we have $v=0,w>0$ and the last three entries suffice.

### 5.2. Sufficiency

On $K_2$, $Q=5t^2+b^2$ excludes the first case. In the second, $G_{00}=G_{22}=t$ and $G_{02}=2t$ contradict positive semidefiniteness unless $t=0$, when both outside rows vanish and $G_{11}=0$ as well. In the third case positive $Q$ requires $u,w>0$ and $ac>b^2$. But $k_{12}-k_{03}=uc+wa$ cannot vanish for nonzero $a,c$ of the same sign. Hence four suffice.

### 5.3. Necessity

Suppose three arbitrary Hermitian readings $H_1,H_2,H_3$ completed the 21 fixed ones, adding zero matrices if necessary. For $h$ fixed, the differences of these readings on $f h,\bar f h$, divided by four, depend linearly on $P=A\wedge B$. Indeed, if $T_h$ sends a scalar coefficient vector to the coefficients of its product with $h$, the $j$-th difference divided by four is
$$
 -\Im(A^T T_h^* H_j T_h B).
$$
The imaginary part of a Hermitian matrix is real skew-symmetric. This gives a continuous family of linear maps on alternating coordinates, unchanged by a unit scalar on $h$.

For constant $h=\xi$ a unit vector in $\mathbb C^2$, denote this three-row map on the six coordinates by $U_\xi$. By the $l=3$ case its kernel avoids all nonzero null vectors of $Q$. Therefore it is definite, since its unit sphere is connected. The form $Q$ has signature $(3,3)$, so the kernel has dimension exactly three. Put $K=\ker U_{(1,0)}$.

**Positive case.** For $l=1$, take $A=1,B=t$ and allow all three vector coefficients of $h$ to vary. The three divided differences are three Hermitian quadratic forms on $\mathbb C^6$ (each original signal depends complex linearly on $h$). They have no common nonzero zero, since $(1+it)h$ and $(1-it)h$ are inequivalent for every nonzero $h$.

We justify why a real combination of the three forms must then be positive definite. If zero lies outside their joint image on positive semidefinite trace-one matrices under the three trace pairings, strict separation proves the claim. Otherwise take an extreme point of the compact convex fiber over zero. Its rank $r$ satisfies $r^2\le4$, since on its support any nonzero Hermitian perturbation killing the trace and the three pairings permits both signs of a sufficiently small perturbation. Rank one would give a common zero. At rank two, the affine map from trace-one Hermitians on the support to $\mathbb R^3$ is an isomorphism by the same extremality argument. The positive semidefinite part there is a solid three-ball by the Pauli coordinates, with the chosen point in its interior and rank-one boundary $\mathbb CP^1$. Radial normalization of the three readings on that boundary thus has degree $\pm1$. But it extends, by the assumed absence of common zeros, over $\mathbb CP^5$. The generator of $H^2(S^2;\mathbb Z)$ would pull back to a generator whose square is nonzero on $\mathbb CP^5$, contradicting the zero square on $S^2$. This proves the assertion.

Take this positive combination and restrict to $h(t)=(g(t),0)$ for real $g$ of degree at most two. The resulting form on its three real coefficients is the pairing of a row $Y=(a,b,c,d,e,f)$ in the row space $K^\perp$ of $U_{(1,0)}$ with $T(gg^T)$, by the $l=1$ expansion. Thus
$$
 M=\begin{pmatrix}a&b/2&(c-d)/2\\b/2&d&e/2\\(c-d)/2&e/2&f\end{pmatrix}>0
$$
by testing rank-one $G$. Then $Q(Y)>0$. Indeed set $r=(c-d)/2$. Positivity of the Schur complement of $d$ on the vector $(\sqrt f,\sqrt a)$ gives
$$
 4be\sqrt{af}\le (b\sqrt f+e\sqrt a)^2
 < 8d(af+r\sqrt{af}).
$$
Consequently $af-be+cd>(\sqrt{af}-d)^2$. However $K^\perp$ is negative definite for $Q$. To see this, the symmetric orthogonal involution $R$ with $2Q(x)=x^TRx$ reverses the coordinate order and negates positions $02,13$. It takes the Euclidean complement of $K$ onto its $Q$-orthogonal complement and preserves $Q$. The latter complement is negative by the signature. This is a contradiction.

**Negative case.** Use $l=2$. Let $G$ run over the trace-one positive semidefinite real two-by-two matrices, a disk with $(\alpha,\beta)=(u-w,2v)$ and $\alpha^2+\beta^2\le1$. Choose the columns of the positive semidefinite square root of $G$ as $h_0,h_1\in\mathbb R^2\subset\mathbb C^2$. This choice is continuous and never gives the zero polynomial. The three divided differences define a continuous three-by-three matrix on $(a,b,c)$. It must be invertible throughout the disk, since every nonzero triple is decomposable and would otherwise give an actual ambiguity.

On the boundary $G=(x,y)^T(x,y)$ for $x^2+y^2=1$, the square root is $G$ itself. Thus $h(t)=(x+yt)\xi$ with $\xi=(x,y)^T$, and the matrix of the three differences is $U_\xi F_G$, by first multiplying both real scalar polynomials $A,B$ by $x+yt$. In particular $F_G$ is injective with image in $Q=0$. The line of $\xi$ on the boundary contracts through complex lines. Explicitly the vector
$$
 (1+\alpha+i\beta,\ \beta+i(1-\alpha))^T/2
$$
equals $(x+iy)\xi$ there and never vanishes on the disk. Normalize it and contract radially to the center, then join the constant unit vector to $(1,0)^T$. Since $U_\xi$ ignores scalar phase and has definite kernel for every unit vector, this deforms the invertible boundary loop to $U_{(1,0)}F_G$ through invertible matrices, with $G$ kept on the boundary.

Use the three coordinates
$$
 L(k)=(k_{01}+k_{23},\ k_{02}-k_{13},\ k_{12}+k_{03}).
$$
Their common kernel is the negative eigenspace $E_-$ of $R$. Every negative three-plane is a graph from $E_-$ to the positive eigenspace $E_+$ of a linear map $C$ of norm less than one, by projection and negativity. Thus we can continuously deform the quotient by $K$ to $L$ through maps $L_\tau(k)=L(k_+-\tau Ck_-)$, $1\ge\tau\ge0$, with negative kernels. The map $L_1$ differs from $U_{(1,0)}$ by an invertible target change, which preserves contractibility of loops. All $L_\tau F_G$ on the boundary remain invertible. Consequently $LF_G$ would be contractible in $\operatorname{GL}_3(\mathbb R)$.

In coordinates $A=(a+c)/2$, $D=(a-c)/2$, $b$, the latter map has rows
$$
 A+\alpha D,\qquad \beta D+\alpha b,\qquad A-\alpha D+\beta b .
$$
Subtract the first row from the third, continuously remove $\alpha D$ from the first row, and deform the coefficient $-2\alpha$ in the last row to $-\alpha$. The lower determinant stays $\beta^2+s\alpha^2>0$ for $1\le s\le2$. The resulting loop is a full turn of a plane fixing a line. Fixed changes of basis preserve contractibility. Gram-Schmidt retracts the positive determinant component onto $\operatorname{SO}(3)$. A full turn is noncontractible since in the unit quaternion double cover, acting by conjugation on imaginary quaternions, the lift of a rotation by $\theta$ about a unit axis $I$ is $\cos(\theta/2)+I\sin(\theta/2)$ and its endpoints differ after one turn. A contractible loop would lift to a closed loop. This contradiction proves necessity and Theorem 3.

Since the 21 readings are independent, the same obstruction holds whenever the measurement span contains their span. Change basis, discard redundant readings and apply the argument. This includes any seven distinct real interpolation nodes and invertible complex changes of signal coordinates. A 24-measurement family whose span avoids such a subspace is outside the theorem.

## 6. Real hyperplanes and projected polynomial squares

Let $P_n$ be the space of degree-$n$ homogeneous binary forms over $\mathbb C$, equivalently polynomials of degree at most $n$ by homogenization. Include roots at infinity. Every real hyperplane $H\subset P_n$ is $\{f:\Im L(f)=0\}$ for a nonzero complex linear form $L$ (for a real defining functional $b$ use $L(f)=b(if)+ib(f)$). Consider all measurements $f\mapsto R(f^2)$ with $R:P_{2n}\to\mathbb R^m$ real linear. Injectivity modulo sign is equivalent to $R(fg)\ne0$ whenever $f,g\in H$ are nonzero. This follows by factoring the difference of two squares and inverting the sum and difference substitution.

### 6.1. Every real three-plane contains a product

We show that every real three-plane in $P_{2n}$ contains a product of two nonzero elements of $H$. Since $\dim_{\mathbb R}P_{2n}=4n+2$, this proves the lower bound. Write the plane as $p_x=\sum_{i=1}^3 x_i p_i$ for real $x\in S^2$ and real-linearly independent forms $p_i$. For a factorization $p_x=FG$ into degree-$n$ forms, the number $L(F)L(G)$ is independent of the reciprocal scalings of the factors. If it is real we can put both factors in $H$. When both evaluations are nonzero make the first real by reciprocal scaling, and if one vanishes make the other real. Thus under the contrary assumption
$$
 \Im(L(F)L(G))\ne0
$$
for every such factorization. This property is open in the triple. Indeed the projective factors lie in a compact product of projective spaces, multiplication is continuous and never zero there, and one can choose continuous representatives locally, absorbing the scalar needed for equality into the second factor. A sequence of violations therefore has a limiting violation.

We can consequently perturb the triple to general position. The precise conditions used are as follows.

1. The map $x\mapsto p_x$ meets the multiple-root locus only at finitely many points, transversely, each with a single double root and all other roots simple.
2. The real evaluation $E_z:\mathbb R^3\to\mathcal O(2n)_z$, $x\mapsto p_x(z)$, has rank two on the root sphere $\mathbb CP^1$ except possibly at finitely many rank-one points. It never has rank zero.

Here are details justifying the generic step. As the triple varies, at fixed $x$ the parameter derivative onto $P_{2n}$ is surjective, and at fixed $z$ that onto the real two-by-three evaluation matrix in a local trivialization is surjective. Thus for each smooth stratum the joint inverse image is smooth of the indicated codimension. Regular values of its projection to the triple parameters give transverse slices by the differential criterion, and Sard's theorem excludes only a measure-zero set. The nonzero forms with $r$ distinct roots of specified multiplicities are smooth of complex codimension $2n-r$, using the distinct roots and one nonzero scalar as local parameters. Locally one can recover each root as the mean of the roots in its own disjoint small disk, a smooth function by the contour integral of the logarithmic derivative. The evaluation rank-one stratum has real codimension two by a nonzero pivot, and rank zero has codimension six. Both parameter domains are real surfaces, so all strata of higher codimension are avoided. Compactness and avoidance of deeper strata make the remaining exceptional sets finite.

Consider the incidence surface
$$
 \Sigma=\{(x,z)\in S^2\times\mathbb CP^1:p_x(z)=0\}.
$$
Over the first sphere it is a $2n$-sheeted cover away from the exceptional values, with simple branching. Indeed near a double root the isolated quadratic factor can be written after translation as $u^2-D(x)$, with smooth coefficients obtained by separating the other simple roots. The complex discriminant coordinate $D$ is a real local coordinate pair by transversality. Hence the local equation is smooth and a small loop exchanges just two roots.

**If a rank-one evaluation occurs**, the surface is connected. Over the complement of the finitely many rank-one points in the second sphere there are two continuous graphs, the positive and negative unit normals to the two evaluation rows. The target line is complex oriented, so these labels are globally consistent. Each graph is connected. Over a rank-one point the fiber is a circle, which meets the closure of each graph by compactness, since the two opposite limiting normals lie in that fiber. The union is connected.

Deleting the finitely many fibers over branch values of the first projection removes finitely many points and leaves the connected surface path connected. Its covering monodromy is therefore transitive on the $2n$ roots. The fundamental group of a punctured sphere is generated by small loops about its punctures transported to a base point. These act by transpositions. A transitive group generated by transpositions is the full symmetric group, since the graph of generating edges is connected and edge exchanges generate all exchanges along paths. In particular it acts transitively on $n$-subsets.

Now fix a regular $x$. Along any path avoiding the branch values, an $n$-subset determines continuously varying projective factors and hence a continuous nonzero imaginary part as above. Monodromy implies that all subsets at $x$ have the same sign. Transport to $-x$, also regular. All subsets there must have that same sign. But $p_{-x}=-p_x$ has the identical roots and negates the product of the evaluations for each subset. This is impossible.

**If every evaluation has rank two**, the surface consists of two disjoint graphs over the second sphere, exchanged by $(x,z)\mapsto(-x,z)$. Over regular $x$ the number of roots in each graph is constant, since the regular base is connected. Antipodal exchange shows both numbers are $n$. Select the first graph. Its roots give a continuous map $F:S^2\to P(P_n)$ to the projective space of degree-$n$ forms, including above branch values by taking multiplicities. Indeed colliding sheets lie in the same graph by disjointness and compactness, and their product factor varies smoothly by the local quadratic description.

Choose a root $z_0$ in this graph over a regular value. The hyperplane of forms vanishing at $z_0$ meets $F$ at exactly one parameter $x_0$, since the graph is single valued over $z_0$. To check transversality, observe that $E_{z_0}$ restricted to $T_{x_0}S^2$ is an isomorphism as its kernel in $\mathbb R^3$ is the line of $x_0$, and the complementary factor does not vanish at $z_0$. Hence the pullback of the mod-two hyperplane class evaluates to one on the sphere, by counting this regular inverse image. Every complex hyperplane represents that same class. In particular $F$ cannot miss $\{L=0\}$, whose complement is contractible affine space. This again contradicts the assumed nonvanishing. The two cases prove the assertion for generic triples and openness finishes the proof for all triples. The obstruction uses the polynomial multiplication structure throughout. It does not exclude eleven arbitrary real symmetric forms in dimension seven.

### 6.2. A small rational replay of the cubic upper bound

We include a parameter variant of [Colbrook's cubic construction](https://raw.githubusercontent.com/ajt60gaibb/OpenProblemsInNLA/main/references/colbrook-frames-2026-09-11/manuscripts/twelve_measurements.pdf) to make the restricted equality independent of an external certificate. Use $n=3$, $b=1/4$, $\epsilon=1/5$, $c=2+i$ and
$$
 L_0(f)=f_2+\epsilon b f_1+\epsilon f_0,\qquad L=c L_0 .
$$
Use seven real inputs and set
$$
 f_0=x_1+(2-i)x_4+(1+2i)x_5,\qquad
 f_1=-2i x_1+(2-i)x_3,\qquad
 f_2=(2-i)x_2-x_5,\qquad f_3=2x_6+2ix_7.
$$
Substitution gives $\Im L(f)=0$. For independence, vanishing of $f_3,f_2,f_1$ in turn forces $x_6,x_7,x_2,x_5,x_1,x_3$ to vanish, then $f_0=0$ forces $x_4=0$. Thus the image is all of $H$. On $p=f^2$ read the real and imaginary parts of
$$
 (p_0,\ p_1+b\bar p_6,\ p_2-\bar p_6,\ p_3,\ p_4,\ p_5+bp_6).
$$
For the symmetric matrix entry $(j,k)$ substitute the product of the $j$-th and $k$-th input columns for $p$. In particular the denominator four cancels because the leading coefficients are even. The exact enumeration in the verifier gives maximum absolute entry four, compared with 144 in the cited manuscript. This is a coefficient bound in these coordinates, with no claim about optimal height or stability.

The kernel of the displayed output projection consists exactly of $z(z-b)(t z^4+\bar t)$ for complex $t$. Normalize any nonzero member to $|t|=1$ by positive scaling. Its four moving roots form a square on the unit circle with $t\gamma^2=\pm i$. For monic cubic factors $F,G$ of the member divided by $t$, we need $\Im(c^2 t L_0(F)L_0(G))\ne0$.

If the two fixed roots are together, the factors are $z(z-b)(z-\gamma)$ and $z^3+\gamma z^2+\gamma^2z+\gamma^3$. Their evaluations under $L_0$ differ from $-\gamma,\gamma$ by at most $a=b+\epsilon b^2$ and $e=\epsilon(1+b)$ respectively. The main imaginary part has absolute value three, and the error is at most $5(a+e+ae)=185/64<3$.

If the fixed roots split, write $F=z(z^2-Sz+P)$, $G=(z-b)(z^2+Sz+P')$. Then
$$
 L_0(F)=-S+\epsilon b P,\qquad L_0(G)=(1-\epsilon b^2)S-b .
$$
For adjacent moving roots $|S|=\sqrt2<3/2$, $tS^2=\pm2$. The main imaginary part from $-c^2t S^2$ has absolute value eight. With $r=3/2$ the error is bounded by $5[r(\epsilon b+b+r\epsilon b^2)+\epsilon b(b+r\epsilon b^2)]<8$. For opposite moving roots $S=0$, $P=-\gamma^2$, and the absolute imaginary part is $3\epsilon b^2>0$. These exhaust the ten partitions. The asserted equality within the projected-square model follows.

## 7. Comparison and remaining gaps

[Wang and Xu, Theorems 5.1 to 5.3](https://arxiv.org/pdf/1605.08034) and [Xu, Theorems 4.3 and 4.8](https://arxiv.org/pdf/2506.17572v2) give the real families in Theorem 2 and the following complex bounds for $d>4$. Put $\alpha=\operatorname{popcount}(d-1)$, $\delta=1$ for even $d$ and zero otherwise. Put $\epsilon=1,2$ for odd $d$ with $\alpha\equiv2,3\pmod4$, respectively, and zero otherwise. Their interval is
$$
 [4d-2-2\alpha+\epsilon,\ 4d-3-\alpha-\delta].
$$
The gap is $\alpha-1-\epsilon-\delta$. This quoted comparison includes the stronger odd-dimensional obstructions, which are not needed in our proofs. The upper endpoint can improve on the count in Theorem 1 when $\alpha>2$. [Heinosaari, Mazzarella and Wolf, Theorems 3 and 6](https://arxiv.org/pdf/1109.5478) discuss Milgram's construction and lower bounds for normalized pure states. Normalized observable counts cannot automatically be used for unknown norms. Wang and Xu explicitly remark following Theorem 5.2 that their upper bound also holds for $d>2$, which includes ten in dimension four. Our construction directly treats arbitrary norms.

[Conca, Edidin, Hering and Vinzant](https://arxiv.org/abs/1312.0158) establish the generic complex frame threshold as a sufficient count and give necessity for $d=2^j+1$ in the frame setting. [Vinzant](https://arxiv.org/abs/1502.04656) gives eleven frame vectors in dimension four. [Huang and Kim, Theorem 1.2](https://arxiv.org/pdf/2607.27719) exclude ten **vectors** there. Their hyperplane argument uses rank one. [Mondragon and Voroninski](https://arxiv.org/abs/1306.1214) concern four generic orthonormal bases. None of these frame results rules out ten unrestricted Hermitian measurements.

For real $d\ge5$ the general Wang-Xu lower estimates are $2d-6\lfloor\log_2(d-1)\rfloor+6$ for odd $d$ and $2d-6\lfloor\log_2(d-2)\rfloor+4$ for even $d$. One can also restrict to any smaller dimension. [Colbrook, Theorem 1](https://raw.githubusercontent.com/ajt60gaibb/OpenProblemsInNLA/main/references/colbrook-frames-2026-09-11/manuscripts/twelve_measurements.pdf) obtains twelve real measurements in dimension seven by a quotient of products of complex cubics. This does not imply optimality. The following entries are consequences of the indicated results and restriction, without a claim to an exhaustive search for stronger embeddings.

| $d$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| real | 2 | 5 | 6 | 9 | 10 | 10 to 12 | 10 to 14 | 17 | 18 | 18 to 21 | 18 to 22 |
| complex | 3 | 8 | 10 | 16 | 18 | 23 | 24 to 25 | 32 | 34 | 39 | 40 to 41 |

The first unresolved complex interval in this comparison starts at dimension eight. No assertion here settles that interval or the real minimum in dimension seven.

## 8. Reproduction

Run `python3 -IB verify.py`. The two optimized invocations `python3 -IBO verify.py` and `python3 -IBOO verify.py` must exit with status 2. The checker uses exact integer and rational operations. It verifies coefficient identities, ranks and the finite characteristic-class calculations described in its output. The uniform arguments, including the bundle identifications and the incidence and monodromy arguments, are mathematical proofs above, independent of finite tests.
