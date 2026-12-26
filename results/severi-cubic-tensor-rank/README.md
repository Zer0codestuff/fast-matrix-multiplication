# Ordinary tensor rank of the four Severi cubics

Research manuscript. The proof and exact computations below are provided for independent review.

## Results

For a cubic form $f$ on $V$ write

$$
T(X,Y,Z)=[stu]\,f(sX+tY+uZ),\qquad H_X=T(X,-,-).
$$

We bound the **ordinary rank** of this ordered trilinear tensor, allowing three unrelated linear forms in every summand. In characteristic zero $T(X,X,X)=6f(X)$. The coefficient definition works even in characteristics two and three.

| Cubic | $\dim V$ | Ordinary rank over $\mathbb C$ proved here |
|---|---:|---:|
| Symmetric $3\times3$ determinant | 6 | $11$ |
| Generic $3\times3$ determinant | 9 | $18$ |
| $6\times6$ Pfaffian | 15 | $\ge 32$ |
| Cartan cubic | 27 | $\ge 60$ |

The lower bounds hold over **every field** for the models below, except that the symmetric determinant requires characteristic different from two. The upper 11 holds if $2$ is invertible and $-1$ is a square. The upper 18 holds over every field with a primitive cube root of unity, including $\mathbb F_4$. Both upper bounds use weighted symmetric tensors. In particular over $\mathbb C$ the ordinary, partially symmetric and Waring ranks coincide in each of the first two rows.

For the generic determinant this gives an answer to [Shitov, Question 11.1, p. 22](https://vixra.org/pdf/2010.0193v1.pdf), which asks whether the ordinary rank is 17 or 18. The upper bound is due to [Conner, Gesmundo, Landsberg and Ventura](https://doi.org/10.1007/s00037-021-00217-y). The complex **border** rank is 17 by [Conner, Harper and Landsberg, Theorem 1.2](https://arxiv.org/abs/1911.07981). The distinction matters here. Our argument takes bases from an actual decomposition. It does not apply to a limiting family of bases.

The nine-variable determinant tensor is the grouped Kronecker square of the three-variable alternating tensor. In row and column coordinates its entries are the products of the two alternating symbols. The four cubics are described together in [Iliev and Manivel, §3.1](https://arxiv.org/pdf/1102.3618). For comparison, [Derksen and Teitler, Table 2](https://arxiv.org/abs/1409.0061) give a Waring lower bound of 24 for the cubic Pfaffian. We make no exhaustive priority claim for the results in the table.

## 1. The argument in brief

Set $d=1,2,4,8$ respectively, $N=3d+3$. We prove

$$
R(T)\ \ge\ 2N+d-2=7d+4.
$$

A line making excessive contact with the cubic forces its two Hessian slices to have joint tensor rank at least $N+d+1$. Thus a three-dimensional cut of cost at most $N+d$ that meets the open set $f\ne0$ must cut the cubic in a triangle. Its three vertices are singular points of the **ambient** cubic.

In a putative short decomposition, every triple from every physical basis dual to a basis of first factors satisfies the cut budget. The triangles force all these dual basis vectors into the singular locus. Basis exchanges then split the first factors into groups on which the cubic polarization vanishes in any two slots. Counting the costs of these groups gives the contradiction. The proof uses no simultaneous diagonalization theorem, smoothability assumption, or classification of linear spaces on the singular locus.

## 2. A two-slice estimate

Let $A,B$ be $N$ by $N$ matrices with full joint row and column spans. Write $a=\operatorname{rank} A$ and $b$ for the rank of the induced map $\ker A\to\operatorname{coker} A$ given by $B$. For symmetric matrices $b$ is the rank of the bilinear form $B$ restricted to $\ker A$. Then

$$
R(A,B)\ \ge\ 2N-a-b. \tag{1}
$$

To prove this, divide a decomposition of length $r$ into the $l$ terms with nonzero first coefficient and the rest. Absorbing scalars gives

$$
A=UV,\qquad B=UDV+U'V'
$$

with $D$ diagonal of size $l$ and $U'$ of width $r-l$. Put $m=\operatorname{rank}V$ and $n=\operatorname{rank}U$. Then $a\ge m+n-l$. Restrict the induced map further to $\ker V$ and project further to the quotient by $\operatorname{im}U$. The first operation leaves $V'$ injective on a space of dimension $N-m$, and the second leaves $U'$ surjective onto a space of dimension $N-n$, by the joint span hypotheses. The resulting product has rank at least $(N-m)+(N-n)-(r-l)$. Adding these inequalities gives (1). This is a lower-bound fragment of classical pencil rank theory with an elementary proof that includes singular pencils.

## 3. Cubics and their slices

We can extend to an algebraic closure for the lower bound. Take three $d$-spaces with nonsingular quadratic forms, all denoted by $q$, with nondegenerate polar pairing $\langle x,y\rangle=q(x+y)-q(x)-q(y)$. Consider

$$
f(a,b,c,x,y,z)=abc-aq(x)-bq(y)-cq(z)+t(x,y,z).
$$

Here $t$ is trilinear. In each slot its representing bilinear map, for example $t(x,y,z)=\langle x,m(y,z)\rangle$, satisfies $q(m(y,z))=q(y)q(z)$. It suffices to check this for one slot. Fixing a nonisotropic argument gives a similarity of equal-dimensional quadratic spaces. Its adjoint is the inverse times the similarity multiplier and has the same multiplier. This proves the other identities on dense opens and hence everywhere.

The concrete choices are as follows.

* For $d=1$ use $q(x)=x^2$ and $t=2xyz$, with $2\ne0$. Take the diagonal entries $a,b,c$ and the opposite off-diagonal entries $x,y,z$ in the symmetric matrix.
* For $d=2$ use $q(x)=x_1x_2$ and $t=x_1y_1z_1+x_2y_2z_2$. The pairs of entries are $(23,32),(31,13),(12,21)$ in ordinary one-based matrix indices.
* For $d=4$ use $2\times2$ matrices, $q=\det$, and $m(y,z)=z^{\mathsf T}Jy$ with $J_{12}=1$, $J_{21}=-1$ and zero diagonal. The skew matrix has diagonal blocks $aJ,bJ,cJ$ and upper blocks $z,y,x$ in positions $12,13,23$. Eliminating the first block replaces the last two diagonal coefficients by $b-\det(z)/a$ and $c-\det(y)/a$ and replaces $x$ by $x-z^{\mathsf T}Jy/a$. The four-by-four Pfaffian is the product of those diagonal coefficients minus the determinant of that last block. Multiplying by $a$ gives $f$. This polynomial identity holds also at $a=0$ and after reduction modulo two.
* For $d=8$ take the split octonion norm and $t(x,y,z)=\operatorname{Tr}((xy)z)$. Thus $m(y,z)=\overline{yz}$. This is the split Cartan cubic. For explicit integral coordinates, write a Zorn matrix as $(r,u,v,s)$ with $u,v$ three-vectors. The norm is $rs-u\cdot v$, conjugation is $(s,-u,-v,r)$ and trace is $r+s$. The product with $(R,U,V,S)$ is

$$
(rR+u\cdot V,\ rU+Su-v\times V,\ Rv+sV+u\times U,\ sS+v\cdot U).
$$

Expanding the dot and cross products gives both $\operatorname{Tr}((xy)z)=\langle x,\overline{yz}\rangle$ and multiplicativity of the norm. These integral polynomial identities are also checked in the replay. Only bilinear maps and quadratic forms will be used below.

### Diagonal reduction

The identity

$$
a f=(ab-q(z))(ac-q(y))-q(ax-m(y,z))
$$

gives invertible linear changes preserving $f$. For fixed $v,w$, send $y,z$ to $y+av,z+aw$, add $\langle z,w\rangle+a q(w)$ to $b$, add $\langle y,v\rangle+a q(v)$ to $c$, and add $m(v,z)+m(y,w)+a m(v,w)$ to $x$. This fixes the three parenthesized arguments on the right, with $a$ unchanged, and the inverse uses $-v,-w$. The other two choices of pivot work by the same identity.

If all three diagonal entries of a nonzero vector vanish, a nonzero off-diagonal entry and nondegeneracy of its pairing allow a shear creating a nonzero diagonal entry. Call this entry $a$, relabeling the three slots and their forms if necessary. Eliminate $y,z$ by the shear. If $x\ne0$ and $b=c=0$, a shear at $b$ shifting $x$ and leaving the other off-diagonals zero makes $c\ne0$. A pivot at a nonzero $b$ or $c$ now eliminates $x$ with the other off-diagonals still zero. This proves the diagonal reduction for every nonzero vector.

Call a point of the cubic **simple** if $df$ is nonzero and **singular** otherwise. At a diagonal point these types correspond to two and one nonzero diagonal entries respectively. At any diagonal point the Hessian $H$ has diagonal-coordinate block

$$
\begin{pmatrix}0&c&b\\ c&0&a\\ b&a&0\end{pmatrix}
$$

and three more blocks equal to the polar pairings multiplied by $-a,-b,-c$. Consequently

* at $f(X)\ne0$, $H_X$ has rank $N$ if $2\ne0$, and otherwise rank $N-1$ with kernel $KX$,
* at a simple point $Z$, $H_Z$ has rank $2d+2$,
* at a nonzero singular point $Z$, $H_Z$ has rank $d+2$.

In particular $X\mapsto H_X$ is injective. For independent $Z,X$ with $f(X)\ne0$ the two slices have full joint spans even in characteristic two, since $H_ZX=H_X Z\ne0$ in that case.

## 4. Excess contact costs at least $N+d+1$

Let $Z,X$ be independent with $f(Z)=0$ and $f(X)\ne0$. There are two forbidden events for a pencil of tensor rank at most $N+d$.

**Simple point, contact at least two.** Put $Z=(a,b,0,0,0,0)$ with $ab\ne0$. The coefficient of $s$ in $f(Z+sX)$ is $ab X_c$. If it vanishes, then $H_X$ restricted to $\ker H_Z$ vanishes. Indeed that kernel consists of the diagonal line $b\,\delta a+a\,\delta b=0$, $\delta c=0$, together with the $z$-space. Its restricted form only involves $X_c$. Equation (1) gives at least $2N-(2d+2)=N+d+1$.

**Singular point, contact three.** Put $Z=(a,0,0,0,0,0)$ with $a\ne0$. The quadratic coefficient in $f(Z+sX)$ is $a(X_b X_c-q(X_x))$. Suppose it vanishes. Now $\ker H_Z$ consists of the $a,y,z$ coordinates. On it $H_X$ is the polar form of

$$
-X_b q(y)-X_c q(z)+t(X_x,y,z).
$$

Its rank is at most $d$. For example, if $X_b\ne0$, represent the trilinear term as $\langle y,Lz\rangle$ and complete the square to $-X_b q(y-Lz/X_b)$ using $q(Lz)=q(X_x)q(z)$. The case $X_c\ne0$ is symmetric. If both vanish, the image of $L$ is totally isotropic, of dimension at most $d/2$ by nondegeneracy of the pairing. The off-diagonal paired form has rank $2\operatorname{rank}L\le d$. Thus (1) gives at least $2N-(d+2)-d=N+d+1$ again.

In both arguments all coordinates of $X$ are taken after the same invertible change as $Z$. Contact is the order in the univariate polynomial, with no division by a factorial.

## 5. Low-cost planes must be triangles

Suppose $\dim S=3$, $f|_S\ne0$, and $R(T|_{S\times V\times V})\le N+d$. Write $g=f|_S$ in three homogeneous coordinates. At each projective zero $Z$ of $g$ with $dg_Z=0$, a line through $Z$ and any $X\in S$ with $f(X)\ne0$ has contact at least two. Section 4 forces $df_Z=0$. No point of $g$ has multiplicity three, by the two exclusions together.

At each smooth point of $g=0$ its tangent line is contained in $g=0$. Otherwise that line contains an $X$ with $f(X)\ne0$, violating the first exclusion. Consequently there is no irreducible nonlinear component. Indeed such a component would have multiplicity one by degree and infinitely many smooth points away from the other components over the algebraic closure. At such a point a line component must pass through it, a contradiction. For the smooth-point assertion, some partial of the nonlinear irreducible factor is nonzero, since otherwise in positive characteristic it would be a power over the algebraic closure. This partial has smaller degree and cannot vanish on the whole component.

Thus $g$ is a product of three linear forms. They must be independent, since otherwise a common projective zero would have multiplicity three. The three coordinate vertices in these new coordinates are singular points of the ambient cubic by the first paragraph. Write the corresponding vector basis of $S$ as $u_1,u_2,u_3$. In particular $df_{u_i}=0$ and $H_{u_i}u_i=2df_{u_i}=0$. We will use the identity

$$
df_{\sum_i s_i u_i}=\sum_{i<j}s_i s_j\, T(u_i,u_j,-), \tag{2}
$$

which follows by polarizing the quadratic map $df$. It is an equality on the whole ambient space of covectors, also in characteristics two and three.

## 6. Every dual basis lies in the singular locus

Assume a decomposition $T=\sum_{h=1}^r a_h\otimes b_h\otimes c_h$ with $r\le2N+d-3$ and nonzero summands. Choose a basis $a_1,\ldots,a_N$ among the first factors, possible by injectivity of $H$, and let $X_i$ be the dual basis of $V$. Each coordinate triple $S=\langle X_i,X_j,X_k\rangle$ kills $N-3$ terms, so its restricted rank is at most $N+d$.

Suppose a coordinate pair $P=\langle X_i,X_j\rangle$ contains $X$ with $f(X)\ne0$. All coordinate triples through it have the triangle form. Their union spans $V$. In each such triple normalize the vertex vectors so that $X=u_1+u_2+u_3$.

* If the binary cubic $f|_P$ has three distinct projective roots, each root has exactly one vanishing coordinate in each triangle. By (2) its gradient is a nonzero multiple of the corresponding $T(u_j,u_k,-)$. Thus $H_X(S)$ lies in the fixed span of the three root gradients, independent of $S$. This gives $\operatorname{rank}H_X\le3$.
* Otherwise there is a double root, since the restrictions of the three independent coordinate forms to the pair cannot all vanish at one projective point. This root is a vertex, say $u_3$. The scaled vector $u_3$ is the same in every triple. Indeed it is the unique representative $u$ on that ray satisfying $f(X+s u)=(1+s)f(X)$. Now $H_X(S)$ lies in the fixed space $\operatorname{im}H_{u_3}+K\,df_{X-u_3}$, by (2) and the formulas for $H_X u_i$. Thus $\operatorname{rank}H_X\le d+3$.

Both conclusions contradict $\operatorname{rank}H_X\ge N-1>d+3$. So every coordinate pair lies in the cubic.

All monomials of $f(\sum_i t_i X_i)$ therefore use three distinct variables. Each variable occurs, since otherwise its slice $H_{X_i}$ would vanish. A monomial with nonzero coefficient gives a coordinate triple on which the cubic is exactly a nonzero multiple of $t_i t_j t_k$. Its three original coordinate points are singular in the ambient space by Section 5. Hence $df_{X_i}=0$ for every $i$. This holds for **every** basis selected among the first factors.

## 7. Basis exchange and the final count

For the selected basis draw a graph on $1,\ldots,N$ connecting two distinct indices when some first factor has nonzero coefficients on both in that basis. We show that

$$
T(X_i,X_j,-)=0\quad\text{whenever }i,j\text{ belong to the same component}. \tag{3}
$$

For $i=j$ this is $H_{X_i}X_i=0$. If $a_h=\sum d_i a_i$ has $d_i d_j\ne0$, replace $a_j$ by $a_h$. The dual vector at $i$ becomes $X_i-(d_i/d_j)X_j$. Its gradient vanishes too, proving (3) on edges by quadratic polarization.

For completeness take a shortest path $i_0,\ldots,i_l$ of length $l\ge2$ and induct on length simultaneously for all selected bases. Replace $a_{i_1}$ by a factor witnessing the first edge, and put $\alpha=d_{i_0}/d_{i_1}$. Its coefficients at $i_2,\ldots,i_l$ vanish by shortestness. In the new basis a factor witnessing the second edge acquires a nonzero coefficient at $i_0$ (it had zero there), retaining its coefficient at $i_2$. All subsequent edges survive since their two coefficients are unchanged. The new distance from $i_0$ to $i_l$ is at most $l-1$, and the two dual vectors there are $X_{i_0}-\alpha X_{i_1}$ and $X_{i_l}$. Apply induction in this basis and along the old path from $i_1$ to $i_l$ to obtain (3).

Let $V=\bigoplus U_j$ be the coordinate decomposition by components, with $m_j=\dim U_j$. Every first factor belongs to just one component, so the numbers $r_j$ of terms available on $U_j$ sum to $r$. By (3) and symmetry the tensor vanishes on any two arguments in the same component. Also $df$ vanishes on each $U_j$ by quadratic polarization, and $f$ vanishes there by the coordinate monomial expansion and (3). Every nonzero vector of $U_j$ therefore has slice rank $d+2$.

We use the elementary estimate that a tensor with an injective slice map on an $m$-space and minimum nonzero slice rank $h$ needs at least $m-1+h$ terms. Annihilate $m-1$ independent factors in that slot and take a nonzero vector in their common kernel. Thus $r_j\ge m_j+d+1$. With four or more components this gives $r\ge N+4(d+1)>2N+d-3$.

At least three components are necessary for a nonzero tensor. If there are exactly three, all nonzero blocks use the three different components. For a nonzero $v$ in one component the slice is supported on two transposed off-diagonal blocks between the other two components. Each has rank $h=(d+2)/2$ since their ranks add to $d+2$. This already excludes odd $d$. For the restriction to first component $U_j$ in slot one, consider the second slot on the sum of the **other two** components. Every nonzero vector there has a nonzero component giving a block of rank $h$, isolated by restricting slot three to the remaining component. The slice map on this $(N-m_j)$-space is injective with minimum rank at least $h$. The same elementary estimate gives $r_j\ge N-m_j-1+h$. Summing gives $r\ge2N+3d/2>2N+d-3$.

This contradiction proves all four lower bounds.

## 8. Matching upper decompositions

**Generic determinant.** Let $\omega$ be a primitive cube root of unity. For each permutation $\sigma$ of three indices set $u=X_{1,\sigma(1)}$, $v=X_{2,\sigma(2)}$, $w=X_{3,\sigma(3)}$. Use the following Fourier form of the eighteen-term upper.

$$
T=\sum_{\sigma\in S_3}\frac{\operatorname{sgn}(\sigma)}{3}
\sum_{j=0}^2 (u+\omega^j v+\omega^{2j}w)^{\otimes3}.
$$

The average selects the six ordered mixed terms and the three pure diagonal terms. Every matrix entry occurs in two permutations of opposite signs, so its pure terms cancel. This argument works in characteristic two whenever the field contains $\mathbb F_4$. It gives no descent to $\mathbb F_2$ or to a field without a primitive cube root of unity.

**Symmetric determinant.** Write $(a_1,a_2,a_3)=(a,b,c)$ and $(x_1,x_2,x_3)=(x,y,z)$. Put $A=a+b+c$, $L_j=2a_j-A$, and take $\iota^2=-1$. The ordered trilinear tensor equals

$$
-\frac1{16}\sum_{\epsilon_1\epsilon_2\epsilon_3=1}
(A-2\sum_j\epsilon_j x_j)^{\otimes3}
+\frac18\sum_{j=1}^3\sum_{\delta=\pm1}
(L_j+2\delta\iota x_j)^{\otimes3}
+\frac12 A^{\otimes3},
$$

where each $\epsilon_j=\pm1$. In the first sum signs eliminate all mixed off-diagonal terms except the permutations of $xyz$, whose ordered coefficient is $2$. With two copies of $x_j$ and one diagonal slot the two sums give $-A-L_j=-2a_j$. The diagonal part is $(A^{\otimes3}+\sum_j L_j^{\otimes3})/4$, the six ordered terms of $abc$. This checks the identity even in characteristic three. In characteristic two the symmetric determinant has a different polarization, since the square terms and $2xyz$ have zero ordered polarization.

## Exact replay

From this directory run the following command with Python 3.10 or later and assertions enabled.

~~~sh
python3 -B verify.py | diff -u verified.json -
~~~

The verifier expands the two weighted decompositions in integral quadratic rings before division, checks all ordered entries, identifies the Pfaffian signs by matchings, and checks the composition identities and elimination algebra over the integers. The arbitrary-decomposition argument is Sections 2 through 7. No finite computation substitutes for it.
