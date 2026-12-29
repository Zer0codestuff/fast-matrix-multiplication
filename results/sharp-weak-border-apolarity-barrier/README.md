# A sharp barrier for weak border apolarity, even with all ordinary powers

**Theorem, 29 December 2026.** Over the complex numbers. Internal hostile proof audit and exact finite regression checks passed; external peer review is still pending. The result concerns certificate strength. The explicit $3d$ lower bound problem remains open here.

## 1. Statement

Let $A,B,C$ have dimension $d$, $X=\mathbb P A\times\mathbb P B\times\mathbb P C$, $S=\mathrm{Sym}(A^*\oplus B^*\oplus C^*)$ with its three gradings. Put $H_I(u)=\dim(S/I)_u$ and $h_r(u)=\min(r,\dim S_u)$. For $T\in A\otimes B\otimes C$, the weak test at $r$ asks for a multihomogeneous ideal
$$
 I\subseteq\operatorname{Ann}(T),\qquad H_I=h_r.
$$
Write $G$ for the ideal of $r$ general points of $X$. Consider the following additional requirements on the **same** witness.

* For **every** $k\ge1$ and multidegree $u$, $H_{I^k}(u)\ge H_{G^k}(u)$. The right hand side is the generic value for the given pair $(k,u)$. These are ordinary ideal powers, including the possibly unsaturated parts. This includes the square tests for $(211),(220)$ and their permutations, as well as all higher degrees and all projected factors.
* The local dimension of the multigraded Hilbert scheme at $I$, and at every coordinate box truncation retaining $(110),(101),(011),(111)$, is at least $3r(d-1)$ in the corresponding Hilbert scheme. In particular all these ambient Zariski tangent dimension tests pass.
* The scheme defined by $I$ in $X$ is smoothable of length $r$. The same holds for the ideal restricted to any nonempty subset of factors, in the corresponding product.
* One may demand invariance under any one specified connected solvable algebraic subgroup of the projective stabilizer of $T$.

Call this list plus the weak test the strengthened test. It is still a relaxation of membership in the distinguished component $\mathrm{Slip}_r$. It makes no demand that the *unsaturated ideal with its prescribed small graded pieces* be smoothable in the multigraded Hilbert scheme.

**Theorem.** Fix any constant $L>1$. There is an absolute constant $K$ such that, for all sufficiently large $d$ depending on $L$, writing
$$
 f(d)=d+d^{2/3}+2\sqrt d,
$$

1. **Every tensor** passes the strengthened test for **every** integer $f(d)+K d^{1/3}\le r\le Ld$.
2. A Zariski general tensor fails even the weak test at every positive integer $r\le f(d)-K d^{1/3}$. In fact, for $r\ge d$ just the shared mixed quadratic spaces and their seven cubic prolongation dimension tests suffice for this failure.

Consequently the worst-case least feasible $r$ for either test is $f(d)+O(d^{1/3})$. The same holds for a general tensor. No monotonicity of the strengthened test in $r$ is assumed. The plain weak test is monotone, by intersecting with the ideal of one general additional point, which raises each unsaturated Hilbert value below the ambient dimension by one. One can avoid countably many proper closed sets over $\mathbb C$.

For example, for any fixed $c>1$ and sufficiently large $d$, the strengthened tests cannot certify $\underline R(T)>\lfloor cd\rfloor$ for **any** $T$ in this format. This includes $c=3$ and applies to the explicit tensors of Lovitz. Moreover generic border rank is at least $\lceil d^3/(3d-2)\rceil$ by the dimension of a sum of $r$ pure tensors. Thus the loss relative to generic border rank is a factor of order $d$. These are direct tests on the given format. Section 6 separately treats one-factor substitution followed by the plain weak test. More general combinations with substitution, auxiliary tensors, equations or further component tests are outside the claim.

### Why these are necessary conditions for border rank

In the usual Grassmannian description one records the annihilators $E_u=I_u^\perp\subset S_u^*$. Multiplication by a variable on $I$ is dual to contraction on $E$. Use divided powers, or symmetric tensors with the corresponding nonzero normalization factors. Thus one needs downward closure under all one-step contractions and $T\in E_{111}$. If $T$ has border rank at most $r$, take limits of spans from $r$ general points, recording all the degrees with Hilbert function $h_r$. The incidence is closed and the parameter space projective. This is the standard border apolarity implication of [Buczyńska and Buczyński](https://arxiv.org/abs/1910.01944). General points attain $h_r$ by independent evaluation, simultaneously in all degrees by increasing degree once full rank has been attained.

Here and below we use the standard projectivity of the positive multigraded Hilbert scheme and the Borel fixed point theorem. Equivalently for existence of weak limits one can use compact products of Grassmannians and impose all the closed incidence conditions. The closure of the general-point ideals is irreducible. At each $(k,u)$ the product space is the image of a finite sum of tensor products of ideal pieces, so its dimension can only drop in limits. Saturating a limit gives a smoothable length-$r$ scheme. Indeed on the ordinary projective Hilbert scheme of the product with the Segre polarization, take a simultaneous limit of the $r$ points. High diagonal pieces of its ideal agree with those of the multigraded limit, by ordinary Hilbert scheme regularity and the prescribed dimensions. They determine the saturated ideal sheaf. This works also after projecting to any subset of factors.

For the box dimension assertion, truncate by adding the powers of the three variable ideals of exponents $s,t,u\ge2$. The general-point family has dimension $3r(d-1)$ even after this truncation when $r\le d^2$. The retained pieces recover the saturated ideal. To see this, saturate the ideal generated by the retained pieces. Its quotient Hilbert function equals $r$ at the three mixed quadratic degrees and at $(111)$ by containment in the point ideal. Saturated quotient Hilbert functions are nondecreasing along each axis (use a general nonzerodivisor of that degree). An equality in one step persists in that direction, by taking the quotient by that linear form and multiplying. First extend $(110),(111)$ along the third axis, then sandwich $(10c)$ for $c\ge1$ between $(101)$ and $(11c)$ and extend along the second axis. Repeat with $(0bc)$ along the first. The saturated scheme has length $r$ and contains the $r$ points, so is equal to them. The image closure of that family through the truncation therefore has the stated dimension everywhere. This recovers the setting of [Mańdziuk, Proposition 3.3](https://arxiv.org/pdf/2609.12121). A connected solvable stabilizer can fix a point of any nonempty projective invariant closed locus of witnesses. In particular this works on the true component.

## 2. A common upper construction

Set $q=r^{1/3}$, $a=\lceil q\rceil+2$, $b=\lceil\sqrt r\rceil+3$, and take a nested coordinate subspace of each factor of dimensions $1,a,b,d$, with first basis vector indexed by 0. Denote the $a$ and $b$ spaces in a given factor by $U,V$, respectively. We work for $q$ sufficiently large. It suffices that
$$
 r\le Ld,\qquad r-d\ge a^2+2(b-a)+\lceil 10L\rceil. \tag{1}
$$
This holds on the upper interval of the theorem, with a large absolute $K$. Indeed the right side is at most $r^{2/3}+2\sqrt r+6r^{1/3}+O_L(1)$, the difference $r-r^{2/3}-2\sqrt r-6r^{1/3}$ is eventually increasing, and expansion at the left endpoint gives (1), for example with $K=50$ or larger.

**High degrees.** In $p=a-1$ affine coordinates $z$ take a downward closed set $D$ of exactly $r$ monomials containing all degrees at most 3 and contained in degrees at most 4. Such a set exists since $\binom{p+3}{3}<r<\binom{p+4}{4}$ eventually. Let $J_D$ be the ideal of the other monomials. Put this length-$r$ scheme $Z$ diagonally in the three copies of $U$, using the affine chart $(1,z,0)$ in each. Let $F_u$ be the dual evaluation space of this scheme in degree $u$. Its dimension is the number of monomials of $D$ of degree at most $|u|$, since every monomial of that degree range splits across the groups with the indicated capacities. Set $E_u=F_u$ for $|u|\ge4$.

For clarity, $Z$ is smoothable. Replace $z^\alpha$ by the product over coordinates $i$ and $0\le j<\alpha_i$ of $(z_i-jt)$ for all nonstandard monomials. These polynomials vanish at $t\beta$ for $\beta\in D$, after identifying exponents with lattice points. The standard monomials span the quotient over $\mathbb C[t]$ by reduction of leading terms. At $t\ne0$ the $r$ distinct points force independence, hence there is no polynomial relation on the standard monomials over $\mathbb C[t]$. This is a free family with the required special fiber. Projections retain the same diagonal copy. In fact one can replace $Z$ by general distinct points in the small diagonal for the weak construction alone. We use the monomial specialization for the simultaneous power comparison.

**Quadratic budgets.** In every mixed pair, e.g. $AB$, reserve the subspace
$$
 P_{AB}=U_A\otimes U_B + V_A\otimes b_0 + a_0\otimes V_B
$$
of dimension $a^2+2(b-a)$, together with the $AB$ slice space of $T$ of dimension at most $d$. In each pure quadratic degree reserve $\mathrm{Sym}^2 V$, of dimension $\binom{b+1}2<r$. Extend each reservation arbitrarily to dimension $r$. At degrees 0 and 1 use the entire ambient space.

**Cubics.** For each degree take the span of all coordinate monomials whose degree-two divisors are in the reserved coordinate spaces, ignoring the extra slices. In $(111)$ this contains the cube of dimension $a^3$. In $(210)$ it contains
$$
 (\mathrm{Sym}^2 U_A\otimes U_B)+(\mathrm{Sym}^2 V_A\otimes b_0)
$$
of dimension $(a-1)\binom{a+1}2+\binom{b+1}2$. In $(300)$ it contains $\mathrm{Sym}^3 V_A$. Take just these displayed spaces or the cube as the available spaces $W_u$. Each has dimension at least $r+q^2$ for large $q$ by the choices of $a,b$. Each contains $F_u$ of dimension $\binom{p+3}3<r-1$. Choose an $r$-plane in $W_u$ containing $F_u$, except at $(111)$ where we require $F_u$ and $T$ and use $W_u+\langle T\rangle$. These choices give all the required contractions, including those from degree 4. Orthogonal complements define the desired weak ideal $I$. Its sheaf is that of $Z$ because the ideals agree in all high degrees. The same proof applies to projections.

**Dimensions.** Keeping all the other spaces fixed, each mixed quadratic piece varies freely in a Grassmannian containing its reserved space plus the slices. Already one such choice has dimension at least $\lceil10L\rceil(d^2-r)>3r(d-1)$ by (1). This family survives every indicated box truncation and embeds as a Grassmannian by the selected projection. Thus local and tangent dimensions suffice. This argument even keeps the original apolarity constraint for these variations.

## 3. Comparison with every ordinary power of the generic point ideal

The issue is that an ordinary ideal power can have a larger quotient than the ideal of the corresponding fat points. The following comparison uses ordinary powers on both sides. All constants implicit in this section may depend on $L$ but are uniform in $k$ and $u$.

Write $m=|u|$. There is nothing to show for $k=1$ or $m<2k$, since neither ideal has linear forms. For active factors only, define
$$
 N_l(j,v)=\#\{\text{monomials in }l\text{ affine variables per factor of multidegree }\le v
             \text{ and total degree }<j\}.
$$
We compare the dimensions by subdividing the variables. All degree caps are componentwise. The central observation is that the large-degree pieces of the construction are supported on a scheme having many more independent higher derivatives than a general set of points.

### 3.1 An upper bound for generic ordinary powers

Partition the $d$ coordinates into blocks of sizes $B$ between a fixed sufficiently large $B_0=B_0(L)$ and $2B_0$. Use identical blocks in the three factors. Assign to each block $r_B$ points with
$$
 B\le r_B\le\lfloor(B+1)^2/4\rfloor,\qquad \sum r_B=r.
$$
The index $B$ in a sum denotes an individual block even for repeated sizes. Such allocations are possible by taking $B_0$ large enough, since each capacity is at least $LB$. A block is the vector space in coordinates $x_1,\ldots,x_e,y_1,\ldots,y_f$ with
$\sum x_i=\sum y_j=z$, $e+f=B+1$, $|e-f|\le1$. Use $r_B$ vectors $(e_i,e_j)$ corresponding to edges of a connected bipartite graph on these two vertex sets, starting with a spanning tree. Use the same vector in every active factor.

The vectors span the block, since a linear functional vanishing on them has coefficients opposite and constant on the two sides by connectivity. Their one-factor ideal is generated by quadrics. Kill $x_i x_{i'}$ and $y_j y_{j'}$ for distinct indices on each side, and $x_i y_j$ for missing edges. Then $x_i^2=zx_i$ and $y_j^2=zy_j$. In degree $h\ge2$ the remaining forms are spanned by $z^{h-2}x_i y_j$ for edges, which evaluate independently. For the multigraded ideal inside the block, add swaps of two coordinate labels between any two factors and all colored versions of the quadrics. Modulo swaps the space in any given multidegree identifies with the one-factor space of that total degree by forgetting colors, as all assignments of colors are related by swaps. All quadratic relations times monomials lift to these degrees. Call this ideal $J_B$. It is generated by quadrics. For the full configuration add all products of variables from distinct blocks. Indeed surviving positive-degree pieces split by block. The resulting point ideal $J$ has $H_J=h_r$, and the special configuration therefore gives $H_{G^k}(u)\le H_{J^k}(u)$ by specialization of the product maps. Only finitely many pieces are needed for any one inequality.

Here is a useful uniform estimate for $l\ge1$ and any $v$:
$$
 H_{J_B^l}(v)\le C_L\,r_B N_{B-1}(l,v),\qquad
 H_{J_B}(v)\le r_B. \tag{2}
$$
Indeed, in each factor choose $z$ and all but one coordinate of each side as independent variables. For each of the $B-1$ remaining variables $w$ the monic relation $(w^2-zw)^l$ belongs to the power. The quotient in that group is bounded by the number of affine monomials of degree at most $v_i$ with each exponent below $2l$. Across at most three groups, divide each exponent by $6B$ and round down. The resulting exponents have sum $<l$ and respect all caps, with at most $(6B)^{3(B-1)}$ preimages. This proves (2). The bound for $l=1$ also follows from evaluation.

For $m\ge2k$, a monomial is already in $J^k$ if it admits $k$ disjoint pairs from distinct blocks. Such pairs exist unless a unique dominant block has fewer than $k$ variables outside it, counted with multiplicity. Indeed if the largest count is at most $m-k$, one can choose $2k$ labels with counts at most $k$ each (truncate each count to $k$ and discard excess), sort them by block and pair positions $i,i+k$. For a dominant block and a fixed outside monomial of degree $t<k$, the quotient contribution is at most
$$
 H_{J_B^{k-t}}(u-\deg_{\rm multi}(\text{outside monomial})).
$$
In fact the inside products of $k-t$ quadrics have at least $m-t-2(k-t)\ge t$ free linear factors left which can be paired with the outside factors. This proves the bound for the span in the quotient, whether or not further relations identify such spans.

For each dominant block split its outside variables in each group into $d-a$ external and $a-B$ other coordinates. For a fixed external monomial $M$ put
$$
 h=\deg M<k,\quad j=k-h,\quad v=u-\deg_{\rm multi}M.
$$
Only monomials respecting the caps are counted. Summing (2) over the other outside variables gives, for this $M$, at most $C_L r_B N_{a-1}(j,v)$. Indeed each monomial counted has a unique split into $a-B$ and $B-1$ variables per factor. If $j=1$ use the sharper $r_B$. Summing over blocks gives
$$
 H_{G^k}(u)
 \le \sum_{M:\ h<k}
 \begin{cases}
 r & j=1,\\
 C_L r N_{a-1}(j,v)& j\ge2 .
 \end{cases} \tag{3}
$$
The external variables may be named anew for each block. Only their number matters.

### 3.2 A matching lower bound from the diagonal scheme

Suppose $m\ge2k$ and $(k,m)\ne(2,4)$. On the affine chart at the support of $Z$ there are $d-a$ external variables in each active group, and $p=a-1$ internal coordinates $z_i$ per group. Choose one group $l$ and write $z=z_l$, $y_i=z_i-z$ for $i\ne l$. The affine ideal of $Z$ is generated by the external variables, the $y_i$, and $J_D(z)$. Every element of $I^k$ dehomogenizes into its $k$-th power. In the quotient by this affine power different external monomials $M$ contribute independently. For such an $M$, the remaining polynomials have caps $v$ and satisfy
$$
 |v|=m-h\ge k+j\ge2j.
$$
We must lower bound the dimension of their **image**, since the change of variables does not preserve individual caps. The remaining quotient is by $(y_i,J_D(z))^j$ with all $i\ne l$. All monomials with $y$-degree $t<j$ and $z$-degree $<4(j-t)$ survive independently. At $j=1$ the image has dimension $r$, since $|v|\ge4$ (the one exception was excluded) and setting the groups equal realizes every standard monomial.

For $2\le j<100$, $|v|\ge j+3$ under these assumptions. Setting the $y_i$ to zero gives at least $\binom{p+j+3}{j+3}$ independent classes, since $j+3<4j$. This dominates $C_L r N_p(j,v)$ for large $p$, as the latter is $O_L(p^{j+2})$ uniformly in this finite range.

For $j\ge100$, take $l$ with maximal cap $U=v_l\ge 2j/3$. For fixed other-group monomial $y^\alpha$ with $t=|\alpha|<j$ and $\deg_i\alpha\le v_i$, put $w=j-1-t$ and $D'= \min(U,4w+3)$. We obtain at least $\binom{p+D'}{D'}$ independent classes for this $\alpha$, **simultaneously** over all such indices. Use the original polynomials
$$
 \prod_{i\ne l} z_i^{\alpha_i}\,z_l^\beta,\qquad |\beta|\le D'.
$$
Their highest $y$-degree terms are precisely the distinct surviving monomials $y^\alpha z^\beta$. The quotient is monomial in $y,z$, so triangular independence holds.

In $N_p(j,v)$ restrict first to exponent totals in group $l$ at most $9U/10$. This keeps at least one third of the count. To prove this, if that total is $x>9U/10$, the sum of all other totals is less than $0.6U$, since $j\le1.5U$. The other caps have combined slack at least $2j-U-(j-1-x)>0.8U$ since $j>x$. Some other group has slack at least $0.4U$. Move $\lfloor U/5\rfloor$ units to one such group by a deterministic choice. This produces a retained tuple, with at most two original tuples mapping to it. Its weight (product of the counts $\binom{p+n-1}{n}$ at the individual totals $n$) does not decrease. Indeed the moved amount is smaller than the difference of the two totals and the consecutive ratios $(p+n)/(n+1)$ are nonincreasing. If there is only one group the discarded case cannot occur.

For a fixed $\alpha$ in this retained count the allowed last degree is $b'=\min(\lfloor9U/10\rfloor,w)$. The gap $D'-b'$ is at least four and at least $D'/10$ **except when $w=0$**, in which case $D'=3$ and $b'=0$. In the former case the ratio
$$
 \frac{\binom{p+D'}{D'}}{\binom{p+b'}{b'}}
 =\prod_{i=b'+1}^{D'}(1+p/i)
 \ge \binom{D'-b'}4(p/D')^4
 \ge c_0 p^4
$$
for an absolute $c_0>0$. In the exceptional case the exact $z$ standards through degree 4 give $r$ at $y$-degree $j-1$. To handle this boundary without losing constants in (3), we sharpen the comparison next.

In fact simply discard the $w=0$ terms from the retained count. At least one third of the retained weight remains. Each discarded tuple has total $j-1$ outside $l$ and zero in $l$. Move one unit from a nonzero other total $n$ to $l$. This multiplies the weight by $pn/(p+n-1)\ge1$, keeps all caps and has multiplicity at most two on tuples. Thus the triangular image has dimension at least $(c_0/9)p^4 N_p(j,v)$. This dominates (3) since $r=O(p^3)$. All estimates are uniform even when $k$ grows without bound.

### 3.3 The square in total degree four

Let $g$ denote the number of active factors. Counting directly with the dominant blocks gives
$$
 H_{G^2}(u)\le gr d+O_L(r).
$$
Indeed one outside variable contributes at most $r_B$ per choice, and no outside variable gives a bounded contribution per block in degree four. For each active group choose one coordinate outside its $b$-space and multiply it, in the dual monomial notation, by every monomial of $W_{u-e_i}$ in Section 2. Such a monomial annihilates $I^2$. Every split into two quadratic divisors leaves one divisor wholly in the cubic monomial and hence reserved. Distinct choices give different monomials, since there is just one outside variable. This gives
$$
 H_{I^2}(u)\ge g(d-b)(r+q^2)>gr d+O_L(r)
$$
in the sense that the difference from $grd$ divided by $r$ tends to positive infinity. Here $d\ge r/L$ and $b=O(\sqrt r)$. This completes the ordinary-power comparison.

### 3.4 Symmetries and limits

The locus satisfying the power bounds is closed by the rank argument in Section 1. Local dimension at least a given value is closed on these finite type Hilbert schemes, and truncation is a morphism by restriction of graded pieces. Smoothability of the saturated scheme and of the projected schemes is retained in orbit limits. For each projection take simultaneous limits with the corresponding ordinary length-$r$ schemes in the projective Hilbert scheme. All high diagonal pieces agree, by the same argument as in Section 1. Thus the orbit closure of this one witness under the specified connected solvable subgroup still satisfies all the tests and apolarity. The Borel fixed point theorem gives a fixed witness satisfying them together. Infinite intersections of closed conditions cause no problem.

## 4. A matching obstruction for general tensors

We prove the lower half independently. We may assume $r=d+s$ with $0\le s\le 2d^{2/3}$, since a general tensor is concise and we only need the lower interval. Use a single general $T$ for the finitely many $s$ for each $d$. In each pair let $U_{AB}$ now denote a mixed quadratic witness space of dimension $d+s$ containing $T(C^*)$. The notation in Sections 4 and 5 is independent of Section 2. Assume the three spaces give at least $r$ dimensions at $(111)$ and at each permutation of $(210)$ under the mixed quadratic constraints alone. For instance the latter space is
$$
 (\mathrm{Sym}^2 A\otimes B)\cap (A\otimes U_{AB}).
$$
At $(111)$ intersect all three corresponding spaces. Choose $r$-planes in them, including $T$ at $(111)$.

### 4.1 Generic rigidity on large subspaces

Write $T(x,y,-)$ for evaluation on covectors in two distinct factors. The following three properties hold simultaneously for every ordering, for large $d$.

1. Every nonzero covector in one factor gives a matrix of rank greater than $3s+6$. For a fixed covector evaluation is surjective, and matrices of rank at most $3s+6$ have codimension $(d-3s-6)^2>d-1$ by the choice of image and matrix in that image. Taking the incidence with a projective covector proves the assertion.
2. If $X_1\subset A^*,Y_1\subset B^*$ each have codimension at most $s$, and linear maps $F:X_1\to A^*$, $G:Y_1\to B^*$ satisfy
$$
 T(Fx,y,-)=T(x,Gy,-)\quad(x\in X_1,\ y\in Y_1),
$$
then they are restrictions of a common scalar.
3. If $X_1\subset A^*$ has codimension at most $s$ and $F:X_1\to B^*$ satisfies
$$
 T(x,Fx',-)=T(x',Fx,-)\quad(x,x'\in X_1),
$$
then $F=0$.

For property 2, four vectors $x_i$ with the eight $x_i,Fx_i$ independent would give $4(d-s)d$ independent scalar conditions or more on $T$ for fixed data. The values in the four $Fx_i$ rows on $Y_1$ are freely specifiable independently of the $x_i$ rows. The data have dimension at most $2sd+2d^2+4d$ from the Grassmannians, maps and chosen vectors, strictly smaller for large $d$. Projection of this incidence has closure of dimension less than $d^3$. Thus a maximal such collection has at most three pairs. Let $W$ be their span, of dimension at most six. For every $x$ outside $W$ in $X_1$, $Fx$ modulo $W$ is a multiple of $x$ modulo $W$. Two independent quotient directions and their sum force the same scalar $\lambda$ for all such $x$, and adding elements of $X_1\cap W$ shows $(F-\lambda)X_1\subset W$. On a subspace of codimension at most $s+6$ in $A^*$ the difference vanishes. The displayed equality and property 1 force $G=\lambda$ on $Y_1$, then $F=\lambda$ on $X_1$.

For property 3, if $F$ has rank at least four, choose four $x_i$ with independent $Fx_i$ and take $x'$ over a basis of a complement of their span in $X_1$. The conditions $T(x',Fx_i,-)=T(x_i,Fx',-)$ have at least $4(d-s-4)d$ independent entries, by separating the first-factor rows. This exceeds $sd+d^2+4d$, an upper bound on the parameter count. No choice of a moving complement is needed as the stated codimension holds for each fixed datum. If the rank is at most three, the kernel has codimension at most $s+3$ in $A^*$ and property 1 forces $F=0$. These arguments use dimensions of algebraic incidences, so they give Zariski open conditions.

### 4.2 Remove the slice spaces, with a controlled loss

For any tensor $P$ in the chosen $(111)$ plane, on the kernel $X_1$ of its map $A^*\to U_{BC}/T(A^*)$ its contractions are $T(Fx,-,-)$ for a linear $F$. Likewise on $B^*$ one gets $Y_1$ and $G$. Both kernels have codimension at most $s$. Property 2 gives a scalar $\lambda(P)$, so $P-\lambda(P)T$ has its $A$ and $B$ flattening ranks at most $s$. The scalar is unique and linear. For additivity the difference of the two proposed scalar choices times $T$ would have flattening rank at most $3s<d$, and homogeneity is immediate. Thus we get a $(r-1)$-plane of residues. Every one-factor contraction of any residue is a matrix of rank at most $s$, since at least one of the $A,B$ supports remains. Here support is the image in that factor of the corresponding transpose flattening.

For $P$ in $(210)$, take the kernel of $A^*\to U_{AB}/T(C^*)$ by contraction. On that kernel the contractions equal $T(-,-,Fx)$ with $F:X_1\to C^*$. Symmetry gives property 3 after ordering the factors appropriately, so $F=0$. The $A$ support has dimension at most $s$, and by symmetry both copies of $A$ lie in this support. Consequently every contraction to the mixed pair has matrix rank at most $s$. The same holds for all six orientations.

A pointwise rank bound on slices does not on its own bound the rank of their arbitrary sums. We use a kernel argument. For a given cubic plane $D_0$ just obtained and one of its contractions to $U_{AB}$, write $M_x:D_0\to U_{AB}$ for contraction by $x$. Every element of $\operatorname{im} M_x$ has matrix rank at most $s$. This image has dimension at most $s$ because it misses $T(C^*)$ by property 1. Fix $x$ of maximal map rank. Then
$$
 M_y(\ker M_x)\subseteq\operatorname{im} M_x\qquad\text{for all }y.
$$
Indeed in bases putting $M_x$ into identity plus zero blocks, the $(\operatorname{rank} M_x+1)$-minors of $M_x+t M_y$ vanish identically, forcing the lower right block of $M_y$ to vanish by their linear terms. This includes rank zero.

Use one such kernel per mixed contraction type. At $(111)$ intersect the three kernels, retaining at least $r-1-3s$ dimensions. At each $(210)$ retain at least $r-s$ dimensions by one kernel. For each pair $AB$ let $P_{AB}$ be the sum of the three fixed images from the residue space and the two orientations on $AB$. Every matrix in this sum has rank at most $3s$, so the sum still misses $T(C^*)$ and
$$
 \dim P_{AB}\le s. \tag{4}
$$
All the mixed contractions of the retained spaces land in these same three small spaces.

### 4.3 A tripartite graph

Use lexicographic leading monomials, with one common variable order, in the symmetric tensor model. Each space has exactly its dimension in distinct leading monomials by elimination. A nonzero derivative of a leading monomial is the leading monomial of the corresponding derivative up to coefficient, since exponent subtraction in the same variable preserves order and distinctness. We only differentiate in variables dividing that leading term.

The three sets of leading monomials of $P_{AB},P_{AC},P_{BC}$ form a simple tripartite graph with at most $s$ edges per pair. Its triangle count $\tau$ and each of its six lists of directed degrees $x_i$ (degrees from one part into another) obey
$$
 \tau\ge r-1-3s,\qquad
 \sum_i\binom{x_i+1}{2}\ge r-s. \tag{5}
$$
Indeed each retained $(111)$ monomial requires all three edges. A $(210)$ monomial chooses an unordered pair with repetition among the neighbors of the singleton variable. This explains why all six cubic tests matter.

## 5. The graph estimate and the coefficient two

Let $q=r^{1/3}$ again. We show (4) and (5) imply
$$
 s\ge q^2+2q^{3/2}-O(q). \tag{6}
$$
We can assume $s\le q^2+3q^{3/2}$, else we are done. Thus $\tau\ge q^3-O(q^2)$ and $\sum x_i^2\ge 2q^3-O(q^2)$ for each directed list.

For any tripartite graph with three positive pair sizes $e_i$, use $Q_i=\sqrt{e_i}$ at the part opposite pair $i$. At one vertex of that part of degrees $x,y$, the triangle count there is at most $\min(xy,Q_i^2)$. Put
$$
 \delta(x,y;Q)=(x+y)/2-\min(xy,Q^2)/Q\ge0.
$$
Let $\Delta$ be the sum of these defects over all vertices and $E=\sum e_i$. Summing at the three parts gives
$$
 3\tau\le\sum_i \sqrt{e_i}(E-e_i)/2-(\min_i Q_i)\Delta
 \le 3(E/3)^{3/2}-(\min_i Q_i)\Delta . \tag{7}
$$
The last inequality follows from $\sum e_i^{3/2}\ge (E/3)\sum\sqrt{e_i}$ by summing pairwise differences and $\sum\sqrt{e_i}\le3\sqrt{E/3}$. Applied separately at each part the vertex bound also gives $\tau\le\sqrt{e_i}\max_j e_j$.

In the original graph $Q_i=q+O(q^{1/2})$ and the total defect is $O(q^{3/2})$. Fix a large absolute constant $M$, say $100$. Delete each vertex having some directed degree above $Mq$. Let $H$ count the deleted vertices. Since $\delta\ge (x+y)/2-Q_i$, the deleted degrees sum to $O(q^{3/2})$, and $H=O(q^{1/2})$. The remaining graph has triangle count $\tau_0\ge q^3-O(q^2)-Hs$ because each vertex accounts for at most $s$ triangles. Its pair square roots are still $q+O(q^{1/2})$ by the separate bound. Write $\Delta_0,E_0$ for its defect and total pair size. By (7),
$$
 E_0\ge 3q^2+c\Delta_0-12qH-O(q) \tag{8}
$$
for some absolute $c>0$. Indeed $3(E_0/3)^{3/2}\ge3q^3-3Hs-O(q^2)+(q/2)\Delta_0$ and the derivative of $3(E/3)^{3/2}$ is between $q$ and $2q$ between $E_0$ and $3q^2$ for large $q$. Use the larger derivative on positive increments and the smaller on negative ones, with $s\le2q^2$.

For one directed list write $x_i^0$ for the remaining degrees on undeleted vertices. Then
$$
 \sum (x_i^0)^2\le q^3+O(q^{5/2})+O(q^2\sqrt{\Delta_0}). \tag{9}
$$
To see this, for $0\le x\le Mq$ and $Q=q+O(q^{1/2})$, uniformly in $y\ge0$,
$$
 x(x-Q)^2\le C_M q^2\delta(x,y;Q).
$$
At fixed $x>0$ the minimum defect over $y$ is $\min(x/2,(x-Q)^2/(2x))$ by the two linear pieces. This proves the inequality, also trivial at zero. Sum and apply Cauchy-Schwarz to $\sum x_i^0(x_i^0-Q)$ with $\sum x_i^0\le s$. This gives (9). Restoring edges from undeleted vertices to deleted vertices adds $O(q^{5/2})$ to that second moment, since both degrees at an undeleted endpoint are bounded by $Mq$ and $O(q^{3/2})$ edges were lost.

Let $D_x=\sum_i(x_i-Mq)_+$ on the original list. The contribution at deleted vertices to the original second moment is at most $D_x^2+O(q^{5/2})$ because $x^2\le(x-Mq)_+^2+2Mqx$ and the deleted degrees sum to $O(q^{3/2})$. By (5) and (9),
$$
 D_x\ge q^{3/2}-O(q)-O(q^{1/2}\sqrt{\Delta_0}).
$$
This follows by bounding the shortfall of $D_x^2$ from $q^3$ and dividing by $q^{3/2}+D_x$ when necessary. Summing over six lists, the deleted edges number at least $\sum_x D_x+MqH-O(q)$, since each deleted vertex has at least one large direction and at most $H^2=O(q)$ edges could be counted twice. Combining with (8),
$$
 3s\ge 3q^2+6q^{3/2}+(M-12)qH+c\Delta_0-O(q^{1/2}\sqrt{\Delta_0})-O(q).
$$
Completing the square absorbs the defect error for a cost $O(q)$. This proves (6). Since $r=d+O(d^{2/3})$, replacing $q^2$ by $d^{2/3}$ and $q^{3/2}$ by $\sqrt d$ changes the expression by $O(d^{1/3})$. This completes the theorem.


## 6. One-factor substitution followed by weak border apolarity

A direct balanced barrier leaves a natural loophole. In Lovitz's construction the terminal tests run on rectangular restrictions. The following separate result closes this loophole for **plain weak** border apolarity. The ordinary-power assertion of Section 3 is only for the balanced theorem.

**Proposition.** For all sufficiently large $d$ and every $1\le h\le d$, every tensor of format $h\times d\times d$ passes weak border apolarity at
$$
 r=\lceil 5d/3\rceil+10.
$$
Hence a reduction that eliminates $d-h$ slices in one factor by border substitution and uses only weak apolarity on the resulting format can certify at most $8d/3+O(1)$. This also covers a succession of substitutions in the same factor with that total cost. The proposition concerns the terminal test on the remaining tensor alone, with no side constraints carried from the degeneration.

**Proof for at most three slices.** We include the classical upper bound argument to avoid depending on a generic-rank classification. Pad the first dimension to three and $d$ to the next even integer $2n$. Group each large factor into $n$ blocks of dimension two. Place three pure tensors with general local vectors in each corresponding diagonal block, with their three first-factor vectors general in dimension three. The differential of the sum map spans the entire space for general choices. On a diagonal block take first vectors $e_i$, $i=0,1,2$, and the other vectors $v_i=(1,i)$ in both factors. In slice $i$ an annihilating bilinear form must vanish on the row and column of $v_i$, hence is a multiple of the product of two linear forms annihilating $v_i$. Evaluation at the other two points by variation in the first factor kills this multiple. In an off-diagonal block the variations from its two endpoint blocks span the sum
$$
 \langle e_i\otimes v_i\rangle\otimes\mathbb C^2
 +\sum_{j=0}^2\langle e_j+e_{j+1}\rangle\otimes\mathbb C^2\otimes v_j
$$
for a suitable specialization, with indices modulo three. In the annihilator of the first space the rows have form $\ell_i\otimes w_i$, where $\ell_i$ annihilates $v_i$. The second space imposes $w_j(v_j)=w_{j+1}(v_j)=0$ since $\ell_j,\ell_{j+1}$ are independent. Thus all $w_i$ vanish. These specializations establish nonempty open conditions for each block, hence simultaneous general choices work by irreducibility. Variations in distinct target blocks are independent. The surjective derivative proves density, giving border rank at most $3n$ by closure and then restriction. This is less than $r$ for large $d$.

**Larger first factors.** Write $q=r^{1/3}$ and first suppose $h\ge q/10$. Inside all three factors use subspaces of width $u=\lfloor q/11\rfloor$. Use $r$ general points in this small product, and denote their evaluation spaces by $F$. They have rank $r$ in every total degree at least four, since even $\binom{u+3}4\ge r$ eventually. At $(111)$ the rank is below $r$. Enlarge the coordinate widths to $\min(h,\lceil1000q\rceil),\lceil1000q\rceil,\lceil1000q\rceil$. Use full enlarged mixed quadratic spaces plus slices, and full enlarged pure quadratic spaces, extending up to the required Hilbert function. This fits because each reservation without slices is $O(q^2)$ and the slice cost is at most $d$. In each cubic degree the enlarged space has dimension at least $\min(r,\dim S_v)$, since each mixed cubic uses at least one large factor of width at least $1000q$, and the only possibly small pure cubic is in the first factor when its entire width is used. Extend $F$ at each cubic degree in these spaces, allowing and requiring $T$ at $(111)$ as in Section 2. Higher degrees use $F$. All shadow conditions hold. Here and below general-point ranks in each embedding follow by independent evaluation, since the images span their ambient spaces.

**Small first factors.** Suppose $4\le h<q/10$. Put
$$
 u=\left\lfloor\sqrt{(r-1)/h}\right\rfloor,\qquad
 v=\max\left(2u,\left\lceil r/\binom{h+1}2\right\rceil\right).
$$
Use $r$ general points in widths $(h,u,u)$ with spaces $F$. We have $hu^2\le r-1$ and $hu^2/r\to1$ uniformly. Every degree with three positive entries and total at least four has rank $r$ there. Indeed the dimension at $(211)$ is $\binom{h+1}2u^2$, and the other two dimensions are $hu\binom{u+1}2$. Pure degrees of total at least three in either large group and mixed $BC$ degrees of total at least three already have rank $r$, since $u\ge(\sqrt{10}-o(1))q$. Use these spaces unchanged. Use $F$ also at pure $A$ degrees, giving the required minima.

For $AB$ let the $B$ vectors move generically into a $v$-space containing the $u$-space, with the original configuration as their limit. In every mixed degree of total at least three take the limiting evaluation spaces of this moving pair. Their dimensions are $r$, since
$\binom{h+1}2 v\ge r$ and $h\binom{v+1}2\ge r$. Take the corresponding limit also at the pure $B$ quadratic degree, extending there if its dimension is below $r$. This fits the already chosen pure $B$ cubics and above since those spaces had full rank at the special configuration. Do the same independently for $AC$ and pure $C$. The limits contain the original $F$ in all corresponding degrees. They commute with the required contraction inclusions by closedness. For instance one can take straight lines to general vectors and use leading nonzero Plücker coordinates for the limits. The ranks at the two mixed cubic degrees guarantee full rank in all their multiples, and the original $A$ vectors can be chosen general for both moves.

At $AB$ and $AC$ reserve the entire width $h$ by $v$ rectangle, and at $BC$ the $(u+1)$ by $(u+1)$ rectangle. Add the respective slices and extend to dimension $r$. These fit since
$$
 hv\le\max(2\sqrt{hr},\,2r/(h+1)+h)\le r-d,\qquad (u+1)^2+h\le r.
$$
For the first inequality on the budget, $2\sqrt{hr}=O(q^2)$, the case $h=4$ uses the additive ten in $r$, and $h\ge5$ leaves a linear margin. At $(111)$ extend $F$ together with $T$ to dimension $r$ in the triple space of widths $(h,u+1,u+1)$ plus the line of $T$. This works since $h(u+1)^2\ge r$ and $u+1\le v$. The higher three-factor degrees still use the original points. All the remaining degrees 0 and 1 are full. This proves the proposition. Fixed ideals are possible by the same orbit-closure argument.

In particular replacing the terminal Koszul step in a one-factor substitution argument by an unrestricted search for a weak apolar ideal cannot reach the known leading constant. The conclusion does not apply to full component membership or to a search over joint flags with extra compatibility conditions.

## 7. A finite separation with a degeneration-safe check

Here is a concrete witness at $d=19,r=35$. Use the construction of Section 2 with $a=4,b=7$, **omitting the mixed stars**, so the mixed coordinate reservations are just the $4$ by $4$ rectangles. Use all monomials of degree at most four in three affine variables, of which there are 35. Mixed quadratic dimensions fit by $16+19=35$, pure dimensions by $28\le35$. Cubic capacities are 64, 40 and 84 for $(111),(210),(300)$ respectively, and the diagonal scheme uses 20 dimensions there. Thus every tensor passes the weak test at 35. The degree-four square thresholds of the fat-point type also hold. The following entries are counts of monomials that annihilate every product of two ideal quadrics, by checking all three pairings of four labeled slots.

| Degree up to permutation | Lower bound on $H_{I^2}$ | Fat-point target |
| --- | ---: | ---: |
| 400 | 1218 | 665 |
| 310 | 2076 | 1295 |
| 220 | 1300 | 1295 |
| 211 | 2320 | 1925 |

The counts use just the pure and mixed coordinate reservations. The finite claim here is restricted to weak apolarity and those square thresholds. The simultaneous ordinary-power comparison of Section 3 is asymptotic.

Take the separate sharpness tensor $S_d$ of [Lovitz, Section 5](https://arxiv.org/pdf/2610.08504), with $d=2p+1$. Its $i$th slice sends a polynomial $f$ of degree below $d$ to
$$
 f(i)(1,i,\ldots,i^p)\ \oplus\ f'(i)(1,i,\ldots,i^{p-1}),\qquad 1\le i\le d .
$$
For completeness the following is the structured certificate from that paper. Wedge the $A$ index into $\Lambda^p A$ while applying the slices. The resulting square Koszul matrix has size $d\binom dp$. Write a kernel vector as polynomials $f_I$ indexed by $p$-subsets. At a $(p+1)$-subset $J$ the alternating sum of the corresponding slice outputs vanishes. The first Vandermonde block gives $f_{J-i}(i)=0$ for all $i\in J$. The second block has a one-dimensional nullspace given by its signed maximal minors. Thus $f'_{J-i}(i)=\alpha_J\Delta_{J-i}$ for all $i$ in $J$, where $\Delta$ is the product of ordered Vandermonde differences on an increasing set.

Put $S=I^c$ and $P_S(t)=\prod_{i\in S}(t-i)$. Then $f_I=P_S g$ for $\deg g<p$. Interpolation in $S$ gives $\sum g(i)/P_S'(i)=0$ by the leading coefficient, equivalently $\sum_{i\in S}\Delta_{S-i}^2 f'_I(i)=0$. Hence $c_J=\alpha_J\Delta_{J^c}^2$ satisfies $\sum_{J\supset I}c_J=0$. Summing over $I$ containing any fixed subset of size at most $p$ gives the same vanishing over $J$ containing that subset, after division by the nonzero multiplicity. Inclusion-exclusion over subsets of $K^c$ for $|K|=p+1$ isolates $c_K=0$. Each $f_I$ now has $p+1$ double roots and vanishes. This proves invertibility over $\mathbb C$.

At 19 the matrix rank is 1,755,182. Wedge by one nonzero vector has rank $\binom{18}9=48,620$, the pure-tensor cost. Rank at most $36\cdot48,620$ is Zariski closed by minors. Thus **every** degeneration of 36 terms is excluded, giving $\underline R(S_{19})\ge37$. This known lower bound is used solely to expose a spurious witness. The same issue is much larger asymptotically by Section 1.

## 8. Prior work and scope of the attempted record

Literature cut-off used here is 29 December 2026. I used the polynomial-time integer convention of Lovitz and Landsberg and Michałek, requiring deterministic output of all entries in binary in time polynomial in $d$. Allowing an unspecified generic tensor, algebraically independent constants or exponential bit lengths would change the comparison.

* The strongest leading constant located is 3 approached from below. [Landsberg and Michałek, Theory of Computing 2025, Theorem 1.2](https://theoryofcomputing.org/articles/v021a013/v021a013.pdf) gave $(2+\varepsilon)d$ for fixed $0<\varepsilon<1/42$ and large $d$. [Lovitz, 6 October 2026, Theorems 1.1 and 3.5](https://arxiv.org/pdf/2610.08504) proves $3d-11d^{3/4}$, by border substitution and Koszul flattenings. For a precise comparison, his intermediate (3.4) gives the stronger integer expression $3me^2-5me-2e^3+2m+e^2$ at $e=\lfloor d^{1/4}\rfloor$, $m=\lfloor d/e^2\rfloor$, $d\ge16$. Optimizing a displayed slack constant is not the target. His Section 1.2 asks for more than $3d$. I found no later result attaining a larger leading term in this model. This search does not certify publication priority or a best additive term for each $d$.
* [Efremenko, Garg, Oliveira and Wigderson, ITCS 2018](https://arxiv.org/abs/1710.09502) and [Garg, Makam, Oliveira and Wigderson, FOCS 2019](https://arxiv.org/abs/1904.04299) give earlier rank-method barriers. Lovitz's Corollary 1.3 caps the standard linear-flattening lower bound at $2d-1$. [Buczyński, Cactus barriers, Sections 1.3 to 1.5](https://arxiv.org/pdf/2602.11309) discusses $6d-4$ for the ordinary cactus filling bound, $3d-1$ for the related Grassmann cactus problem, and the applicability of cactus barriers to weak border apolarity. [Buczyńska and Buczyński, 2026](https://arxiv.org/abs/2601.19558) develop the corresponding cactus incidence theory. The present witness has an unsaturated low-degree part. Nothing here gives an upper bound on the actual cactus rank or border cactus rank of $T$ at the new threshold.
* The underlying component criterion comes from [Buczyńska and Buczyński, Duke 2021](https://arxiv.org/abs/1910.01944). [Conner, Harper and Landsberg, 2023](https://doi.org/10.1017/fmp.2023.14) use the cubic tests for small matrix multiplication and determinant tensors. [Jelisiejew, Landsberg and Pal](https://arxiv.org/abs/2205.05713) study the 111-algebra and concise minimal border rank. [Mańdziuk, September 2026](https://arxiv.org/pdf/2609.12121) separates weak apolarity from full component membership in specific examples by tangent and square tests. His Remark 7.5 explicitly warns that the ordinary square quotient can exceed the double-point quotient. This is why Section 3 compares to the generic **ordinary** powers. Searching for limitations of weak apolarity, the cubic tests, and their power and tangent extensions did not locate the threshold or the uniform comparison proved here.
* [Doležálek and Michałek, February 2026](https://arxiv.org/abs/2602.12762) obtain Kronecker-Koszul and tangency equations that can distinguish the cactus variety. [Mesawi, December 2026](https://www.alphaxiv.org/abs/2612.linear-kronecker-koszul-flattenings) bounds one-factor substitution plus arbitrary linear flattenings by $\lceil3d-2\sqrt{2d+1}\rceil$, and bounds the degree-$k$ Kronecker-Koszul test using the specified rank comparison by $r<2d(1+1/d)^2+k-1$ for certifying $>r$. His all-factor substitution upper bound of $4d-4$ leaves room. [Ganz, December 2026](https://hexagonmath.org/pdf/2612.05634v1) obtains exponential least sufficient set-defining degree in format $5\times r\times r$. This does not lower-bound the rank of a balanced explicit tensor.
* The local theorem at commits `fa7992888` and `51cc4cfff` is about absence of any nonzero secant equation through degree $\lfloor r^2/(64d)\rfloor$. At $r=3d$ this is only $\lfloor9d/64\rfloor$, already covered by the elementary minimum degree $r+1$. It does not impose a special obstruction at the linear scale, and proving a stronger lower bound on equation degree would not itself certify a high-rank point.

### What failed and what survives

I tried forcing a contradiction from the $(111)$ space and its pairwise projections on the high-rank explicit families, then imposing the repeated-index cubics, a smoothable saturated limit, large tangent dimensions and all ordinary-power Hilbert tests. Sections 2 and 3 provide simultaneous counterwitnesses to that strategy. Taking one-factor substitutions first and repeating the plain weak search is also insufficient by Section 6. The genuine missing implication is control of the limiting *small graded pieces* under a common smoothing. In the construction, $F_{111}$ comes from the diagonal scheme and a further direction for $T$ can be inserted independently. At high border rank there cannot be a compatible common smoothing producing those spaces. Ruling out an arbitrarily chosen fake witness would still leave every other candidate to exclude.

The generic lower bound in Sections 4 and 5 uses incidence dimensions. Those open conditions have not been established for a polynomial-time explicit family. Even doing that would give a barrier-scale lower bound only. I have no proof of a new explicit border rank record, no claim of a limitation on full border apolarity, and no independent proof review of this draft.

## 9. Reproduction

Run `bash replay.sh` in this directory with Python 3.10 or later. It recomputes the JSON and compares against `verified.json` byte for byte, printing `BYTE_IDENTICAL`. The standard-library checker uses integer elimination over the rationals for the finite ideal, direct Koszul matrices in dimensions 3, 5 and 7, and ordinary ideal-power computations on the five-point block example. For dimension 19 it checks the structured interpolation identities for all 92,378 subsets, the inclusion-exclusion coefficients and the rank comparison. It does not allocate the full matrix in that dimension. The ideal contractions are checked literally through total degree six, with the higher degrees justified by the diagonal evaluation formula. Other controls cover the lattice smoothing, maximal-rank pencils over the three-element field, all tripartite graphs with two vertices per part, the degree transfers, the two tangent blocks and large integer parameter choices. These finite checks are not a formalization of the asymptotic proof.

