# The endpoint for equations of three-factor secants

Research manuscript over $\mathbb C$. The new step is a strict, integer rank estimate for every prefix of almost maximal columns, combined with a simultaneous charge for the number of slots. We use the signed representations and limiting head argument of the [fixed-ratio proof](../fixed-linear-rank-secant-equation-threshold/README.md) and the two-register growth argument of the [subdense proof](../subdense-secant-equation-degree-and-linear-rank-barrier/README.md). Their needed arguments are given below, including an additional consequence of bounded block size. External review and formal verification of these results are pending.

The [cubic manuscript](../cubic-secant-equation-threshold-and-directional-budgets/README.md) shares the signed model and covers all three cubic formats. Here the smoothed maximum and the scaling argument give a separate derivation for ordinary tensors and the two-sided transfer in (18). The [quantitative argument](../quantitative-cubic-secant-endpoint/README.md) supplies a rate at the endpoint.

## 1. Statements

Let $V=A\otimes B\otimes C$ with each dimension at most $d$. A pure tensor is a product of three vectors. Let $\sigma_r$ be the Zariski closure of sums of $r$ pure tensors. Write $\alpha_r(d)$ for the least degree of a nonzero homogeneous polynomial vanishing on $\sigma_r$ in balanced dimensions $d,d,d$, allowing infinity.

For each nonzero degree $p$ form, take the least number of pure terms on whose sum it has a nonzero value. Let $W(p,d)$ be the largest such number over all those forms and dimensions. Put $W(0,d)=0$.

**Theorem 1.** For every fixed $K>0$,
$$
\limsup_{d\to\infty}\ \max_{0\le p\le Kd}\frac{W(p,d)}d
 \ \le\ \min\left(K,\frac{4K}{2K+1}\right)<2. \tag{1}
$$
In particular $\alpha_{r(d)}(d)/d\to\infty$ whenever $\liminf r(d)/d\ge2$, including $r(d)=2d$ and $2d-o(d)$. For every fixed $0<c<2$,
$$
\liminf_{d\to\infty}\frac{\alpha_{\lfloor cd\rfloor}(d)}d
 \ge \max\left(c,\frac{c}{2(2-c)}\right),\qquad
\alpha_{\lfloor cd\rfloor}(d)=\Theta_c(d). \tag{2}
$$
The second lower bound in the maximum follows by taking $K<c/(2(2-c))$ in (1). The upper bound is recalled in Section 7. The estimate (1) is exact for $0<K\le3/2$. We get a piecewise linear improvement above $3/2$ in Section 4. In particular the stronger bound is $2K/(K+1)$ for $K\ge5$, giving $\liminf\alpha_{\lfloor cd\rfloor}(d)/d\ge c/(2-c)$ for $5/3<c<2$. This limiting argument by itself gives no rate at $2d$.

There is also a finite optimization that determines a family of related limits. Write $P_a(d)$ for the largest degree of a nonzero form having degree at most $a$ on every affine line in a pure direction. Equivalently it is the last nonzero degree of
$$
\operatorname{Sym}(V)/\langle v^{a+1}:v\text{ pure}\rangle
$$
in the balanced format, by duality with directional differentiation. For an integer $a\ge1$ let $N_a$ be the largest **compression rank** (defined below) of a complex skew matrix space with the following properties.

* The coordinates are partitioned into three sets. Each generator has nonzero entries only between two different sets, with its negative transpose in the reverse block. Different generators may use different pairs. The coefficients in their linear span are unrestricted.
* Every matrix in the space has rank at most $2a$.
* It suffices to take at most $8a-2$ coordinates in total.

**Theorem 2.**
$$
 \lim_{d\to\infty} P_a(d)/d=N_a/2,\qquad
 3a\le N_a\le4a-1. \tag{3}
$$
In particular the limit is a half-integer. For $a=1,2$ it is respectively $3/2,3$, and for every $a\ge2$ it is at most $2a-1$. The optimization has a bounded number of variables for fixed $a$, since a subset of the generators forms a basis. Existence for each proposed compression rank threshold can be tested using quantifiers over the complex field, with rank conditions written as minors. This does not give a closed formula for $N_a$.

Section 8 distinguishes genuine border apolarity from restrictions on a list of necessary conditions. Its worst-case threshold is classical.

## 2. The integer loss

For a space $\mathcal L$ of maps $E\to F$, put
$$
 c(\mathcal L)=\max_{L\in\mathcal L}\operatorname{rank} L,\qquad
 n(\mathcal L)=\min_{U\subseteq E}\{\operatorname{codim}_E U+\dim\mathcal L U\},
 \quad \mathcal L U=\sum_{L\in\mathcal L}LU .
$$
Here $n$ denotes compression rank, the subspace definition of noncommutative rank. We need no division-ring or blow-up result. The definition is symmetric under transpose since it minimizes the sum of codimensions of two subspaces of $E,F^*$ on which all the bilinear forms vanish. Restriction of columns and projection of rows cannot increase it, by intersecting the source subspace and projecting its image.

Two elementary bounds will be used. For generators $T_j$ of $\mathcal L$ with
$\sum T_j T_j^*\le mI$ and $\sum T_j^* T_j\le mI$,
$$
 \sum_j\|T_j\|_F^2\le m\,n(\mathcal L),\qquad
 n(\mathcal L)\le 2c(\mathcal L)-1\quad\text{if }c(\mathcal L)>0. \tag{4}
$$
For the first, the columns on $U^\perp$ cost at most $m\operatorname{codim}U$ by the second matrix inequality. On $U$ the images lie in $\mathcal L U$, costing at most $m\dim\mathcal L U$ by the first inequality.

For the second, put a maximum-rank element in the form $\operatorname{diag}(I_r,0)$ by arbitrary changes of bases. Every other element has block form
$\left(\begin{smallmatrix}P&Q\\ R&0\end{smallmatrix}\right)$.
Indeed the lower right block vanishes by the linear term in the minors of size $r+1$ after perturbing by this element. The Schur complement of $I_r+tP$ then gives $RQ=0$ from the quadratic term. Write $\mathcal Q,\mathcal R$ for the two projected spaces. A generic element simultaneously maximizes both block ranks, so $c(\mathcal Q)+c(\mathcal R)\le r$. Moreover
$$
 n(\mathcal L)\le r+\min(n(\mathcal Q),n(\mathcal R)).
$$
For $\mathcal Q$ discard the first $r$ source dimensions before using a minimizing subspace. For $\mathcal R$ transpose. Apply induction to the block of smaller ordinary maximum rank $u\le r/2$. If $u=0$ the bound is $r$, otherwise it is at most $r+2u-1\le 2r-1$. This also starts the induction. These matrix-space bounds are background. See the [Derksen-Makam rank comparison](https://arxiv.org/abs/1606.06701) and, for context on stronger bounds, [Tomar's preprint](https://aixiv.online/pdf/2612.08221). Strictness by one suffices here.

For a **row prefix** of a skew tuple $S_j$ with $\sum S_j S_j^*\le mI$, both hypotheses of (4) hold for the row restrictions. The column bound follows by transpose and then restriction. If the prefix has $k$ rows and their total squared norm over the tuple is **strictly greater** than $(k-1)m$, it follows that
$$
 k\le n(\text{prefix space})\le2r_k-1,\qquad
 r_k=c(\text{prefix space}). \tag{5}
$$
The integer step works for rectangular restrictions, including odd $k$.

### A second unit of loss

In fact $n(\mathcal L)\le2r-2$ for $r=c(\mathcal L)\ge3$. We give the small argument so that the improvement below uses no external extremal rank bounds.

First, a space of maximum rank two and compression rank three has joint row span of dimension at most three. In the block proof of (4), $Q,R$ are both nonzero, of maximum rank one. If all $Q$ have image in a fixed line $D$ in the leading two-dimensional space, then for a generic element $\ker R=D$ by $RQ=0$. Also $RPQ=0$ by the cubic term in the same Schur complement. Thus $P D\subseteq D$ and $R D=0$ identically by density. The subspace consisting of $D$ and all trailing columns has codimension one and maps into $D$, contradicting compression rank three. So the images vary. A rank-one matrix space with varying images has a common row line, since two rank-one maps with independent images must have proportional row factors for their sum to have rank at most one. Every further nonzero map has image independent of at least one of those two. The joint row span of the original matrices therefore lies in the first two coordinate covectors plus this one row line.

For $r=4$, compression rank seven would require $n(\mathcal Q),n(\mathcal R)\ge3$ and hence $c(\mathcal Q)=c(\mathcal R)=2$. The row span assertion for $\mathcal R$ gives a fixed nonzero vector in the four-dimensional space killed by all $R$. For a generic element $\operatorname{im} Q=\ker R$, so quotienting the target of $Q$ by that vector gives maximum rank at most one, first generically and then everywhere. Hence $n(\mathcal Q)\le1+1=2$, a contradiction. For odd $r\ge3$ the bound follows directly from (4) applied to the smaller block when nonzero, of rank at most $(r-1)/2$. For even $r\ge6$ use induction on the smaller block of rank at most $r/2$ when its rank is at least three. When it is smaller, $n(\mathcal L)\le r+3$ suffices.

### Bounded coordinate size in (3)

The maximum is unchanged if the size cap is dropped. In fact for a general space with $n(\mathcal L)=l$ one can keep $l$ coordinate columns and $l$ coordinate rows and preserve $n$. To see this, if $\dim E>l$, the maximum defect $\dim U-\dim\mathcal L U$ is positive and equals $\dim E-l$. Maximizers are closed under sums and intersections by the dimension formula and $\mathcal L(U\cap W)\subseteq\mathcal L U\cap\mathcal L W$. A maximizer of least dimension is therefore nonzero and contained in every maximizer. Choose a coordinate hyperplane missing some vector of it. On restricting the domain to that hyperplane the largest defect drops by at least one, so $n$ stays $l$. Iterate and transpose for the rows. For skew matrices take the principal restriction to the union of the two lists. It still has compression rank $l$, preserves the pair condition, and uses at most $2l\le8a-2$ coordinates by (4).

Take $a$ disjoint triangles, using one coordinate per set in each and one elementary skew generator per edge. Each triangle has maximum rank two. Its three generators divided by $\sqrt2$ have summed row Gram matrix $I_3$. Thus (4) gives compression rank $3a$ for the direct sum. This proves both inequalities in (3). The second unit of loss gives $N_a\le4a-2$ for $a\ge2$ (smaller ordinary ranks are covered by (4)). In particular $N_1=3$ and $N_2=6$.

## 3. Polarization and the limiting head principle

We recall the representation conventions. We use the classical complex representation theory of the symmetric group, specifically Schur-Weyl duality, the sign twist, Young branching, Pieri and the Jucys-Murphy content formula. In the last formula the sum of transpositions of the new position with all earlier positions acts by the column index minus the row index of the added box on each branching path. The full transposition sum thus acts by the sum of contents. See [Vershik and Okounkov](https://arxiv.org/abs/math/0503040).

Polarize a degree $p$ form into a vector fixed by simultaneous slot permutations in the three tensor powers, called banks. Give the powers unitary permutation actions. On a head of $b$ slots take the orthogonal projection $P$ that symmetrizes the head separately in the three banks. Call this a surviving block if the output is nonzero. A partition into blocks with nonzero product of the projections yields a nonzero coefficient on a weighted sum of that many pure tensors. Indeed powers span each symmetric power, so one can pair against a pure tensor repeated on each block and use the multinomial expansion. Conversely a nonzero evaluation supplies such a partition. This proves $W\le p$. Absence of a block of size $a+1$ is equivalent to the directional degree condition defining $P_a$ by polarizing the other slots.

Project to a nonzero triple of Specht types and take one nonzero multiplicity coordinate. Each type has height at most $d$ and conversely every such triple is available in balanced format by Schur-Weyl duality. After a successful block retain a supported triple of tail types, meaning that the tail projection after the block is nonzero. In each bank Pieri removes a horizontal strip, decreasing each column length by zero or one. Repeat on the tail. Earlier central type projections commute with all later operations inside their active sets, and later block projections preserve spectators. Thus a nonzero last output certifies the original vector. One need never commute an earlier block through a projection on an overlapping larger set in the wrong order.

Index columns including their bank. Write $n_i$ for their lengths and let $F$ be a unit invariant of fixed types. We state the precise limiting principle used here and prove it in Section 5.

**Bounded-block principle.** Suppose $p\to\infty$ and a fixed size $B\ge2$ never survives. Pass to a subsequence so that $n_i/p\to\alpha_i$ at every fixed column and put $m=\max_i\alpha_i$. Then $m>0$. There is a sequence of finite tuples of skew matrices $S_j$ of the three-set kind in Section 1. Each tuple has ordinary coordinates consisting of the first $L$ columns per bank and may have auxiliary coordinates. As $L$ increases, with $D_L=\sum_j S_j S_j^*$, we have
$$
 D_L\le mI,\qquad (D_L)_{ii}\to\alpha_i,\qquad
 \operatorname{tr}D_L\to2,\qquad c(\operatorname{span}\{S_j\})\le2(B-1). \tag{6}
$$
For any prescribed continuous $g:[-1,1]\to[0,\infty)$ zero on $[0,1]$, give ordinary coordinates weight $w_i=g(-\alpha_i)$ and auxiliaries zero. The tuples can be chosen so that whenever a principal Pfaffian on $J$ is a nonzero polynomial in the coefficients of the pencil, with $|J|=2b>0$, there are surviving blocks of size $b$ and supported tails $n'$ along the subsequence with
$$
 \sum_{i:n_i'<n_i} w_i\ \longrightarrow\ \sum_{i\in J} w_i. \tag{7}
$$
It suffices to have this assertion for each fixed $L,J$ as $p$ grows. The head size is always fixed independently of $p$.

Applying (4) to the whole tuple gives $2\le m(4(B-1)-1)$ in the limit. In particular $m>1/(2B)$. Also if $B=a+1$ then $2\le m N_a$. For any sequence of nonzero budget-$a$ forms in dimensions $d\to\infty$ with degrees $p\to\infty$, $m\le\lim d/p$ after taking a further subsequence with that ratio convergent in the extended half-line. This proves the upper half of the limit in (3). The finiteness of $P_a(d)$ for fixed $d$ also follows from the pure coordinate powers in the ideal.

## 4. Paying for a block and for its slots

Fix a price $\lambda>0$ per slot and set
$$
 C_\lambda=\min_{b\in\mathbb Z_{\ge1}}\left(\frac{2b}{4b-1}+\lambda b\right).
$$
Choose $B\ge2$ an integer with $\lambda B>C_\lambda$. Fix $0<\sigma<1/(100 B^2)$ and retain the first $N=8B$ column coordinates of each bank, padding by zeros. Use the potential
$$
 \Phi(n,p)=\max_{w_i\ge0,\ \sum_{i=1}^{3N}w_i=1}
 \left(\sum_i w_i n_i +\frac{\sigma p}2(1-\sum_i w_i^2)\right).
$$
It is nondecreasing in every argument on the nonnegative orthant, lies between the maximum height and that height plus $\sigma p/2$, and the maximizer for $p>0$ is unique. At normalized lengths $x_i=n_i/p$ it is
$$
 w_i=(x_i-t)_+/\sigma,\qquad \sum_i(x_i-t)_+=\sigma .
$$
This follows by completing the square or by differentiating on the support. The threshold $t$ and weights are continuous in $x$.

**Local assertion.** For every $\epsilon>0$ and all sufficiently large $p$ there is a nonempty surviving block and supported tail with
$$
 \Phi(n,p)-\Phi(n',p-b)+\lambda b\ge C_\lambda-\epsilon. \tag{8}
$$

If it fails along $p\to\infty$, no block of size $B$ survives, by monotonicity of $\Phi$. Use Section 3 and the threshold $t$ of the limiting normalized lengths. Then $m>1/(2B)$ and $t\ge m-\sigma>1/(4B)$. Every column beyond the retained coordinates has normalized length at most $1/(N+1)$, so all limiting weights on all columns are obtained with
$g(x)=(-x-t)_+/\sigma$. Their sum is one. If $k_0$ weights are positive then $k_0\le 3/t<12B$ since the three column lists have total normalized mass at most three. In particular $k_0\sigma<m$.

Order these positive coordinates by decreasing weight and append all the others with zero weight. For every prefix of $k\le k_0$ rows, the limit of its squared norm in (6) is at least $k(m-\sigma)>(k-1)m$. Choose one large finite $L$ so all these strict inequalities hold together. By (5), $k\le2r_k-1$. Choose a linear combination $S$ simultaneously attaining maximal row ranks on every prefix and maximal full rank $2b$. This is possible by intersecting finitely many nonempty Zariski open sets. In particular $1\le b<B$. Scan the rows in order and retain each independent row, obtaining $J$. Then $|J|=2b$ and $J$ contains $r_k$ indices from the first $k$ rows. The principal restriction $S[J,J]$ is invertible, since those coordinate vectors are a basis modulo the radical of the alternating form. For $1\le k\le k_0$,
$$
 \frac{r_k}{k}\ \ge\ \frac{r_k}{2r_k-1}\ \ge\ \frac{2b}{4b-1}.
$$
Multiply by $k(w_k-w_{k+1})$ in the sorted order and sum. This proves $\sum_{i\in J}w_i\ge2b/(4b-1)$. The estimate allows every possible pattern of ties, even when only one weight is nonzero.

Use (7) for this Pfaffian. Test the parent potential at the optimizer $w'$ of the tail. It tends to the limiting $w$ because $b$ is fixed. We obtain
$$
 \Phi(n,p)-\Phi(n',p-b)\ge
 \sum_{i\le3N} w'_i(n_i-n_i')+\frac{\sigma b}2(1-\|w'\|_2^2)
 \ \ge\ \sum_{i\in J}w_i-o(1).
$$
Thus the left side in (8) is at least $C_\lambda-o(1)$, the required contradiction.

For $0<\epsilon<C_\lambda$, iterate (8) and finish below the size threshold $p_0$ by singletons. This proves
$$
 W(p,d)\le \frac{d+(\lambda+\sigma/2)p}{C_\lambda-\epsilon}+p_0 .
$$
Take the limsup for $p\le Kd$ with all parameters fixed, then let $\sigma,\epsilon$ tend to zero. We get
$$
 \limsup_{d\to\infty}\max_{p\le Kd} W(p,d)/d
 \le \inf_{\lambda>0}\frac{1+\lambda K}{C_\lambda}. \tag{9}
$$
With $u=4b-1$, the quantity minimized in $C_\lambda$ is
$\tfrac12+\tfrac1{2u}+\tfrac{\lambda}{4}(u+1) \ge\tfrac12(1+\sqrt{\lambda/2})^2$.
Take $\lambda=1/(2K^2)$ to get (1).

More precisely, for $K_b=2b-1/2$ and $K_b\le K\le K_{b+1}$, the chord joining $(K_b,2-1/(2b))$ and $(K_{b+1},2-1/(2b+2))$ bounds the limsup from above. In (9) take $\lambda=2/((4b-1)(4b+3))$. The successive differences of $2j/(4j-1)$ increase strictly, so $b,b+1$ are both minimizing and the two indicated points lie on the resulting line. For $K\le3/2$, (3) and the absence of a two-slot block give equality in the singleton bound in the limit. Indeed partial differentiation to any smaller degree preserves the directional budget, and some such derivative is nonzero.

**Stronger envelope.** By the second unit of loss, for $r_k\ge3$ the prefix estimate improves to $r_k/k\ge r_k/(2r_k-2)$. For $r_k=1,2$ the ratio is at least $2/3$. Thus the same proof of (9) works with the constant
$$
 C'_\lambda=\min\left(\frac23+\lambda,\ \min_{b\ge2}\left(\frac b{2b-1}+\lambda b\right)\right)
$$
by starting with $\lambda B>C'_\lambda$. At $\lambda=1/30$ both $b=1$ and $b=3$ minimize and $C'_\lambda=7/10$, giving the line $(30+K)/21$. For $b\ge3$ take $\lambda=1/((2b-1)(2b+1))$. Then $b,b+1$ minimize among integers at least two by successive differences, and $b=1$ costs at least as much since $\lambda\le1/35<1/30$ and the $b=3$ cost beats $b=1$ there. We obtain the chords joining consecutive points
$$
 (3/2,3/2),\quad (5,5/3),\quad (7,7/4),\quad (9,9/5),\quad\ldots,\quad(2b-1,2-1/b),\quad\ldots.
$$
From $K=5$ onward these chords lie below or on the concave curve $2K/(K+1)$. For $3/2\le c\le5/3$ the first line gives the degree lower coefficient $21c-30$ by taking strict inequalities and then a limit.

**Why a pointwise equality argument would be insufficient.** For $h\ge2$ equal macroscopic columns of size $m$, the old normalized $\ell^q$ factor is $h^{1/q}$. It tends to one as $q\to\infty$ even with several tall banks. The one-tall-bank estimate handles a special degeneration only. Here the number of near ties is bounded before the smoothing parameter is sent to zero. The $\lambda b$ term then pays for the actual size of the selected Pfaffian. Neither the old equality case alone nor the degree cost of known Koszul constructions gives a bound for arbitrary forms.

## 5. Proof of the bounded-block principle

### 5.1. A growth fact and signed coordinates

First suppose a nonzero invariant on $s$ slots has all three types of height at most $H$, allowing sums of such types. Then a block of size $a+1$ survives if
$$
 s>a(1+2H)+a^2 H . \tag{10}
$$
Embed each bank in an $H$-dimensional tensor power with spectators. On the original diagonal invariant the head projection equals the product of the projections in banks two and three, since their output still has simultaneous head symmetry. From a nonzero projected head of size $b$ with output $\psi$, adjoin a tail slot $j$. By absorption in these same two banks the enlarged output equals their enlarged projections applied to $\psi$. Each projection there acts by the identity plus the $b$ swaps with $j$, divided by $b+1$. In expectation against $\psi$, summing over the $s-b$ choices of $j$, a family of single swaps costs at worst $-H\|\psi\|^2$. A family of double swaps costs the same. In the latter case the moving register is the tensor product of the two selected head registers, even if they come from different slots. The tail has simultaneous symmetry between this grouped bank and the remaining bank, whose dimension is $H$. Its grouped type therefore has height at most $H$ by Schur-Weyl duality and self-duality of Specht modules. In both cases the sum of swaps with the extra register has eigenvalues given by one added box, bounded below by minus the tail height. Thus the sum of squared enlarged norms is at least
$(s-b-2bH-b^2H)\|\psi\|^2/(b+1)^2$. Begin with a singleton and iterate. This proves (10).

Pass to subsequences so all fixed row lengths divided by $p$ also converge, say to $\beta_j$ in each bank. In each diagram remove the first $h$ whole columns and then the first $h$ whole rows of the remainder, ignoring empty steps. Take $h\to\infty$ sufficiently slowly that $h^2=o(p)$ and the two lists of normalized removed lengths, extended by zeros, converge in $\ell^1$ to the corresponding profiles. This is possible by first fixing the cutoff and then increasing it by diagonal selection, since the profiles are summable and the row offsets are at most $h$. Each residual diagram has height and width at most $s=p/(h+1)=o(p)$.

Represent the removed columns by odd letters, the removed rows by even letters, with populations $N_l$ equal to their lengths. The other positions have mark $D$ carrying an ordinary tensor power restricted to the residual Specht type on those positions. Distinct assignments of the letters and marks are orthogonal. Permutations move the coordinates and contribute a sign for every crossing of two odd letters. This model is induced from the column signs, row trivials and residual type. It contains the given type by reversing the removals with Pieri. Use the nested embedding, inducing each single character with the already chosen model for what remains. Thus on fixing positions of any initial list of classes, the remaining positions carry the specified remaining type. This follows step by step from the direct sum over cosets in induction. Interleaved positions may first be moved to the front with the action sign, which intertwines the subgroup on those positions. Take equivariant isometries, so all projections are preserved.

We need a consequence specific to bounded block size. The number of slots with **no** odd letter in any bank is $o(p)$ on every supported assignment, uniformly. In fact if a specified set of slots has this property with positive probability, project onto that event. This projection commutes with the three separate permutation groups on the set. In each bank its types there have height at most $s+h$. To see this, condition on the outside assignments. The remaining residual positions have height at most $s$ by branching, and inducing the at most $h$ even classes adds at most one row per horizontal strip. Apply (10) with $a=B-1$ on that set. A set larger than the right side would yield a forbidden block on the original invariant.

For a fixed slot, apart from probability $o(1)$, the following are now the only patterns.

* $X$ has two odd letters and an even letter, in any orientation.
* $Y_a$ has one odd letter in bank $a$ and marks $D$ in both other banks.

Indeed a fully ordinary pattern with odd total parity cannot repeat because its simultaneous exchange acts by minus one. For a pattern with exactly one $D$ and two fixed letters, the residual tensor on its occurrences must have trivial or sign type according to the other two letters, so there are at most $s$ occurrences by branching. These arguments apply after conditioning on complete mark and letter assignments. The probabilities are exchangeable. First use finitely many letters and then the $\ell^1$ tail bounds. In particular $1\le\sum_i\alpha_i\le2$, so $m>0$.

### 5.2. Reading a strip from the letters

Within one bank let $C_{lu}$ sum transpositions whose input positions belong to classes $l,u$ in either order, once per pair. This is self-adjoint. For an ordinary letter put $\epsilon_l=-1$ for odd and $+1$ for even. On the chosen embedded copy, when $l$ precedes $u$ in the removal order, including $D$ last,
$$
 C_{lu}F=-\epsilon_l N_u F. \tag{11}
$$
For an odd $l$ we first have $C_{lu}\le N_u I$. Fix the union of the positions and the outside assignments. Subtract the two internal class sums from the transposition sum on the union. Adding a vertical strip of length $N_l$ to the other diagram $\nu$ of size $N_u$ gives the eigenvalue
$\sum_{j=1}^{N_l}(\nu_{r_j}+1-r_j)+\binom{N_l}2\le N_u$
because the chosen rows are strictly increasing. Transposition of diagrams gives $C_{lu}\ge-N_u I$ for even $l$. The sum over all later classes attains the sum of these bounds on the chosen copy. Indeed inserting the whole first column shifts all remaining boxes one column right, and inserting a first row shifts them one row down. The nested construction fixes the two types in this content subtraction. Equality of a sum of one-sided operator bounds implies equality term by term, giving (11).

Let $J_t=p^{-1}\sum_{v\ne t}(t\,v)$ and let $P_l(t)$ test the letter at position $t$. Then for every fixed ordinary letter
$$
 \left\|(J_t-\epsilon_l(N_l-1)/p)P_l(t)F\right\|=o(1). \tag{12}
$$
The within-class swaps give the scalar. For the unnormalized outgoing sum $Z$ with input letter $l$ at $t$ and the other position outside $l$,
$$
 \|ZF\|^2=\frac{N_l(p-N_l)}p+
 \frac{\epsilon_l(N_l-1)}p\sum_{u\ne l}\langle F,C_{lu}F\rangle .
$$
For the diagonal terms count outside choices. For distinct choices $j,k$, the first swap sends the letter from $t$ to $k$. Returning to $l$ requires that $j$ originally carry $l$. Use $(t\,j)(t\,k)=(j\,k)(t\,j)$ and the last factor acts by $\epsilon_l$. Summing over $t$ gives $N_l-1$ choices besides $j$, then divide by $p$ by diagonal invariance. The absolute cross sum is $O(hp)$ by (11), proving (12) after division by $p^2$ in squared norm.

For control of the complement, diagonal invariance and the content formula give in this bank
$$
 \|J_t F\|^2=
 \frac{3\sum_{\square\in\lambda}c(\square)^2-\binom p2}{p^3}
 \longrightarrow \sum_i\alpha_i^3+\sum_j\beta_j^3 ,
$$
where $c(\square)$ is the content. The sum of the squares of all unnormalized stars counts the identity $p(p-1)$ times and each 3-cycle three times. For the successive Jucys-Murphy elements these counts are $\binom p2$ and one. The limit follows by summing squares down the removed columns and along the removed rows with transverse offsets $O(h)$, while residual contents are $o(p)$. By (12) each finite list contributes exactly its limiting cubes, with cross terms against the complement tending to zero by self-adjointness applied twice. Thus the squared norm on the complement has vanishing limsup as the list increases.

Consequently $g(J_t)F=G_t F+o(1)$ in norm, where $G_t$ is diagonal with entry $g(-\alpha_i)$ on odd letter $i$, and zero elsewhere. Use polynomial approximation on finite lists and continuity at zero on the complement. This works also for powers of $g$.

Take a fixed head of size $b$, ordered last in the branching chain. Replace each star on it by the corresponding normalized successive element, an operator-norm change at most $b/p$. Sum $g$ of these elements over the head and all banks to get $T$. On a parent and tail type, $T$ acts by the sum of $g(c/p)$ on the removed boxes, independent of path. In particular it commutes with the head projector $P$. On a surviving horizontal strip this eigenvalue is $\sum_{i:n_i'<n_i} w_i+o(1)$ uniformly, since the bottom box in column $i$ has content $i-n_i$ within its bank, and beyond any cutoff the negative part divided by $p$ is bounded by the reciprocal cutoff.

For any continuous $f$ on the fixed bounded range,
$$
 f(T)F=f\left(\sum G_t\right)F+o(1).
$$
Indeed expand polynomial powers of $T$, grouping identical position and bank, since the successive elements commute. Convert the rightmost group on $F$, then move its diagonal replacement to the far left past the other groups. Its commutator with a different normalized successive element is $O(1/p)$, as at most one swap sees that position. For a continuous function of that element the commutator is $o(1)$ by uniform polynomial approximation. Repeat and approximate $f$. This avoids applying the star estimate to an already conditioned vector.

Let $Q$ prescribe counts in each bank of head letters and marks with fixed finite ordinary support. It commutes with $P$. If $\liminf\|PQF\|>0$, there exist supported strips with weights tending to the specified odd weight $w$. Otherwise along a subsequence take a continuous cutoff $f$ equal to one at $w$ and supported in a missed neighborhood. Then $QP f(T)F=0$, whereas $QP f(\sum G_t)F=QPF$. This proves the assertion without commuting $Q$ with $T$.

### 5.3. Pointwise matrix data

Order odd factors by slot and then by bank, multiplying each assignment by the sign of the reordering from bank order. A simultaneous adjacent exchange now has sign $(-1)^{uv}$ for slot parities $u,v$. Place the head first in physical order, independently of the branching order.

In each slot measure the sector $X,Y_A,Y_B,Y_C$ or an erased flag for all other patterns. Keep the ordinary letter spaces, with coherences within each sector, and trace out the $D$ coordinates. This is a local operation after realization of residual types in ordinary tensor powers. The resulting density matrices are permutation invariant. Indeed the exchange signs cancel between bra and ket because the sectors fix parities, and erased inputs are traced in a homogeneous basis. The ordinary profiles give tightness in finitely many indices. Truncating a fixed number of sites loses at most that number times the one-site tail probability, and the trace norm error of projection is at most twice the square root of the lost mass by projecting a purification. Take consistent trace-norm limits on every finite head. The erased flag has zero limiting mass.

These limits are mixtures of tensor powers of one-site density matrices. Here are details of the exchangeability argument, also known as [quantum de Finetti](https://arxiv.org/abs/quant-ph/0104088). In finite dimension choose a real basis $E_i$ of Hermitian matrices consisting of positive effects summing to the identity. Use the rank-one forms for $e_i,e_i+e_j,e_i+\mathrm i e_j$ with $i<j$ for pairs, conjugated by the inverse square root of their sum. Measure them on arbitrarily long sequences. Along a subsequence the empirical frequencies converge in law on the simplex. Each fixed word probability is the corresponding mixed monomial moment, by exchangeability and the vanishing collision error for sampling with replacement. Reconstruct the Hermitian trace-one matrix $L(z)$ with $\operatorname{tr}(L(z)E_i)=z_i$. The basis property reconstructs all heads as averages of $L(z)^{\otimes b}$. For every positive effect $Q$, positivity on one further site gives
$\int\operatorname{tr}(L(z)Q)\prod_i z_i^{a_i}\,d\mu\ge0$ for all nonnegative integer exponents. The Bernstein approximants to every nonnegative continuous function on the simplex have nonnegative monomial coefficients, so $\operatorname{tr}(L(z)Q)\ge0$ almost surely. Use a countable dense set of rank-one effects to get positivity. Moments also imply uniqueness. In countable dimension truncate ordinary indices and send the rest to the flag. Uniqueness gives consistent laws on nested corners. Couple them by the probability extension theorem. The nested positive matrices define a positive trace-class matrix since all partial traces are bounded by one, and expected retained trace tends to one. Hence its trace is one almost surely.

Cross-sector entries vanish almost surely, by the zero two-site expectation of their squared moduli. The $X$ corner is $|x\rangle\langle x|$, possibly zero, because two $X$ sites have symmetric support before taking limits. For a positive corner $L$ the antisymmetric trace on two copies is $((\operatorname{tr}L)^2-\operatorname{tr}(L^2))/2$. Denote the other corners by $B_a\ge0$. For each even letter $e$, make a skew matrix $X_e$ on the ordinary odd coordinates by putting the corresponding amplitudes of $x$ on the other two banks in increasing bank order, and extending by negative transpose. Each $X_e$ uses just one pair of banks.

Almost surely
$$
 \|x\|^2+\sum_a\operatorname{tr} B_a=1,\qquad
 \sum_e X_e X_e^*+\bigoplus_a B_a=\operatorname{diag}(\alpha_i). \tag{13}
$$
The second left side in each bank is the odd marginal after tracing the other two banks. The matrix has no cross-bank entries. The first and second moments of each diagonal entry are $\alpha_i,\alpha_i^2$ since before erasure the probabilities are $N_i/p,N_i(N_i-1)/(p(p-1))$. The erased mass tends to zero. For different odd letters $i,j$ of one bank, the squared modulus of the marginal entry has expectation given by an unsigned exchange of these letters on two slots, with all other coordinates retained in place and traced. In bank order the signed transposition contributes a minus sign. The change to slot order contributes no further sign since parities are unchanged. Before erasure the expectation is therefore $-\langle F,C_{ij}F\rangle/(p(p-1))$, using both orders and diagonal invariance over unordered pairs. Erasing changes it by $o(1)$ by Cauchy-Schwarz, as the exchange preserves the sectors on retained words. Equation (11) gives zero in the limit. Take the intersection of these countably many full-measure events to obtain (13).

### 5.4. Returning to a genuine block projection

Fix an ordered list of $k$ slots of type $X$ and $\ell_a$ of each type $Y_a$. Prescribe head counts $Q$ as in Section 5.2 from such a pattern. Except on inputs of norm $o(1)$ every slot belongs to a retained sector. Among such words the counts force $k$ slots of type $X$ by the even letters, then the separate mark counts force the $\ell_a$. The ordered placements all have identical projected output by simultaneous symmetry and absorption by $P$.

On one ordered placement take the exterior product of the odd letters in slot order and the ordinary commutative product of even variables $z_e$. Extract a fixed exterior basis set and even monomial with the stated counts, calling this coefficient map $M$. The residual positions in each bank stay in occurrence order. Let $P_D$ average their permutations separately. We have
$$
 \|P_D M F\|\le C_b\|P Q F\|+o(1)
$$
where the notation on the left includes the ordered placement. Indeed on all placements the corresponding multiplication in bank order, with residual symmetrization, is invariant under every bank permutation, hence factors through $PQ$. Its norm is bounded by the finite number of input orderings for the prescribed counts, independently of the residual dimensions. Returning to slot order accounts for the head signs by the exterior product. Moving head odd factors past tail odd factors gives just a constant sign since the head and total counts in each bank are fixed. The resulting map is invariant under simultaneous head permutations. Thus all ordered placements contribute equally, and exceptional patterns contribute $o(1)$.

We claim
$$
 \|P_D M F\|^2=
 \frac{\prod_a \ell_a!}{\prod_a(\sum_{c\ne a}\ell_c)!}\,\|M F\|^2+o(1). \tag{14}
$$
Expand the projection in the squared norm as a single average. Permutations preserving the two-coordinate residual pairs as units permute slots within each $Y_a$ species. Each contribution equals $\|M F\|^2$ since the simultaneous sign is canceled by the exterior product of odd letters. There are $\prod_a\ell_a!$ such permutations.

For a split pair expand $M$ in its finitely many words and fix the same outside letter and mark assignment in bra and ket. A term has the form $\langle v,Uu\rangle$ on unnormalized residual tensors with $U$ a permutation in each bank on head residual positions. Fix an output pair at $t$ receiving coordinates from distinct input slots $a,b$. Exchanging both residual coordinates between any two slots of the same concrete $Y$ symbol acts by $-1$ on that word's conditional tensor. This follows by simultaneously exchanging the slots with their identical odd letter, including when one slot lies outside the head.

Fix $\delta>0$. We may ignore assignments where the output symbol at $t$ or the input symbol at $a$ has fewer than $\delta p$ copies outside. The mass for a prescribed head position to have a given symbol that rare is at most $\delta+O(1/p)$ by exchangeability conditional on its total count. Summing inner products costs $O(\sqrt\delta)+o(1)$ by Cauchy-Schwarz.

Otherwise average the paired swaps from $t$ to its $L\ge\delta p$ matching outside copies to form $A$. Since $Av=-v$,
$$
 |\langle v,Uu\rangle|^2\le\|v\|^2\langle u,U^*A^2 Uu\rangle.
$$
The diagonal terms of $A^2$ give $1/L$. A distinct ordered pair $j,k$ of outside copies gives, after conjugation, a 3-cycle on $a,j,k$ in one bank and one on $b,j,k$ in another. Exactly one residual coordinate at $a$ is moved. Average this expectation by conjugating with paired swaps between $a$ and its matching outside input copies $r$, excluding $j,k$. The expectation is unchanged because $u$ is a sign eigenvector for each conjugator. The first cycle becomes the same oriented cycle on $r,j,k$ and the second is unchanged. The averaged first cycle factors as a fixed transposition times an averaged star in one order or the other. The unnormalized star on the relevant subset has norm at most $s$ on the residual type by branching to that subset and the content formula. All these permutations preserve that residual type. Thus
$$
 |\langle v,Uu\rangle|\le\|v\|\|u\|
 \left((\delta p)^{-1}+s/(\delta p-2)\right)^{1/2}.
$$
Sum over outside assignments by Cauchy-Schwarz, take $p\to\infty$ and then $\delta\downarrow0$. This proves (14) also for cycles involving different species.

In the limiting mixture the squared norm $\|M F\|^2$ tends to the expectation of the sum of squared moduli of the prescribed coefficients of
$$
 \omega(z)^k\wedge b_{j_1}\wedge\cdots\wedge b_{j_\ell},\qquad
 \omega(z)=\sum_e z_e\sum_{i<j}(X_e)_{ij}\,e_i\wedge e_j,
 \qquad \ell=\sum_a\ell_a. \tag{15}
$$
Here $e_i$ in the exterior product is an odd basis vector. The $b_j$ are the columns of the positive square roots of the relevant finite principal corners of the $B_a$, placed in their banks. Sum over all column choices in the indicated species. This follows by factoring the positive corners into outer products in the product state. The prescribed coefficient involves only finite entries. The operation has retained exactly the coherences within $X$ needed for its different orientations.

### 5.5. Forming the pencil

For a realization of (13), at cutoff $L$ restrict to its first $L$ ordinary odd and even indices per bank. Take the compressed $X_e$ and the skew matrices
$b_j f_j^t-f_j b_j^t$ for the square-root columns above, using a distinct auxiliary coordinate $f_j$ for each. Place $f_j$ in any of the two banks different from its column's bank. This is a tuple of the required three-set kind. Its summed Gram matrix on ordinary coordinates is bounded by the compression of (13), and on the auxiliary coordinates it is diagonal with entries $\|b_j\|^2\le m$. The ordinary diagonals tend to $\alpha_i$. The trace tends to $2\|x\|^2+2\sum_a\operatorname{tr}B_a=2$ by finite truncation and (13).

In a nonzero principal Pfaffian each selected auxiliary forces its own factor, since that coordinate belongs to just one generator. Expanding the exterior power of the pencil and deleting the auxiliary letters therefore gives a nonzero coefficient in (15) with $k+\ell=|J|/2$. The scalar factorials are nonzero and the indicated ordinary indices and even monomial ensure no missing coordinate outside the truncation contributes. There are countably many choices of cutoff, sets and monomials. Discard the union of the zero-probability events of nonvanishing among them. For every remaining realization each nonzero coefficient is nonzero on a set of positive measure. By (14) and (15) this gives $\liminf\|PQF\|>0$, hence (7) by Section 5.2. If the pencil had rank at least $2B$, a nonsingular principal restriction of its full rank would give a surviving block of size at least $B$. Subblock absorption would give a forbidden $B$-block. This proves (6) and completes the principle.

## 6. The converse in Theorem 2

We give both the scaling and the dimension control needed to pass back to forms.

### 6.1. Congruence scaling with partial compression rank

Let $A_j$ be a fixed finite tuple of the three-set kind on $n$ coordinates, of compression rank $l>0$. For every $\epsilon>0$ there is an invertible block diagonal $g$ preserving the three sets for which
$$
 S_j=gA_jg^t,\qquad D=\sum_j S_jS_j^*\le I,\qquad \operatorname{tr}D>l-\epsilon . \tag{16}
$$
In particular the ordinary maximum rank is unchanged.

For $t\ge1$ minimize
$$
 F(g)=\tfrac12\sum_j\|gA_jg^t\|_F^2-2\log|\det g|
$$
over invertible block diagonal $g$ of operator norm at most $t$. A minimum exists by compactness and divergence at singular matrices. At a minimizer, variation by left multiplication with $\exp(-uH)$ for $u\ge0$ and positive semidefinite block diagonal $H$ has derivative $2\operatorname{tr}(H(I-D))$ at zero. The two matrix terms agree by skew symmetry. Since $D$ is block diagonal, this proves $D\le I$.

For every block unitary $V$ the union of supports of $V A_j V^t$ admits a matching of size $l$ between a row copy and a column copy of the coordinates. Otherwise a bipartite vertex cover of size below $l$ gives a smaller compression, by discarding its columns and retaining just its rows. For the matching-cover equality, start at unmatched columns of a maximum matching, follow alternating paths using unmatched edges to rows and matched edges back. No unmatched row is reached. The reached rows and unreached columns cover all edges and contain exactly one vertex per matched edge. By compactness, the matching can be chosen with some entry at each matched position of modulus at least a common $\delta>0$. Indeed the maximum over matchings of the minimum of the largest entry moduli at those positions is continuous and positive.

Write the block singular value decomposition $g=U\operatorname{diag}(s_i)V$. For a matching $M$ as above,
$$
 F(g)\ge
 \sum_{(i,j)\in M}\left(\tfrac{\delta^2}{2}(s_i s_j)^2-\log(s_i s_j)\right)
 -2(n-l)\log t\ \ge\ -C-2(n-l)\log t . \tag{17}
$$
The unmatched logarithms occur once in each coordinate copy. If every minimizer for every $t$ had $\operatorname{tr}D\le l-\epsilon$, then for fixed sufficiently small $u>0$ scaling a minimizer by $e^u$ would give
$$
 \min_{\|g\|\le e^u t}F-\min_{\|g\|\le t}F
 \le (e^{4u}-1)(l-\epsilon)/2-2nu
 \le -2(n-l)u-\epsilon u .
$$
Iteration contradicts (17). This proves (16).

### 6.2. Product vectors and their height cutoff

Use a tuple from (16) with $l=N_a$ and write $q=\operatorname{tr}D/2>0$. Give each coordinate its own odd letter in its bank. Give each generator $S_j$ its own even letter in the third bank complementary to its supporting pair. Define one unit vector $x$ on slots of pattern $X$ by the coefficients $(S_j)_{uv}/\sqrt q$ for $u<v$ in bank order and the even letter of $j$. Its odd marginal in each bank is the corresponding block of $D/q$, of operator norm at most $1/q$. We can ignore zero generators.

In slot order take $x^{\otimes p}$ and return to bank order by the sign convention of Section 5. All slots have even total parity, so this vector is a simultaneous invariant of three signed permutation representations. Every head of size $a+1$ projects to zero. Indeed separate symmetrization in each bank is multiplication in the symmetric algebra on its even letters times the exterior algebra on its odd letters. To check the kernel assertion, on each word orbit repeated odd letters kill the symmetrization and otherwise the invariant line maps to a nonzero basis monomial. Converting to slot order gives the exterior power of $\sum_j z_j S_j$ as a 2-form, divided by the normalization, which vanishes by rank at most $2a$. With a tail present, fix its word and the head counts first. The reordering past the tail is then a constant sign. Thus the vanishing holds for the actual head projection. It persists on each central type projection.

We show that for any fixed $\eta>0$ the squared mass on a bank height exceeding $(1/q+\eta)p$ tends to zero. In bank order its reduced state is $R^{\otimes p}$ with $R$ the one-site marginal, even-odd block diagonal. In a partial trace equal complementary letters force equal parity of that bank at every site, so the two reordering signs cancel. Diagonalize $R$ by parity-preserving unitaries. Write its even eigenvalues as $u_i$ and odd eigenvalues as $v_i\le1/q$, including zeros.

For the successive element $L_j=\sum_{i<j}(i\,j)$ and fixed integer $s\ge1$,
$$
 \operatorname{tr}\big(R^{\otimes p}(L_j/p)^s\big)
 =(j/p)^s\left(\sum_i u_i^{s+1}+(-1)^s\sum_i v_i^{s+1}\right)+O_s(1/p)
$$
uniformly in $j$. In the expansion, distinct choices of the $s$ earlier positions form one $(s+1)$-cycle. In the trace every moved coordinate has the same letter, giving the indicated sign. Repeats and the error in replacing the falling factorial by $j^s$ involve $O_s(p^{s-1})$ words of trace modulus at most one. For the constant polynomial use trace one. Hence for a continuous function $f$ on $[-1,1]$ supported strictly below $-1/q$, polynomial approximation gives
$\operatorname{tr}(R^{\otimes p} f(L_j/p))=o(1)$ uniformly, since the comparison law has masses $u_i$ at $(j/p)u_i$ and $v_i$ at $-(j/p)v_i$.

If the claimed threshold is below one, take $0\le f\le1$ equal to one below $-1/q-\eta/2$ and supported below $-1/q$. The central average $p^{-1}\sum_j f(L_j/p)$ has expectation tending to zero. On every offending diagram at least $\eta p/2-O(1)$ first-column boxes have normalized content in the range where $f=1$. Positivity proves the assertion. For threshold at least one it is immediate.

Now take $p=\lfloor q' d\rfloor$ with $0<q'<q$, and $\eta>0$ with $q'(1/q+\eta)<1$. Each bank has mass $1-o(1)$ on height at most $d$. Their commuting central projections therefore have nonzero joint output by a union bound. Choose a nonzero multiplicity coordinate of a surviving triple of types and realize the three types in ordinary dimension $d$ by Schur-Weyl duality. Equivariance preserves the vanishing head test. This gives a nonzero degree $p$ form of directional budget $a$. Let $q'$ approach $q$ and then $\epsilon$ tend to zero in (16). This proves (3).

## 7. Sharp side of the endpoint and a transfer to matrix spaces

Write $M(r)$ for the maximum compression rank of any complex matrix space of maximum ordinary rank at most $r$. By (4) it exists and is at most $2r-1$. A rectangular pencil $L$ yields the skew space
$\left(\begin{smallmatrix}0&L\\-L^t&0\end{smallmatrix}\right)$
on two of the three sets. It has twice the ordinary rank and at least twice the compression rank. Indeed for any source subspace, its intersections along a flag of the two source summands, followed by projection to the respective associated quotients, have dimensions adding to that of the source subspace. The output span contains the images of the first intersection in the corresponding output summand and projects onto the image span of the second projection in the other output summand. Applying the compression definition to both gives the lower bound. Conversely the direct sum of minimizing source spaces gives equality. Thus $N_r\ge2M(r)$.

For an elementary lower family, take $U$ of dimension $2j+1$ and the pencil $L_z=z\wedge-$ from $\bigwedge^j U$ to $\bigwedge^{j+1} U$. Its rank at any nonzero $z$ is $r=\binom{2j}{j}$ by choosing a basis beginning with $z$. In the standard exterior bases the summed row and column Gram matrices for an orthonormal basis of $z$ are both $(j+1)I$, by counting insertions and deletions. Hence by (4) the compression rank is the full dimension $\binom{2j+1}j$ and its ratio to $r$ is $2-1/(j+1)$. This is the familiar [Derksen-Makam exterior family](https://arxiv.org/abs/1606.06701).

Whenever $c<M(r)/r$, (3) gives a nonzero form of budget $r$ in degree $r\lfloor cd\rfloor+1$ eventually, by differentiating if needed. On a sum of $\lfloor cd\rfloor$ weighted pure terms each individual weight has degree at most $r$. The total degree forces vanishing. This proves the upper bound in (2) and shows that the limiting witness cost approaches two as $K\to\infty$.

Conversely, using $k\le M(r_k)$ in Section 4 instead of just $k\le 2r_k-1$ gives the further valid upper bound in (9) with $C_\lambda$ replaced by
$$
 \min_{r\ge1}\left(\frac{r}{M(r)}+\lambda\lceil r/2\rceil\right).
$$
Indeed $r_k\le 2b$ and each prefix satisfies the resulting weighted inequality before averaging. Choose $B$ using this new constant. This gives a way to transfer stronger matrix rank defects to the degree bound without any change to the compactness argument.

In particular define $R(c)=\min\{r\ge1:M(r)/r>c\}$, finite for $0<c<2$ by the exterior family. For $0<c'<c<2$,
$$
 \frac{c-c'}{2-c'} R(c') \ \le\
 \liminf_d\frac{\alpha_{\lfloor cd\rfloor}(d)}d\ \le\
 \limsup_d\frac{\alpha_{\lfloor cd\rfloor}(d)}d\ \le\ cR(c). \tag{18}
$$
Indeed, take $\lambda=(2-c')/(c'R(c'))$. For $r<R(c')$ we have $r/M(r)\ge1/c'$, while for $r\ge R(c')$ we have $r/M(r)+\lambda\lceil r/2\rceil\ge 1/2+\lambda R(c')/2=1/c'$. So the bound in (9) is at most $c'+(2-c')K/R(c')$. Taking it strictly below $c$ proves the first inequality. The last follows from the budget construction at $r=R(c)$. Thus for $c=2-\delta$, $0<\delta<1$, the degree coefficient lies between $R(2-2\delta)/2$ and $(2-\delta)R(2-\delta)$, with the dimension limit taken first. These estimates do not require existence of a limit for the degree coefficient. For $0<c<3/2$, the triangle and (3) in fact give $\alpha_{\lfloor cd\rfloor}(d)=\lfloor cd\rfloor+1$ eventually by differentiation to this degree and the singleton bound.

## 8. Full border apolarity

Take $d\ge2$ in this section so that arbitrarily long tuples of distinct points exist. The one-dimensional tensor case has filling rank one. There is no linear universal upper threshold for **full** border apolarity if that means membership in the distinguished component $\mathrm{Slip}_r$. This conclusion is classical. Write $S=\operatorname{Sym}(A^*\oplus B^*\oplus C^*)$ and let $h_r(u)=\min(r,\dim S_u)$. The component is the closure of ideals of $r$ general points of the product of projective spaces in the multigraded Hilbert scheme of function $h_r$. The [border apolarity theorem of Buczyńska and Buczyński, Theorem 3.15](https://arxiv.org/pdf/1910.01944) says
$$
 \exists I\in\mathrm{Slip}_r,\ I\subseteq\operatorname{Ann}(T)
 \quad\Longleftrightarrow\quad T\in\sigma_r .
$$
In fact in degree $(111)$ the dual quotient spaces form a vector bundle of constant rank $\min(r,d^3)$ over the component. Its projectivization over the dense general-point locus is dense in the whole projectivization. The image of the whole incidence is closed by projectivity, hence is the closure of the spans of general point tuples. Membership of $T$ in the dual quotient in this one degree is equivalent to apolarity by ideal closure and the perfect pairing in complementary degrees. For $T=0$ the statement is immediate. The apolar fiber is projective and stable under a prescribed connected solvable subgroup of the stabilizer, so the Borel fixed point theorem gives a fixed ideal if it is nonempty.

The worst-case least feasible $r$ is therefore the filling rank, the generic border rank. By [Lickteig, Corollary 4.5](https://people.tamu.edu/~jml/lickteig.pdf) this is $\lceil d^3/(3d-2)\rceil$ for $d\ne3$, with value $5$ at $d=3$. For the exception, the $9$ by $9$ exterior map with $j=1$ has rank at most two on a pure tensor, but is invertible for three slices $I,Y,Z$ with $Y$ diagonal of distinct entries and $Z$ a cyclic shift. Indeed its kernel reduces to the kernel of $YZ-ZY$, an invertible weighted shift. For five summands in dimension three the verifier gives a surjective differential. Specifically, generate the 45 entries of five triples of vectors in point, bank, coordinate order, starting at state 41 and replacing the state by $(1664525\,\mathrm{state}+1013904223)\bmod 2^{32}$ before each output. Use the resulting residues modulo 1009 as integers. Varying one vector at a time through the standard basis gives 45 columns spanning dimension 27 modulo 1009, hence also over $\mathbb C$. Even the elementary dimension bound $\dim\sigma_r\le r(3d-2)$ already rules out a linear threshold for this full test.

The [weak barrier](../sharp-weak-border-apolarity-barrier/README.md) instead controls specific necessary tests, including smoothability of the saturated scheme. A common smoothing of all prescribed low-degree pieces is an extra condition. Requiring the candidate ideal itself to be saturated can remove legitimate limits. Merely requiring Hilbert values at most $r$ and an unspecified list of deformation tests does not define the distinguished component. No new barrier for a different relaxation, effective membership procedure, or explicit high-rank tensor is claimed.

## 9. Exact replay, audit and scope

Run `./replay.sh` here with Python 3.10 or later. Set `PYTHON` to select an interpreter. Only the standard library is used. It recomputes `verified.json` to a temporary file in this directory, compares bytes and verifies refusal of both `-O` and `-OO` before printing `BYTE_IDENTICAL`. The snapshot SHA-256 is `022ff101160308b38619f9c54be4ae21e287678c83578948493df7798ea8eda7`. Replays passed with Python 3.12 and 3.14.

* All 4,096 subgraphs of the complete tripartite graph with two coordinates per set give 258,048 row subsets. Each edge has its own variable, so nonzero principal Pfaffians are exactly perfectly matchable subsets. For any numerical alternating form, independent coordinate rows extend to a basis modulo the radical. Thus maximum intersection with a nonsingular principal basis computes the row rank. Taking a generic specialization proves the test for the pencil. A maximum matching in the bipartite row and column copies gives a skew tuple with squared edge weights equal to half the number of oriented matches per edge. The Gram diagonal is at most one and trace equals matching size, so the cover bound is exact by (4). The tests include 183,193 prefixes satisfying the strict mass hypothesis. A further 96 pencils with shared variables use literal Pfaffian polynomials, with 864 prefix inequalities and 1,728 specialized rank checks.
* The verifier checks 250 rank-two and 3,000 rank-four Schur complement examples, 176,849 rank induction cases, 3,360 optimizer drops, the price and chord identities, 480 congruence derivatives and 30,752 comparisons in (18). The induction enumeration leaves the exceptional rank-four configuration to the argument of Section 2.
* The signed-chain, residual permutation and Pfaffian routines adapt parts of the fixed-ratio checker. There are 150 signed chains, 3,600 reordering checks, 939 split-pair conjugations and 56 overlap examples. The lower construction gets 13 literal head tests on powers of a triangle and a three-dimensional alternating slice space. For four finite signed spectra the exact central character calculation is compared to direct expansion of 144 successive-star moments. The exterior weights are checked up through first-bank dimension eleven.
* For the pure-power ideal the script groups the degree-$b$ monomials by their three index margins. Coefficients in a pure $b$th power are the corresponding multinomial-weighted sums, and independent parameter monomials separate the sums by interpolation. Multiplying by every complementary monomial and using exact sparse elimination gives the Hilbert values of the quotient by $J_b$. In dimension two the lists for $J_2,J_3$ through first vanishing are respectively $1,8,9,0$ and $1,8,36,56,43,0$. In dimension three $J_2$ through degree four gives $1,27,162,222,27$. For the independent $J_2$ check, at degree $p\ge2$ the two-site projection expectation on a unit invariant of fixed types is
$$
 \frac14\left(1+\frac{\sum_{\lambda}\sum_{\square\in\lambda}c(\square)}{\binom p2}\right)
$$
where the three diagrams are counted with repetitions. Expand the two-bank averages in (10), replace the double swap by the third swap using simultaneous invariance, and average over pairs. Therefore a triple contributes exactly when this expression vanishes. Sum its Kronecker multiplicity times the three Schur dimensions from the hook-content formula. This agrees with elimination and gives zero also at degrees five through seven in dimension three.
* In the apolarity controls 70 multigraded Hilbert values through total degree four are calculated by point evaluation at $(d,r)=(3,5),(4,7)$. The script checks 7,440 variable multiplications and 728 complementary pairings. Nonzero modular minors certify maximal ranks over $\mathbb C$ on the integer lifts. The point identities also hold algebraically by multiplicativity of evaluation. The mixed and pure quadratic evaluation spaces already have rank $r$ in these examples, so multiplication by a linear form nonvanishing at the points propagates the full rank to higher degrees. The differential samples for $2\le d\le6$ have ranks $8,27,64,125,216$ at respectively $2,5,7,10,14$ summands. These controls construct ordinary reduced point ideals. They make no assumption that a smoothable saturation determines the small pieces of an arbitrary limit.

**Hostile audit.** The most delicate points for independent checking are the nested sign embedding and its conditional types, use of continuous cutoffs without commuting a letter test with a type projector, the split-pair averaging after sector measurement, and the block diagonal restriction in (16). The signed limit only needs fixed heads and fixed finite truncations. The large size threshold in (8) may depend on all fixed parameters. Sending the smoothing scale to zero before taking the dimension limit would be unjustified. The lower construction uses a signed tensor model only until the height projections, followed by ordinary Specht realizations. A finite check of signs, ranks or Hilbert values cannot prove the compactness or uniformity assertions.
