# The fixed linear rank threshold for three-tensor secant equations

**Theorem, 29 December 2026.** All vector spaces are complex. Internal hostile proof audit and exact finite regression checks passed; external peer review is still pending. The compactness argument gives no polynomial rate. The earlier quadratic and sub-dense barriers have unconditional Lean 4 formalizations at `formalization/secant-degree` (commit `e357d97d1`).

Let $W(p,d)$ have the meaning of Sections 1 and 6 of the [sub-dense result](../subdense-secant-equation-degree-and-linear-rank-barrier/README.md). Equivalently, it is the worst, over nonzero degree $p$ forms on three-factor tensors with dimensions at most $d$, of the least number of pure summands needed for a nonzero evaluation. Write $\alpha_r$ for the least degree of a nonzero equation on the closure of the sums of $r$ pure tensors, allowing infinity.

**Claim.** For every fixed finite $K$,
$$
\limsup_{d\to\infty}\ \max_{0\le p\le Kd} W(p,d)/d\ \le 2.
\tag{1}
$$
In particular $\alpha_{\lfloor cd\rfloor}/d\to\infty$ for every fixed $c>2$, including $c=3$. In the balanced format $\alpha_{\lfloor cd\rfloor}=\Theta_c(d)$ for $0<c<2$. The value at $c=2$ and the sharp sub-dense order remain open here.

The key is to pay for all long columns at once. In the limit each occurrence of a long column belongs either to a pair described by a skew matrix or to a single vector with two residual indices. These share one exterior product. The rank bound below charges a factor of two just once. The proof uses fixed-size heads, even though their sizes need not be uniformly small as the target approaches 2.

## 1. Reduction to a weighted extraction

We use polarization, central type selection, branching, the horizontal and vertical Pieri rules, and the content formula as in Sections 1 and 2 of the linked result. For clarity, $F$ is a unit vector in the tensor product of three Specht modules of size $p$, invariant under the simultaneous symmetric group. Extra multiplicities can always be removed by taking one nonzero coordinate. In each bank write $n_i$ for the column lengths of its diagram. Index $i$ includes the bank when summing over all three. For fixed real $q>1$ set
$$
R(n)=(\sum_i n_i^q)^{1/q}.
$$
A block is a set of slots symmetrized separately in all three banks. If this leaves a nonzero vector, select any supported triple of tail types. In each bank the removed boxes form a horizontal strip, so $n_i$ decreases by 0 or 1. Successive such operations certify a witness on the original vector. All prior auxiliary type projectors commute with subsequent operations supported inside their active sets. A nonzero partition into $b$ blocks gives a nonzero coefficient on a sum of $b$ pure tensors by polarization.

We prove that for every $\eta>0$ there is $p_0(q,\eta)$ such that at every $p\ge p_0$ some nonempty block of size $b$ with some supported tail $n'$ satisfies
$$
(2+\eta)(R(n)-R(n'))+\eta b\ \ge1.
\tag{2}
$$
Thus $W(p,d)\le(2+\eta)d^{1-1/q}(3p)^{1/q}+\eta p+p_0$ by telescoping and finishing with singletons. Take the limsup for $p\le Kd$, then send $q$ to infinity and $\eta$ to zero. This proves (1).

Suppose (2) fails along a sequence $p\to\infty$. Pass to subsequences throughout. In each bank all fixed column and row lengths divided by $p$ converge, say to $\alpha_i$ and $\beta_j$ respectively. In this proof subscripts $i,j$ on these profiles refer to diagrams, distinct from the secant subscript on $\alpha_r$ in the statement. Let $m=\max_i\alpha_i$. If $m=0$, a fixed block of size $\lceil1/\eta\rceil$ survives by the two-bank growth estimate (5) of the linked result, since the three heights are $o(p)$. This contradicts failure. Otherwise put
$$
\rho=(\sum_i\alpha_i^q)^{1/q},\qquad w_i=(\alpha_i/\rho)^{q-1}.
$$
We have $R(n)/p\to\rho\ge m>0$. Indeed the normalized tail beyond column $L$ in each bank has $q$-power sum at most $(L+1)^{1-q}$. For a fixed number of removed boxes, uniformly over possible strips,
$$
R(n)-R(n')=\sum_{i:n'_i<n_i}w_i+o(1).
\tag{3}
$$
This follows by integrating the gradient of $R$ along the segment, since $n_i/p\to\alpha_i$ uniformly in $i$ by monotonicity and the tail bound. We will force a fixed head with a supported strip of weight strictly greater than $1/(2+\eta)$.

## 2. A signed alphabet for the three representations

In one bank remove the first $h$ whole columns, then the first $h$ whole rows of the remainder. Take $h\to\infty$ sufficiently slowly that $h^2=o(p)$ and the two finite lists of removed lengths divided by $p$, extended by zeros, converge in $\ell^1$ to the corresponding profiles. This is possible by diagonal selection, since the profile sums are finite and each fixed row loses at most $h$ boxes. The remaining diagram $\tau$ has height and width at most $p/(h+1)$. Write $s$ for the largest residual height or width in the three banks, so $s=o(p)$.

Use one odd letter $H_i$ per removed column and one even letter $E_j$ per removed row, with the respective lengths as populations. Other positions are marked $D$ and carry an ordinary tensor power restricted to type $\tau$ on those positions. Ordered assignments of these letters and marks are orthogonal. Permutations act by permuting positions, with a sign for every crossing of two odd letters. The $D$ coordinates move in the usual way. This realizes induction from the product of the column signs, row trivials and residual type. It contains the original Specht module by reversing the removals using Pieri. Choose the copy along this chain, using at each stage the remaining diagram on the union of the later positions. This choice is important. Concretely, at each step induce the preceding one-letter character with the already constructed model for the smaller diagram and embed the larger Specht module in that induced space. Induction is transitive. In a fiber with an assigned set of positions for the first letter, the other positions therefore carry the specified smaller module. Iterate this observation for any initial list of letters. When a set of positions is interleaved with others, first move it to the front with its induced sign. This is a unitary change of coordinates intertwining the subgroup acting on that set. Thus the statements about conditional types use the actual restricted actions, including all signs. The construction is an equivariant isometry, so it preserves block and tail tests. Unused multiplicities in the ordinary tensor power are harmless.

Here and below letters in distinct banks are distinct. Order the banks $A,B,C$. Within each bank use position order. Take the head to be contiguous and first in the physical order, regardless of the ordering chosen for a branching chain. One can equivalently order odd factors by slot first, bank second, multiplying each assignment by the sign of the reordering from bank first, slot second. In these coordinates a simultaneous exchange of adjacent slots has sign $(-1)^{ab}$ for slot parities $a,b$. We use these coordinates for reduced states. In the original bank coordinates a block projection multiplies the odd letters by exterior product and symmetrizes the even and residual positions. Changing the ordering of odd factors accounts exactly for the sign between these descriptions.

### 2.1. Interactions between distinct letters

For distinct classes $l,u$ (including the residual class), let $C_{lu}$ sum transpositions joining a position of $l$ and one of $u$, counted once. This means testing the unordered pair of classes on the input, then applying the transposition. It is self-adjoint. Write $N_l$ for the population and $\epsilon_l=-1,+1$ for an odd or even ordinary letter, respectively.

When $l$ is an odd letter, $C_{lu}\le N_u I$. To see this, condition on the union of both classes and all outside assignments. The operator is the transposition class sum on the union minus the internal sums on the two classes. For an added vertical strip of $N_l$ boxes on a diagram $\nu$ of size $N_u$, its eigenvalue is
$$
\sum_{a=1}^{N_l}(\nu_{r_a}+1-r_a)+\binom{N_l}{2}\ \le\ N_u
$$
since the selected rows $r_a$ are strictly increasing. This applies also to the residual class. Transposing diagrams gives $C_{lu}\ge-N_u I$ for an even letter.

For $l$ earlier than $u$ in our removal order, on the chosen copy we have the exact equality
$$
C_{lu}F=-\epsilon_l N_u F.
\tag{4}
$$
Indeed, the sum over all later classes attains the sum of the indicated one-sided bounds. Its content difference is exactly plus the remaining size for a whole first column and minus the remaining size for a whole first row. The former follows by shifting every remaining box one column right, the latter by shifting one row down. The chain fixes both types for this difference. More explicitly, on each choice of the earlier positions and their letters the conditional later tensor is in the chosen remaining representation. Equality in the sum of the semidefinite bounds gives equality term by term. In particular for each fixed ordinary $l$, $\sum_{u\ne l}|\langle C_{lu}\rangle|=O(hp)$, counting earlier letters as well.

### 2.2. Reading a removed box from a head letter

Let $J_t=p^{-1}\sum_{v\ne t}(t\,v)$ in one bank and $P_l(t)$ test the letter at position $t$. For any fixed ordinary letter,
$$
\|(J_t-\epsilon_l(N_l-1)/p)P_l(t)F\|=o(1).
\tag{5}
$$
The within-letter swaps give the scalar exactly. For the other swaps let $B$ be the unnormalized outgoing sum with input letter $l$ at $t$. Then
$$
\|BF\|^2=\frac{N_l(p-N_l)}p+
\frac{\epsilon_l(N_l-1)}p\sum_{u\ne l}\langle F,C_{lu}F\rangle .
\tag{6}
$$
For the diagonal terms count outside choices. For distinct choices $j,k$, the first swap sends the letter at $t$ to $k$ outside class $l$. To return to $l$ the other position $j$ must originally carry $l$. On that assignment $(t\,j)(t\,k)=(j\,k)(t\,j)$ and the rightmost swap acts by $\epsilon_l$. Sum over $t$, obtaining $N_l-1$ choices besides $j$, and divide by $p$ by diagonal invariance. Equation (4) makes (6) $o(p^2)$.

The remaining spectrum is controlled without placing any signs on $D$. One has
$$
\|J_t F\|^2=\frac{3\sum_{\square\in\lambda}c(\square)^2-\binom p2}{p^3}
 \longrightarrow \sum_i\alpha_i^3+\sum_j\beta_j^3 ,
\tag{7}
$$
where $c$ is column minus row and the sums here are in this bank. Indeed the sum of all unnormalized star squares counts the identity $p(p-1)$ times and each 3-cycle three times. The sum of squares of the usual successive Jucys-Murphy elements counts the identity $\binom p2$ times and each 3-cycle once. For the limit use the removed columns and rows, whose transverse offsets are $O(h)$, and the residual boxes of content $o(p)$. By (5), the squared norm contributions from any fixed list of letters converge to the corresponding cubes. Their cross terms with its complement tend to zero by self-adjointness, applying (5) twice. Thus the limsup of the squared norm on the complement tends to zero as the list increases.

Consequently, for every continuous $g$ on $[-1,1]$ with $g(0)=0$,
$$
g(J_t)F=G_t F+o(1)
\tag{8}
$$
in norm, where $G_t$ is diagonal with entries $g(-\alpha_i),g(\beta_j),0$ on $H_i,E_j,D$. Use polynomial approximation on each fixed list in (5), then (7) and continuity at zero on the complement. We use $g(x)=(\max(0,-x)/\rho)^{q-1}$.

For a fixed head of $b$ positions, order it last in the subgroup chain. Replace each $J_t$ there by the successive Jucys-Murphy element divided by $p$. This changes the operator norm by at most $b/p$, hence changes $g$ of the operators by $o(1)$ by polynomial approximation. Sum over the head and all banks, calling the result $T$. On a parent and tail type, $T$ is the scalar sum of $g(c/p)$ over the removed boxes by branching. In particular it commutes with the head projector $P$ (the product of the three symmetrizers), since the multiset of contents does not depend on the path. On a surviving horizontal strip it gives (3) up to $o(1)$, uniformly. For columns with nonvanishing normalized height the column index is bounded. For all other columns the negative part of content divided by $p$ tends uniformly to zero after taking a sufficiently large index cutoff.

Let $Q$ prescribe counts of ordinary letters and $D$ marks in the head in each bank. This commutes with $P$. If $\liminf\|PQF\|>0$ and the odd weight of these counts is $w$, there is a supported tail with $T$ arbitrarily close to $w$. Here one must not assume $Q$ commutes with $T$. To justify the assertion, on $F$ one can take **powers** in (8) for different head positions as follows. In products of a fixed number of distinct head positions the star at one position commutes up to $O(b/p)$ with letter tests at all other positions (and commutes exactly across banks). Replace one position at a time starting at the right, combining powers at the same position into a single continuous function. More explicitly, after expanding a power of $T$, group the commuting successive elements by (position, bank). After converting the rightmost group on $F$, move its diagonal substitute to the far left past the other groups. Its commutator with any other normalized successive element has norm $O(1/p)$, since at most one transposition involves its position within the same bank. With a fixed continuous function of that element the commutator is $o(1)$ by uniform polynomial approximation. Repeat with the next group. This avoids applying (8) to a vector with letter tests already imposed. Thus $f(T)F=f(\sum G_t)F+o(1)$ for any polynomial, hence any continuous $f$ on the fixed bounded range. If no supported projected tail were near $w$, choose a continuous cutoff equal to 1 at $w$ supported in that neighborhood. Then $QP f(T)F=0$ while $QP f(\sum G_t)F=QPF$, a contradiction.

## 3. Limiting data at one slot

Call the following slot patterns useful, with all displayed ordinary indices free.

* $X$ has two odd letters and one even letter, in any of the three orientations.
* $Y_a$ has one odd letter in bank $a$ and two $D$ marks in the other banks.

The probability that a fixed slot contains any odd letter but is outside these patterns tends to zero. First restrict to finitely many ordinary letters, at an arbitrarily small probability loss by the choice of $h$. A specific fully ordinary odd-parity slot cannot repeat, by diagonal antisymmetry. A pattern with just one $D$ and two specified ordinary letters can occur at most $s$ times. Indeed the residual positions in those copies must transform by the trivial or sign representation, according to the other two letters. Branching bounds their number by the residual width or height. To apply these observations one may condition on the complete assignment of letters and marks. This leaves the corresponding residual tensors in their given types. Diagonal symmetry gives exchangeability of the assignments. The remaining possibilities with an odd letter are exactly those listed. Here a $D$ mark specifies a position in the residual tensor, without specifying a basis value of that tensor.

Work in slot-first coordinates. At each slot keep the direct sum of the $X$ space and the three $Y_a$ letter spaces, with all other patterns erased into a single extra flag. Measure the sector ($X$, each $Y_a$, or erased), retaining coherences within it, and trace out the $D$ coordinates. This is a local channel, using ordinary tensor powers to realize the residual types. The resulting states are permutation invariant. Indeed the simultaneous permutation signs depend only on parities, hence cancel between bra and ket in each retained sector. The erased inputs are traced in a homogeneous basis. The states are tight on finitely many ordinary indices by the profile convergence. For any fixed number of slots a finite truncation loses at most that number times the one-slot lost mass. The trace norm error of projecting to the truncation is at most twice the square root of the lost mass, by projecting a purification. Therefore pass to consistent trace-norm limits on all finite heads.

By the [exchangeable quantum de Finetti theorem](https://arxiv.org/abs/quant-ph/0104088), these limits are mixtures of tensor powers of one-slot states. For precision, one only needs the finite-dimensional theorem. Truncate the ordinary indices at $L$ and send the remainder to the erased flag. Uniqueness gives consistent laws of one-slot matrices under further truncation. Couple the countably many truncations by the probability extension theorem. The nested positive retained corners have total trace at most 1, hence define a positive trace-class matrix, assigning leftover trace to the flag. All finite retained entries are recovered. The one-slot matrices are sector diagonal almost surely, since the two-slot expectation of the squared modulus of every cross-sector entry is zero.

Here is a short justification of the finite-dimensional representation to specify the compactness input. Choose a real basis of the Hermitian matrices made of positive effects $E_i$ summing to the identity. For example start with the coordinate rank-one projectors and those for $e_i+e_j$ and $e_i+\mathrm i e_j$ for $i<j$, then conjugate by the inverse square root of their sum. Measure these effects on arbitrarily many sites. Along a subsequence the empirical frequency vectors converge in distribution on the compact simplex. For each fixed list of outcomes its probability equals the limit of sampling without replacement from those frequencies by exchangeability, hence equals the corresponding mixed monomial moment since the collision probability in sampling with replacement tends to zero. Each frequency vector $z$ reconstructs a unique trace-one Hermitian $L(z)$ with $\operatorname{tr}(L(z) E_i)=z_i$. The basis property reconstructs every head as the integral of tensor powers of $L(z)$. For any positive effect $Q$, positivity on one further site gives $\int \operatorname{tr}(L(z)Q)\prod_i z_i^{a_i}\,d\mu(z)\ge0$ for every list of nonnegative integers $a_i$. Nonnegative continuous functions are uniformly approximated by their Bernstein polynomials on the simplex, which have nonnegative monomial coefficients. Thus $\operatorname{tr}(L(z)Q)\ge0$ almost surely. A countable dense set of rank-one effects gives positivity of $L(z)$ almost surely. The moments on the compact simplex also give uniqueness.

In such a matrix the $X$ corner is $|x\rangle\langle x|$, possibly zero. Indeed two $X$ slots lie in the symmetric subspace before taking limits. For a positive corner $L$ the antisymmetric trace is $((\operatorname{tr}L)^2-\operatorname{tr}(L^2))/2$, so it vanishes almost surely. Denote the other three retained corners by $B_a\ge0$. Think of $x$ as a list of skew matrices $X_e$ on the direct sum $\mathcal H$ of the three odd letter spaces. For each even letter $e$, put its coefficients on the other two banks in increasing bank order, and fill the opposite block by negative transpose. Each $X_e$ is supported on just one pair of banks.

The important identity is **pointwise** in the mixture,
$$
\sum_e X_e X_e^*+\bigoplus_a B_a
   = \operatorname{diag}(\alpha_i)=:D_\alpha .
\tag{9}
$$
In a given bank the left side is the one-slot odd marginal, tracing the other two banks. There are no cross-bank entries because each skew slice uses only one pair. For a fixed letter $i$, one and two observations of that letter have probabilities $N_i/p$ and $N_i(N_i-1)/(p(p-1))$ before erasure. The error from erasing odd occurrences tends to zero. Hence the diagonal is deterministic. For two distinct odd letters $i,j$ in the same bank, the squared modulus of the marginal entry has expectation given by the two-slot exchange of $i,j$ in that bank, with the other coordinates fixed. In the original signed action this exchange carries a minus sign. Its matrix element before erasure is
$$
-\langle C_{ij}\rangle/(p(p-1)).
$$
For this formula use adjacent slots and both input orders in the unordered class test, with $\binom p2$ choices of the pair. The two orders have equal expectation by diagonal exchange. The change to slot-first ordering contributes no sign because the parity at each bank position stays the same. Swapping the two odd indices preserves the sector and leaves the other coordinates fixed, so deleting erased odd occurrences changes the matrix element by $o(1)$ by Cauchy-Schwarz. Equation (4) makes the limit zero. This proves (9) simultaneously for the countable set of entries.

## 4. Why the residual symmetrizations preserve a witness

This is needed because tracing the residual coordinates alone does not implement a block test.

Fix a head with $k$ slots of type $X$ and $\ell_a$ of each $Y_a$, and prescribe finite ordinary-letter counts and mark counts per bank as in $Q$ in Section 2.2. Take these counts from such a pattern. Except on a vector of norm $o(1)$ only useful slots can contribute to $Q$. In fact after excluding the negligible odd exceptions, each $D$ pair in a $Y$ uses one odd letter and each $X$ uses two. Since there are $2k+\sum\ell_a$ odd letters and only $k$ even letters, at least $k$ slots must be $X$ and at most $k$ can be. All remaining slots must be $Y$. The separate mark counts then fix the $\ell_a$ uniquely. In particular no erased even slot contributes. By simultaneous symmetry and absorption by $P$, all ordered placements of these sectors give the same projected vector. Use one fixed ordering from now on.

On the ordered input, form the product of odd letters in $\bigwedge\mathcal H$ in slot-first order (inside a slot use increasing bank order), and multiply the even letters as commuting variables $z_e$. Take the specified coefficient, meaning a prescribed exterior basis set and even monomial. The $D$ positions in each bank remain in their occurrence order. Denote this coefficient operation by $M$. The expression for a true block has in addition the separate averaging $P_D$ over all the $D$ positions in each bank. More precisely $\|P_D M F\|$ is bounded above by a constant depending on the fixed head times $\|P Q F\|+o(1)$, with $M$ restricted to the ordered sector. To see it, on the full head first use bank order, where concatenating odd letters by exterior product, collecting even monomials and symmetrizing the ordered residual positions is invariant under every bank permutation. Its operator norm at fixed counts is bounded by the finite number of input words. It factors through $P Q$. On reverting to slot order the only extra sign is a fixed sign from reordering the head odd factors past the tail factors, since the head and total populations in every bank are fixed. The resulting map is invariant under simultaneous head permutations, so each ordered placement contributes equally. This proves the comparison including signs.

We claim that for the ordered-sector input,
$$
\|P_D M F\|^2 =
\frac{\prod_a \ell_a!}{\prod_a(\sum_{c\ne a}\ell_c)!}\,\|M F\|^2+o(1).
\tag{10}
$$
The head contains paired residual positions, one pair for each $Y_a$. Expand the projection in the squared norm as a single average. Permutations moving the pairs as units simply permute the $Y_a$ slots within each species. Their contributions equal $\|M F\|^2$ by diagonal invariance and the alternating product on the odd letters. There are $\prod_a\ell_a!$ of them. We next show every split-pair contribution tends to zero.

Expand $M$ in its finitely many words and condition on the same outside letter and mark assignment in bra and ket. Write $v,u$ for their unnormalized residual tensors. A term is $\langle v,Uu\rangle$, with $U$ a permutation in each bank of head residual positions. Fix an output pair at $t$ whose two inputs are from distinct slots $a,b$. Each of these slots carries its own pair. In either word, interchanging both residual coordinates between slots carrying the same concrete $Y$ symbol acts by $-1$ on that word's conditional tensor. This follows by simultaneously interchanging the slots, which have identical ordinary letters and odd parity. It holds for outside copies too.

Fix $\delta>0$. We may ignore terms where the output symbol at $t$ has fewer than $\delta p$ copies outside, or the input symbol at $a$ has fewer than $\delta p$ outside. In squared norm the mass for a prescribed head position to have a given symbol with so few copies is at most $\delta+O(1/p)$, by exchangeability even conditional on the total count. Summing inner products costs $O(\sqrt\delta)+o(1)$ by Cauchy-Schwarz, with finitely many head words.

On the other assignments let $A$ be the average of both-coordinate swaps from $t$ to its $L\ge\delta p$ matching outside copies. Then $Av=-v$, so
$$
|\langle v,Uu\rangle|^2\le\|v\|^2\langle u,U^* A^2 Uu\rangle .
$$
The diagonal terms of $A^2$ give $1/L$. A distinct ordered pair $j,k$ of outside copies gives, after conjugation by $U$, a 3-cycle on $a,j,k$ in one bank and a 3-cycle on $b,j,k$ in another. In particular only **one** residual coordinate at $a$ is moved. Average this expectation by conjugating with both-coordinate swaps between $a$ and its matching outside input copies $r$, excluding $j,k$. The expectation is unchanged because $u$ is a sign eigenvector for each conjugator. The first cycle becomes the same oriented cycle on $r,j,k$ while the second is unchanged. The averaged first cycle factors as a fixed transposition times an averaged star, in one order or the other. For example $(r\,k\,j)=(k\,j)(r\,j)$ with right-to-left composition. On the residual type the star sum has norm at most $s$ by branching to its subset followed by the content formula. Thus every such expectation is bounded in absolute value by $s\|u\|^2/(\delta p-2)$. This uses the residual type of the original conditional tensor, preserved by residual permutations. We obtain a bound
$$
|\langle v,Uu\rangle|\le \|v\|\|u\|
\left((\delta p)^{-1}+s/(\delta p-2)\right)^{1/2}.
$$
Sum over outside assignments by Cauchy-Schwarz, let $p\to\infty$ and then $\delta\downarrow0$. This proves (10). The two-stage averaging is what rules out cycles involving all three kinds of $Y$ slots.

By Section 3, the limit of $\|M F\|^2$ is the expectation, under the mixture, of the squared coefficient obtained from $k$ copies of
$$
\omega(z)=\sum_e z_e\sum_{i<j}(X_e)_{ij}\,e_i\wedge e_j
$$
and $\ell_a$ single vectors from the columns of $B_a^{1/2}$, summed in squared modulus over all column choices. Here $e_i$ in the wedge denotes an odd basis vector. This follows by factoring each positive matrix as a sum of vector outer products and taking the product state in the fixed sectors. Only finitely many ordinary entries occur in a fixed coefficient. One can equivalently use finite positive corners and their square roots. Therefore any such coefficient nonzero on a set of positive mixture measure gives a genuine surviving head with that odd weight, by (10) and Section 2.2.

## 5. A single rank estimate for all three banks

Fix any realization satisfying (9). Retain the first $L$ odd indices per bank, truncate the even letters at $L$, and take the corresponding principal corners of the skew matrices and of the $B_a$. Write $b_j$ for columns of the square roots of these positive corners, extended by zeros on the other banks. Adjoin a distinct auxiliary coordinate $f_j$ of weight zero for each such column. Use the list of skew matrices $S_l$ consisting of the truncated $X_e$ and $b_j f_j^t-f_j b_j^t$. Then
$$
D_L=\sum_l S_l S_l^*\le m I,\qquad
\sum_i w_i(D_L)_{ii}\longrightarrow\sum_i w_i\alpha_i=\rho.
\tag{11}
$$
Indeed the ordinary block is bounded above by the compression of (9), the auxiliary diagonal entries are $\|b_j\|^2\le m$, and the weighted diagonal convergence follows by monotone convergence on the ordinary indices. Skew symmetry also gives $\sum_l S_l^* S_l\le m I$ by transpose.

Order the coordinates by decreasing weights, including auxiliaries at the end. Choose a generic linear combination $S$ of the $S_l$, attaining simultaneously maximal ranks $r_I$ of $P_I S$ for every initial coordinate segment $I$, with $P_I$ the row restriction. This requires only finitely many nonzero minor conditions. We have
$$
\sum_{i\in I}(D_L)_{ii}\le 2m r_I.
\tag{12}
$$
Indeed put $T=P_I S$, and let $U,V$ be the orthogonal projections onto its image and the image of its adjoint. Every $T_l=P_I S_l$ satisfies $(1-U)T_l(1-V)=0$. Otherwise an $(r_I+1)$-minor of $T+tT_l$ would have nonzero linear term in bases adapted to $U,V$, contradicting maximality. Thus
$$
\sum_l\|T_l\|_F^2\le\sum_l(\|U T_l\|_F^2+\|T_l V\|_F^2)
\le m\operatorname{tr} U+m\operatorname{tr} V .
$$
This proves (12), also for rank zero.

Scan the rows of $S$ in weight order, keeping a row exactly when independent of the preceding ones. The selected set $J$ has $|J\cap I|=r_I$ for all prefixes. Multiplying (12) by successive weight differences and summing gives
$$
\sum_{j\in J}w_j\ge\frac{\sum_i w_i(D_L)_{ii}}{2m}.
\tag{13}
$$
The principal submatrix $S[J,J]$ is invertible. The selected coordinate vectors form a basis modulo the radical of the alternating form, since their rows form a basis of the row space. Its Pfaffian is therefore nonzero. Expand the corresponding exterior power. Every selected auxiliary coordinate forces its own factor $b_j\wedge f_j$, and these factors commute with one another and the other 2-forms. Removing the auxiliaries leaves a nonzero coefficient of
$$
\omega(z)^k\wedge b_{j_1}\wedge\cdots\wedge b_{j_\ell}
$$
for some even monomial, where $k=|J|/2-\ell$. The scalar factorials are nonzero. The square-root columns each have a specified bank. The coefficient uses just the ordinary indices of $J$, so truncation introduced no spurious coefficient.

By (11) and (13) for sufficiently large finite $L$ the selected weight is strictly above $1/(2+\eta)$, since $\rho/(2m)\ge1/2$. This works for almost every realization. There are countably many choices of truncation, head counts and coefficient, so one such choice has positive mixture measure. Use the squared norm criterion of Section 4 (independent of how the positive corners were factored) and Section 2.2. Along the proposed counterexample sequence we obtain a fixed nonempty block and a supported strip of weight strictly above $1/(2+\eta)$ for all sufficiently large $p$. Equations (3) and (2) give the contradiction. This proves (1).

## 6. The other side and exact scope

For completeness the usual Koszul construction gives the opposite fixed-ratio statement without an assumption about generic maximal ranks. Choose $a\ge1$ fixed with $(2a+1)/(a+1)>c$, and $U$ of dimension $2a+1$. Restrict the first bank to $U$ and use the linear map with slices $T_i$
$$
\sum_i (e_i\wedge -)\otimes T_i:
\bigwedge^a U\otimes\mathbb C^d\longrightarrow
\bigwedge^{a+1} U\otimes\mathbb C^d .
$$
Its rank on a pure tensor is at most $\binom{2a}a$. Put $M=\binom{2a+1}a$. On each of $\lfloor d/M\rfloor$ disjoint $M$-blocks specialize $T_i$ to contraction by $e_i^*$ from $\bigwedge^{a+1}U$ to $\bigwedge^a U$. This gives an invertible block of size $M^2$. Indeed for the resulting operator $L$ on the two exterior factors, $L^*L-LL^*$ is the second degree minus the first, by the exterior creation and contraction relations (the off-diagonal terms cancel). On bidegree $(a,a+1)$ this gives injectivity and the dimensions agree. Consequently the rank exceeds $\lfloor cd\rfloor\binom{2a}a$ eventually. A minor of size one larger than that bound is a nonzero equation of degree $O_c(d)$. Polarization with singleton slots gives the reverse linear lower bound.

For fixed integer $a\ge1$, (1) also implies that the last nonzero degree $p$ of the pure-power quotient by $J_{a+1}$ satisfies $\limsup p/d\le 2a$. In a nonzero annihilator no witness block can be larger than $a$, so $p\le aW(p,d)$. The previous two-bank estimate already gives $p\le a(1+2d)+a^2d$, permitting a fixed $K$. With unbounded dimension the quotient is nonzero in every degree, for instance by a matrix minor in one slice with dimension at least that degree. The compactness argument does not give a simultaneous bound in growing $a,d$ of the form $\max(Cda,C'a^\gamma)$ with $\gamma<6$.

Two limitations of the prior approaches matter here.

* A single large subdiagram of height $O(p^{2/3})$ still incurs $a^2p^{2/3}$ in the growth inequality. Comparing with $p$ results in the sixth power. The three equal rectangular shapes of height $u^2$ and width $u$ at size $u^3$ have positive multiplicity by twisting three signs and taking top exterior power in dimension $u^3$. Any subdiagram of a constant fraction of that size still has height of order $u^2$. A better choice of short subdiagram alone cannot improve that exponent in the same inequality.
* For equal row and column caps $D$ and pivot weights $(b,0)$, placing $D$ in both off-diagonal cells gives cost $2Db$ under the entrywise maximum rule. More generally on a square with equal caps one may pad to full margins, then use an opposite-order permutation with multiplicity $D$. This is optimal since at any threshold with $k$ heavy indices at most $\min(2k,n)D$ mass can meet a heavy row or column, and the reverse permutation attains it simultaneously. This is a statement about the relaxed valuation budget. It does not assert realizability of arbitrary entry valuations by the differentiated matrix pencil. The argument here avoids paying separately for three pairs and three single banks.

The linear-rank result uses positivity over the complex numbers. It relies on no conjecture about matrix multiplication or on an inference from small Kronecker multiplicities. It leaves the rate of divergence above 2, the endpoint, the uniform sub-dense exponent and priority unresolved.

## 7. Background

The [earlier universal result](../universal-secant-equation-degree-barrier/README.md) and [sub-dense result](../subdense-secant-equation-degree-and-linear-rank-barrier/README.md) supply the initial reduction and growth lemma. Standard representation facts used above include the [branching and content theory of Vershik and Okounkov](https://arxiv.org/abs/math/0503040) and the [exchangeable-state representation of Caves, Fuchs and Schack](https://arxiv.org/abs/quant-ph/0104088). The familiar ratio approaching two on the construction side is also discussed in [Derksen and Makam](https://arxiv.org/abs/1606.06701).

## 8. Separate pure-power results and tests

Write $P_a(d)$ for the last nonzero degree of the balanced quotient by $J_{a+1}$. Its dual consists degree by degree of the forms with degree at most $a$ on every affine line in a pure direction. Such budgets add under multiplication.

### Exact answer in dimension three

For every integer $a\ge0$,
$$
P_a(3)=\lfloor9a/2\rfloor.
$$

Use the Koszul map in Section 6 with exterior degree 1 and three slices, writing its $3d$-square determinant as $G$. On a pure direction the matrix changes by rank at most two, so $G$ has directional degree at most two. It is nonzero for every $d\ge2$. Up to row signs and order one can write the matrix as
$$
\begin{pmatrix}
0& Z&-Y\\-Z&0& X\\Y&-X&0
\end{pmatrix}.
$$
Set $X=I$, take $Y$ diagonal with distinct entries and $Z$ a cyclic shift. Its kernel is zero since $ZY-YZ$ is an invertible weighted shift.

At $d=3$, $G$ is irreducible. It is a relative invariant by functoriality of the exterior map. The connected group $\mathrm{GL}_3^3$ must fix the line of each homogeneous irreducible factor, whose degree is therefore a multiple of three by the determinant characters. There is no degree-three relative invariant, since the three required column signs have no diagonal invariant. Any proper factorization of degree nine into positive multiples of three would include degree three. Also $G$ vanishes on $\sigma_4$ by rank. This secant is irreducible of affine dimension 26. The Jacobian of the four-summand parametrization has rank 26 at the four triples $(v,v,v)$ for $v=e_1,e_2,e_3,(1,1,1)$, as checked by exact elimination. Equivalently the first three tangent spaces span the 21 entries with a repeated index, and the last on the six permutation coordinates spans the six permutation matrices of order three viewed as vectors, of span dimension five. Thus $\sigma_4$ is exactly $G=0$.

For a nonzero degree $p$ form of budget $a$ with $p>4a$, evaluation at $tY+\sum_{j=1}^4 t_j x_j$ for arbitrary $Y$ and pure $x_j$ has a factor $t^{p-4a}$ by homogeneity and the four individual budgets. The corresponding lower derivatives vanish on the closure. Hence $G^{p-4a}$ divides the form, by taking a transverse line at a smooth point where the remaining factor is nonzero. It follows that $p\ge9(p-4a)$, so $p\le9a/2$. For the reverse inequality take $G^{\lfloor a/2\rfloor}$ and, for odd $a$, multiply by a nonzero budget-one quartic. Such a quartic exists by the triple $(2,1,1)$ in all three banks, with multiplicity one and zero pair trace.

### Bounds for growing budgets

There is a simple dimension obstruction to any exponent below three in a uniform bound $\max(Cda,C'a^\gamma)$. Put $b=a+1$ and $N=d^3$. The degree-$p$ part of the ideal has dimension at most $\binom{d+b-1}{b}^3\binom{N+p-b-1}{p-b}$ for $p\ge b$. Dividing by the full dimension gives a ratio at most
$$
\left(\frac{e^3(1+b/d)^3 p}{b^3}\right)^b .
$$
Here each successive factor from the quotient of symmetric-power dimensions is at most $p/N$. With $d=b$ and $p=\lfloor b^3/256\rfloor$ the ratio is strictly below 1 for sufficiently large $b$. This gives nonzero annihilators of cubic degree. For an explicit, though expensive, deterministic choice, enumerate all monomials of degree $p$ in lexicographic order and impose the vanishing of every coefficient of $t^b$ in $f(T+t\,u\otimes v\otimes w)$, as a polynomial in $T,u,v,w$. In rational reduced row echelon form set the first free variable to one and the rest to zero. The same dimension argument guarantees a free variable. This is a linear algebra construction and gives no small formula or improved secant equation.

### Finite ranges

The columns after $J_2$ are inclusive intervals except where a single number is given.

| $d$ | $P_1(d)$ | $P_2(d)$ | $P_3(d)$ | $P_4(d)$ |
| --- | --- | --- | --- | --- |
| 3 | 4 | 9 | 13 | 18 |
| 4 | 5 | 12 to 14 | 17 to 21 | 24 to 28 |
| 5 | 7 | 15 to 20 | 22 to 30 | 30 to 40 |
| 6 | 8 | 18 to 28 | 26 to 42 | 36 to 56 |
| 7 | 10 | 21 to 38 | 31 to 57 | 42 to 76 |
| 8 | 11 | 24 to 48 | 35 to 72 | 48 to 96 |

For $d>3$ the displayed lower endpoints come from products of $G$ and budget-one forms. The upper endpoints use full Jacobian ranks modulo 1009 for $7,10,14,19,24$ summands respectively. A nonzero minor lifts to characteristic zero. On a dense sum of $r$ pure tensors a nonzero budget-$a$ form must have degree at most $ra$.

The $J_2$ column is exhaustive by the star bound $p\le3d-2$ and the transposition content criterion of Section 9 of the linked sub-dense result. Indeed the pair expectation on a unit invariant is one fourth of $1+\sum_\lambda\sum_{\square\in\lambda}c(\square)/\binom p2$, summing over the three banks with repetitions. This follows by expanding the pair averages and using diagonal invariance to replace two simultaneous swaps by the complementary one. For each bank the average transposition expectation is at least $-(d-1)/(p-1)$ by averaging over a star and using contents. Thus zero pair expectation requires the stated bound. For larger blocks we also compute traces on all unordered triples through size ten without a height restriction. For block size $b$ the trace of the block projection compressed to diagonal invariants equals
$$
\frac1{p!}\sum_{\sigma\in S_p}
 \prod_{\lambda\text{ in the triple}}\left(\frac1{b!}\sum_{\pi\in S_b}\chi_\lambda(\sigma\pi)\right).
$$
Cut the cycles at the $b$ marked letters, giving $b$ ordered positive chunk lengths and untouched cycle type $\delta$. For fixed ordered lengths and $\delta$ each reconnection has $(p-b)!/z_\delta$ realizations, where $z_\delta$ is the usual centralizer order. The inner permutations rewire the chunks uniformly. The verifier groups this sum by sorted chunk lengths, using Murnaghan-Nakayama characters and an independent direct enumeration through size six. A zero trace certifies a whole invariant space in the kernel. A positive trace need not imply injectivity when multiplicity exceeds one.

## 9. Replay and audit boundary

Run `./replay.sh` here using Python 3.10 or later. Only the standard library is needed. The script compares a fresh computation with `verified.json` byte for byte. The verifier rejects both Python optimization modes. Snapshot SHA-256 is `0b2aff6b885eb2215477cccc2cf455af7321f69902d55fb3b9667453862ea38d`.

* Literal central projections along 150 signed chains test the cross-class eigenvalues, the outgoing-swap norm summed over head positions and the star-square formula. The 3,600 reordering checks address the change of odd-factor order.
* 939 split permutations test the two conjugations in (10). Another 56 finite pair examples test suppression of split overlaps. They do not prove the uniform limiting estimate.
* 96 skew pencils use exact Pfaffian polynomials, with 864 prefix inequalities and 1,728 specialized rank checks. The exterior commutator is checked at first-bank dimensions 3, 5 and 7. The relaxed valuation optimization is enumerated on 456 lists.
* 21,327 character triples of sizes 2 through 10 give 85,241 traces. Independent permutation expansion reproduces 1,609 traces. The positive-multiplicity triples with zero trace despite all three widths reaching the requested block size number 23, 423, 340 and 142 at sizes 2, 3, 4 and 5 respectively.

The checks are finite regressions. They do not establish the compactness argument. The main external review priorities are the ordered induction and spectral cutoff in Section 2, sector coherences in (9), and the passage from one-slot data to the actual block via (10). No formal verification or external peer review of this result is claimed yet.
