# A strict improvement for every nontrivial tree tensor approximation

## Result and quantifiers

[Simons Problem 6.1](https://arxiv.org/html/2602.05394#S6.SS1) asks for a strict squared-error improvement. Write $p=m-1$ for the number of edges, $r_e\ge1$ for their integer capacities, $R=\max_e r_e$, and
$E=\min_{Y\in S}\|A-Y\|_F^2$. The input tensor is explicit. Bond dimensions are upper bounds since smaller cores can be padded with zeros.

**Theorem 1.** There is a deterministic polynomial-time algorithm in exact arithmetic with ordinary matrix SVDs. For every tree with $p\ge2$ it returns a feasible $X$ with

$$
 \|A-X\|_F^2
 \le \left(p-\sum_{j=1}^{\lfloor p/2\rfloor}\frac1{r_{e_j}+1}\right) E
 \le \left(p-\frac{\lfloor p/2\rfloor}{R+1}\right)E. \tag{1}
$$

Here $e_j$ is the first of two arbitrary distinct pendant edges removed in round $j$. For rational inputs, a deterministic polynomial bit algorithm achieves at least half the displayed saving, with exact recovery when $E=0$. No rank increase is needed. The algorithm works for tensor trains, Tucker, and general trees, including vertices with no physical index.

In particular, for each fixed choice of tree and ranks the gap is uniform over dimensions and data. For $E>0$ and $m\ge3$ this proves the requested strict inequality. Literally it cannot hold for $E=0$, even for the zero tensor. For $m=2$, one matrix SVD gives the optimum and strict improvement over factor one is impossible even at positive error. A one-vertex tree is exact. Zero bond capacity, if permitted, forces the zero tensor and is solved exactly.

**Theorem 2.** Under the regular-graph Small Set Expansion Hypothesis and $\mathrm P\ne\mathrm{NP}$, for every fixed $p\ge2$ and $0<\epsilon<p-1$, a deterministic polynomial bit algorithm cannot guarantee factor $p-\epsilon$ over all ranks and $p$-edge trees. The instances are binary tensors on stars with one physical mode at the center as allowed in Problem 6.1. The case $p=2$ is already a tensor train. For $p\ge5$ the same conclusion holds for ordinary Tucker with an unindexed center. Thus a rank-independent constant subtraction and a uniform $o(m)$ bound would both contradict these assumptions. The bit hardness statement does not assume that an arbitrary exact-real computation can be simulated in polynomial bit time.

## Tree preliminaries

Associate a Euclidean space to each vertex, using dimension one for a missing mode. Cutting a bond of size $r$ expresses the corresponding unfolding of a network tensor as a sum of at most $r$ outer products. Conversely, if all these unfolding ranks meet the bounds, choose an orthonormal basis for the column space at a leaf cut, contract its transpose into the tensor, and absorb the resulting index at the neighbor. Every remaining cut has undergone a linear map on one side, so its rank cannot increase. Induction, undoing the contractions by the saved bases, gives a network. The zero tensor is immediate. The rank tests are closed by vanishing minors, and minimization can be restricted to a closed bounded ball, so an optimum exists.

During approximation the active tensor is $B$ and a pendant cut is an unfolding with the current leaf space on the left. To remove the leaf choose an isometry $U$ into that space with at most the allowed number of columns. Store $U$, apply $U^\top$ on this mode and group the compressed index into the neighbor. This operation is a contraction in Frobenius norm. Apply the same operations conceptually to an optimal $Y$ to obtain $Z$. Then
$\|B-Z\|_F^2\le E$ and $Z$ is feasible for every surviving cut. This holds for every sequence of earlier choices, including data-dependent ones.

A single step incurs $\|(I-UU^\top)B\|_F^2$. This loss is orthogonal to the lift by $U$ of every subsequent error, so the final squared loss is exactly the sum of step losses. Reversing the stored isometries gives cores of the specified ranks. A single ordinary truncated SVD costs at most $\|B-Z\|_F^2$, by optimality of the leading singular subspace. Indeed a rank-$r$ projection captures a weighted sum of squared singular values with weights in $[0,1]$ summing to at most $r$, maximized by keeping the largest $r$.

## Pair algorithm

Choose two distinct leaves on a tree with at least two edges. Their edges differ and their vertices are not adjacent, even when they have the same neighbor. Write $r$ for the first capacity, $d$ for its current physical dimension and $s$ for the second capacity. If $d\le r$, keep the first mode intact and use a standard SVD on the second. Otherwise do the following.

1. Unfold $B$ at the first leaf. Compute its left singular vectors in descending order, using any orthonormal choices at ties. Set $t=r+1$.
2. For each $i=1,\ldots,t$, keep precisely the first $t$ vectors except vector $i$. Contract with this basis and compute a best rank-at-most-$s$ left subspace at the second leaf of the compressed tensor.
3. Choose the candidate of smallest combined squared loss, store both isometries and continue on the smaller tree. The choices in discarded branches are never revisited.

All but one of the tested subspaces are single swaps with the first omitted vector. The algorithm does not know $Z$ or the optimal error. A final unpaired edge uses the usual SVD.

## Proof of the pair bound

Write $F=\|B-Z\|_F^2$ for any feasible comparator at these two cuts, and $M$ for the first unfolding of $B$. In the left singular basis its rows are $\sqrt{\lambda_i}v_i^\top$ with $\lambda_1\ge\cdots\ge\lambda_d\ge0$. Use right singular vectors only for positive singular values. Let $Q$ project onto the row space of the first unfolding of $Z$ and put

$$
 d_i=1-\|Qv_i\|^2
 \quad(\lambda_i>0),\qquad d_i=1\quad(\lambda_i=0).
$$

The symbol $d_i$ is a deficit, not a dimension. Bessel's inequality gives $\sum_i(1-d_i)\le r$. The squared residual in row $i$ is at least $\lambda_i d_i$, since the corresponding row of $Z$ lies in the range of $Q$. This avoids any assumption that the comparator is diagonal in the chosen basis.

Put $a=\lambda_t$, $T=\sum_{i\ge t}\lambda_i$, $D=F-T$, and define

$$
 x=\sum_{i\le t}d_i,\quad b=\sum_{i>t}\lambda_i d_i,\quad
 \delta_i=\lambda_i-a\ (i\le t),\quad
 h=\max_{i\le t}(\lambda_i d_i-\delta_i).
$$

Then $x\ge1$, $h\ge0$ by index $t$, and $\sum_{i>t}(1-d_i)\le x-1$. Consequently

$$
 T\le ax+b,\qquad
 F\ge ax+b+\sum_{i\le t}\delta_i d_i,\qquad
 D\ge\sum_{i\le t}\delta_i d_i\ge0. \tag{2}
$$

For choice $i$, the first cost is $T+\delta_i$. The second SVD costs at most the squared residual of the compressed comparator, whose second cut rank is still at most $s$. This is at most $F-b-\lambda_i d_i$ by subtraction of the discarded residual rows. Thus the best pair costs at most

$$
 T+F-b-h=2F-(D+b+h). \tag{3}
$$

The key estimate is

$$
 ax\le t h+(t-1)D. \tag{4}
$$

It is immediate if $ax\le t h$. Otherwise $h<a$, and every $d_i$ in the first $t$ rows is strictly less than one, since a unit deficit would force $h\ge a$. By definition of $h$,
$\lambda_i(1-d_i)\ge a-h$. Multiplying the implied lower bound for $\delta_i$ by $d_i$ and summing gives

$$
 D\ge(a-h)\sum_{i\le t}\frac{d_i}{1-d_i}-ax
 \ge (a-h)\frac{tx}{t-x}-ax
 = \frac{x(ax-th)}{t-x}
 \ge \frac{ax-th}{t-1}.
$$

The middle inequality is Cauchy applied to $\sum 1/(1-d_i)$ and the last uses $x\ge1$. This proves (4), including the degenerate $a=0$ case via the first branch. Combining (2) and (4),

$$
 F=T+D\le ax+b+D\le t(h+D)+b\le t(h+D+b).
$$

Equation (3) gives the promised $(2-1/t)F$. When $d\le r$ the cost is at most $F$, which suffices. Summing over the pairs and the possible remaining edge proves (1).

If the original tensor has $N$ entries, every active tensor has at most $N$ entries. Each pair tests at most $N$ candidates, each using polynomial-size dense SVDs and contractions. For example $O(mN^4)$ arithmetic operations suffice with cubic full SVDs. Excessive capacities can be clipped to the available dimensions. The number of branches is additive across rounds.

## Sharp check for the local choice

Take $t=r+1\ge2$, and the three-mode tensor $\sum_{j=1}^t e_j\otimes e_j\otimes e_j$, with the first and second modes the two leaves of capacities $r$. Its optimum squared loss is one by either leaf and by deleting one summand. A valid tied first basis can have all entries of modulus $1/\sqrt t$ when $t$ is a power of two, by the recursively doubled Hadamard matrix. Every candidate then discards one unit of energy. The second Gram matrix is $(1-1/t)I$ since the center vectors are orthogonal. Every second truncation costs $1-1/t$. Thus the pair estimate is sharp for this allowed basis and order. The proof never needs a favorable tie rule. This example alone gives no hardness result.

## Polynomial bit implementation of Theorem 1

This section makes the strict gap independent of an ideal exact-SVD primitive. Clear denominators of the rational input and rescale the answer at the end. Use an integer $H\ge\max(1,\|A\|_F)$ of polynomial bit length, for instance one plus the sum of absolute entries. Test all original cut ranks by rational elimination. If feasible, return $A$ exactly. A rational network can also be extracted by selecting independent rows at each leaf unfolding, expressing other rows through them by minor ratios, and passing only selected rows to the remaining tree. Those rows remain original entries.

Otherwise some unfolding has rank at least $q=r_e+1$. A nonzero integer $q$-minor has magnitude at least one, at most the product of the first $q$ singular values (apply the SVD on alternating $q$-fold products, where the diagonal entries are the $q$-fold products of singular values and orthogonal factors remain orthogonal). Hence $\sqrt E\ge H^{-(q-1)}\ge H^{-N}=:\ell$. Use

$$
 \rho=\ell/(100p(N+1)).
$$

For each matrix SVD use rational orthogonal factors giving a sorted rectangular diagonalization of a matrix within Frobenius distance $\rho$ of the actual one. The factors act on the actual data. For a single SVD this costs at most $\sqrt F+2\rho$ in unsquared norm, by the triangle inequality for the projected residual and comparison to $Z$ on the nearby input.

For a pair, the first basis is exact for some nearby $B'$. On $B'$ the candidate list therefore admits combined norm loss at most $\sqrt c(\sqrt F+\rho)$, where $c=2-1/t$. The loss for any fixed two retained subspaces is the norm of an orthogonal residual, hence changes by at most $\rho$ on transferring back to $B$. For that same first candidate, optimizing the second cut approximately on the actual compressed tensor adds at most $2\rho$ in second residual norm, hence also at most $2\rho$ in combined norm by the Euclidean triangle inequality. Taking the best actual cost gives at most $\sqrt{cE}+5\rho$. The same estimate applies to a free first cut using $c=1$, and to singles. Squaring adds at most $40\sqrt E\rho$ beyond $cE$ per round. Total excess is at most $0.4 E/(N+1)$. Every pair saves at least $E/(N+1)$ before this excess, using the full saving $E$ on a free first cut. Thus at least half the sum of savings in (1) remains.

Here are construction details for the rational factors. In an $a_0$ by $b_0$ matrix of norm at most $H$, let $J=a_0b_0$ and let $W$ be the sum of squares outside its rectangular diagonal. While $W>\rho^2$, select a largest off-diagonal entry $(i,j)$. Use rows and columns indexed by $i,j$ that exist in their respective ranges. This gives a two-by-two, two-by-one or one-by-two block. Its exact orthogonal diagonalization puts all energy on valid diagonal positions. Approximate each orthogonal factor by an exactly orthogonal rational factor within operator distance $\rho/(8HJ)$. The resulting block has off-diagonal norm at most $\rho/(4J)$. No diagonal entry outside the block changes and the full norm is preserved. Thus $W$ decreases by at least $W/J-\rho^2/(16J^2)\ge W/(2J)$. After $O(J\log(2H/\rho))$ steps only the diagonal need be kept. Permute both axes on paired indices, and change signs to sort the nonnegative values. The products of the rotations give the claimed factors.

For clarity, these small rotations need only polynomial bit work. For a two-by-two block compute a top eigenvector of its right Gram matrix by the quadratic formula. If the eigenvalues coincide take the first coordinate, otherwise use a nonzero row of the Gram matrix minus its smaller eigenvalue times identity and normalize. Normalize its image for the left vector and complete both by perpendiculars. Zero blocks and single-column or single-row blocks use identity or direct normalization. Signs on the diagonal are immaterial. A unit vector $(u,v)$ can be negated to make $u\ge0$. Round $z=v/(1+u)$ to a dyadic within $\rho/(32HJ)$ and use $((1-z^2)/(1+z^2),2z/(1+z^2))$, restoring the sign. This parametrization has speed at most two and perpendicular completion preserves the rotation error in operator norm. The dyadic is obtained by bisection on $[-1,1]$. Comparisons of the fixed-depth radical expressions are exact by clearing positive denominators and recursively comparing $a+b\sqrt c$ with zero by signs and squaring in opposite-sign cases. There are only constantly many nested radicals for each block. Each rational rotation has $O(\log(2HJ/\rho))$ bits per entry, independent of the accumulated denominators. A common denominator grows by at most the product of the rotation denominators, across polynomially many rotations and contractions. Numerators are controlled by that denominator and the norm bound. This proves polynomial bit complexity, including exact comparisons of candidate losses.

## Conditional barrier for rank-independent guarantees

Use [Raghavendra, Steurer and Tulsiani, Problem 5.3 and Hypothesis 5.4](https://arxiv.org/pdf/1011.2586#page=14), in the regular undirected graph formulation. Explicitly, assume for arbitrarily small fixed $\eta>0$ there is a fixed $\delta\in(0,1)$ for which the following promise is NP-hard on regular graphs with $n$ vertices, degree $D_0>0$, and $k=\delta n$ integral. Write $P$ for the symmetric transition matrix. In YES some $k$-set $S$ has $1_S^\top P1_S\ge(1-\eta)k$. In NO every $k$-set has $1_S^\top P1_S\le\eta k$. Use unweighted graphs, with explicit edge multiplicities also allowed. The trivial bounded sizes with $k<2$ can be solved directly.

**A sampling gap.** Draw $v$ uniformly and independently conditional on $v$ draw $p$ neighbors $u_1,\ldots,u_p$ with replacement. Each marginal is uniform. Consider the minimum probability that at least one $u_j$ belongs to its prescribed $k$-set $S_j$.

* In YES take every $S_j=S$. Charge the event $v\in S$ once, and each crossing $v\notin S,u_j\in S$ separately. The probability is at most $(1+p\eta)\delta$.
* In NO any $k$-sets $S,T$ have $1_T^\top P1_S\le6\eta k$. Indeed take a uniform $k$-subset of their union. Every ordered pair of distinct elements survives with probability at least $k(k-1)/(2k(2k-1))\ge1/6$, and loops survive with even larger probability. Apply the NO bound in expectation and nonnegativity. The same bilinear bound holds for fractional indicators in $[0,1]^n$ of sum $k$, since a linear functional is maximized at the indicator of its largest $k$ coordinates. In particular $P1_T$ is such a fractional indicator. Pairwise event probabilities are therefore at most $(P1_T)^\top P1_S/n\le6\eta\delta$. Subtracting pair intersections from the sum of marginals gives a union probability at least $(p-6\binom p2\eta)\delta$.

The lower bound holds for arbitrary different sets on the different modes. More generally the same pair bound applies to fractional functions $f,g$ of sum $k$ since $Pf$ is again such a function.

**Indexed star.** Make one distinct center coordinate for each of the $M=nD_0^p$ equally likely samples, including neighbor labels. In that slice place the unit product $e_{u_1}\otimes\cdots\otimes e_{u_p}$. Give all $p$ leaf edges rank $n-k$. For fixed retained leaf subspaces, projecting each slice is optimal since the center coefficients are unrestricted. With retained orthoprojectors $U_j$ the captured fraction is

$$
 \frac1M\sum_{\text{samples}}\prod_{j=1}^p (U_j)_{u_j u_j}.
$$

Each diagonal lies in the unit cube of sum $n-k$ after padding. Holding all other factors fixed, replacing it by a maximizing coordinate indicator can only increase capture, and this indicator is itself a projector diagonal. Repeating leaves a coordinate solution. Consequently the optimum loss divided by $M$ equals exactly the minimum union probability above. No promise about coordinate-aligned optimal factors was needed.

For $0<\epsilon<p-1$ choose $\eta<\epsilon/(8p^2)$. Then
$(p-\epsilon)(1+p\eta)<p-6\binom p2\eta$.
Thresholding the returned normalized loss would decide the promise in polynomial time, since $p$ is fixed, the dense dimensions are polynomial, and feasible outputs cannot beat the NO optimum. This establishes Theorem 2 for the indexed star. The same gap excludes expected guarantees for polynomial bit randomized algorithms under the additional assumption $\mathrm{NP}\not\subseteq\mathrm{BPP}$, by Markov's inequality and a constant number of independent repetitions with a threshold strictly inside the gap.

**Ordinary Tucker for $p\ge5$.** We can remove the sample mode while preserving every one-mode and two-mode marginal needed for the gap. Number the samples $w=0,\ldots,M-1$, set $q=p!M+1$, and use residue arithmetic modulo $q$. For each sample and every $\alpha,\beta$ modulo $q$, place a one at the $p$ coordinates

$$
 (u_j,\ \alpha+\beta j+w j^2\bmod q),\qquad 1\le j\le p.
$$

All other entries are zero. Any three tags recover $\alpha,\beta,w$ since the Vandermonde determinant is a product of differences that are units modulo $q$. Thus positions are distinct. Conditional on $w$, any two tags are independent and uniform, by the two-by-two linear system in $\alpha,\beta$. This is a polynomial-size binary tensor for fixed $p$. Set all Tucker ranks to $(n-k)q$.

Let $F_j$ now be the dropped orthoprojector of rank $kq$ on mode $j$. For any product of one or two such projectors the normalized quadratic form on the tensor equals its average diagonal entry over the constructed positions. Indeed the remaining at least three modes carry identity and hence force the two positions in the inner product to be identical. Define $f_j(u)$ as the mean of the dropped diagonal over tags at vertex $u$. It lies in $[0,1]$ and sums to $k$. The single loss fractions equal $\delta$ and the double-loss fractions equal $(Pf_i)^\top Pf_j/n\le6\eta\delta$ in NO. The commuting projectors satisfy
$I-\prod_j(I-F_j)\succeq\sum_j F_j-\sum_{i<j}F_iF_j$
by checking joint eigenvalues with $b$ dropped modes, where $1_{b>0}\ge b-\binom b2$. Thus the same NO bound holds even for fully rotated factors. In YES drop all tags of vertices in $S$ on each mode and use the union upper bound. This proves the asserted Tucker extension.

## HSS companion result. A hidden sibling level does not force more queries

The [RE-01](https://raw.githubusercontent.com/ajt60gaibb/OpenProblemsInNLA/main/randomized-and-low-rank-approximation/RE-01/README.md) and [RE-02](https://raw.githubusercontent.com/ajt60gaibb/OpenProblemsInNLA/main/randomized-and-low-rank-approximation/RE-02/README.md) definitions impose both complementary cut ranks at every nonroot node of the perfect binary tree on $N=2^{L+1}k$ coordinates, with leaves of size $2k$ and unrestricted leaf diagonals. [Amsel et al., Theorems 6, 12, 13 and Section 4.4](https://arxiv.org/html/2505.16937v2) give the depth-dependent benchmark and discuss sketch reuse. Their lower bound concerns their greedy algorithm.

Let $\mathcal U$ be the union over levels $d=1,\ldots,L$ of the following models. A matrix is $D+H$ where $D$ is arbitrary on leaf diagonals and zero elsewhere, and $H$ is supported on all ordered sibling rectangles at level $d$, each block of rank at most $k$. Each model is HSS. Above $d$ the cuts see zero, and at or below $d$ each cut sees at most a restriction of one block in each direction.

**Theorem 3.** In the RE-02 query model a polynomial arithmetic algorithm using at most $421k$ products returns $B\in\mathcal U$ with

$$
 \mathbb E\|A-B\|_F^2\le 18216 L \min_{C\in\mathcal U}\|A-C\|_F^2. \tag{5}
$$

In fact (5) holds relative to the squared noise of every fixed decomposition $A=D+H+G$ as above. No probabilistic noise model, support knowledge, or scale bounds are needed. This rules out a lower bound based only on the ratio to that noise energy on a single unknown level. To infer a guarantee relative to HSS optimum one still needs comparability of the two benchmarks.

**Block sketch lemma.** Let $M=T+N_0$ have equally many row and column groups paired by a fixed bijection, possibly after restricting to a rectangular submatrix. The only nonzero blocks of $T$ are paired, of rank at most $2k$. Use independent standard Gaussian matrices $\Omega,\Psi$ with $s=4k+1$ and $u=2s+1$ columns respectively. For each pair $(I,J)$ let $Q_I$ be an orthonormal basis for the columns of $(M\Omega)_I$. Extend it by zeros to all rows as $Q$. On column group $J$ return

$$
 \widehat M_{:,J}=Q(\Psi^\top Q)^\dagger(\Psi^\top M)_{:,J}.
$$

Zero-dimensional bases return zero. Then $\mathbb E\|M-\widehat M\|_F^2\le8\|N_0\|_F^2$.

For verification, if $W$ is a standard Gaussian $a$ by $b$ matrix with $b>a+1$, then $\mathbb E\|W^\dagger\|_F^2=a/(b-a-1)$. Indeed the trace of $(WW^\top)^{-1}$ is the sum of reciprocals of squared distances of each row to the span of the others by the Schur complement. These distances squared have the chi-square law with $b-a+1$ degrees of freedom by rotational invariance. The Gaussian radial density, proportional to $x^{h/2-1}e^{-x/2}$ for squared radius in dimension $h$, gives inverse moments $1/(h-2)$ and $1/((h-2)(h-4))$ for $h>2,4$ respectively by integration by parts. The first two positive moments are $h,h(h+2)$.

Take an orthonormal right basis $V$ for $T_{I,:}$ of dimension $a\le2k$. The matrix $(M\Omega)_I(V^\top\Omega)^\dagger V^\top$ differs from $T_{I,:}$ by $(N_0)_{I,:}\Omega(V^\top\Omega)^\dagger V^\top$ almost surely. Its expected squared difference is

$$
 \|(N_0)_{I,:}V\|_F^2+
 \frac a{s-a-1}\|(N_0)_{I,:}(I-VV^\top)\|_F^2
 \le\|(N_0)_{I,:}\|_F^2.
$$

This follows by splitting the Gaussian in the $V$ space and its orthogonal complement, conditioning on the former and using zero mean and unit variance on the latter. Thus the sum over pairs of squared projection errors on $T_{:,J}$ has expectation at most $\|N_0\|_F^2$. For $M_{:,J}$ the sum is at most $4\|N_0\|_F^2$ in expectation by the squared triangle inequality. Conditional on $Q$, writing $M_{:,J}=QQ^\top M_{:,J}+R_J$, regression adds an error orthogonal to $R_J$ of expected squared norm $\dim(Q)/(u-\dim(Q)-1)\cdot\|R_J\|_F^2\le\|R_J\|_F^2$ by the same calculation with $\Psi$. Summation proves the lemma. The calculation requires no independence between groups. Exceptional singular cases use the pseudoinverse as defined and consume the same budget.

**Finding a level.** Take eight independent diagonal matrices $Z_a$, each with one independent standard Gaussian scalar repeated on each leaf. Put $C_a=[Z_a,A]=Z_aA-AZ_a$. Each product or transpose product with $C_a$ costs two oracle products with $A$ or its transpose. The leaf diagonal vanishes identically. On the true level $d$, $[Z_a,H]$ has rank at most $2k$ per paired block by subadditivity. Run the block sketch on $C_a$ for each level using exactly the same two sketches across levels. Write $\widehat C_{a,j}$ for the candidates, $R_j$ for the vertical stack of $C_a-\widehat C_{a,j}$, $g^2=\sum_a\|[Z_a,G]\|_F^2$, and $h^2=\sum_a\|[Z_a,H]\|_F^2$. Conditional on the tags, $\mathbb E\|R_d\|_F^2\le8g^2$.

Independently draw a standard Gaussian matrix $W$ with eight columns. Choose $j_*$ minimizing $\|R_j W\|_F^2$, breaking ties by index. For fixed nonzero $R$, the variable $\|RW\|_F^2/\|R\|_F^2$ is a convex combination of chi-squares with eight degrees of freedom by SVD. Its second moment is at most 80 and its inverse second moment at most $1/24$ by convexity. For each candidate with nonzero residual, on its selection event

$$
 \|R_j\|_F^2\le
 \|R_d W\|_F^2\,\frac{\|R_j\|_F^2}{\|R_j W\|_F^2}.
$$

Cauchy gives conditional expected selected loss at most $2L\|R_d\|_F^2$ after summing, since $\sqrt{80/24}<2$. A zero residual costs nothing and if $R_d=0$ a zero residual is selected almost surely. No independence of the ratios is used.

Distinct sibling levels have disjoint support. If $j_*\ne d$, restriction to the true support gives $h^2\le2\|R_{j_*}\|_F^2+2g^2$. Consequently conditional on tags the expectation of $1_{j_*\ne d}h^2$ is at most $(32L+2)g^2$. For $H\ne0$, $h^2/(2\|H\|_F^2)$ is a convex combination of chi-squares with eight degrees of freedom, because a difference of two distinct leaf tags has variance two. The analogous expression for $G$ permits extra weight on zero for same-leaf entries. Thus Cauchy and the same moments yield
$\mathbb E[g^2\|H\|_F^2/h^2]\le2\|G\|_F^2$, with no independence assumption on the tag differences. This avoids dividing individual entries by small random numbers. It follows that

$$
 \mathbb E[1_{j_*\ne d}\|H\|_F^2]\le68L\|G\|_F^2.
$$

This also holds for zero $H$.

**Reconstruction.** Conditional on the choice, take $H_0=H$ if correct and zero otherwise. Then $A=D+H_0+N_1$ with $\mathbb E\|N_1\|_F^2\le2(1+68L)\|G\|_F^2$. Use fresh block sketches on the submatrix from all left siblings to all right siblings at the chosen depth and separately on the reverse orientation. Restricting input and output vectors realizes these oracles and removes $D$. Truncate each estimated paired block to rank $k$, obtaining $\widehat H$ supported only there. On each orientation with input $M$ and untruncated estimate $\widehat M$, the residual norm after truncation is at most $2\|M-\widehat M\|_F+\|M-H_0\|_F$ by best approximation of the estimate on its paired blocks. Squaring and using the lemma gives a factor $8\cdot8+2=66$ times noise energy. On the remaining entries of $A-D$ there is only noise, so conditionally
$\mathbb E\|A-D-\widehat H\|_F^2\le66\|N_1\|_F^2$.

Finally take $4k+1$ fresh Gaussian columns $\Omega'$ and fit each leaf diagonal by
$\widehat D_{I,I}=((A-\widehat H)\Omega')_I(\Omega'_I)^\dagger$.
Each fitted block equals the actual residual diagonal plus regression noise of expected squared norm at most the off-leaf row energy, by the Gaussian identity above. Keeping the off-leaf error gives at most twice that energy in total. Output $\widehat D+\widehat H$. The bound is $132\cdot2(1+68L)\le18216L$ times squared noise. The first phase uses at most $8\cdot2(s+u+8)\le384k$ products, the second $2(s+u)+4k+1\le37k$. Every operation is a polynomial-size matrix operation.

## Scope and limits

The tree result addresses strict inequality under the necessary positive-error and at-least-two-edge conditions. The reduction concerns worst-case ranks, and gives no unconditional impossibility result. The HSS companion theorem leaves RE-01 and unrestricted RE-02 open. In particular a matrix can be exactly HSS with nonzero sibling rectangles on several levels and positive distance to the single-level union. Such a matrix defeats any attempt to replace the benchmark in (5) by HSS distance without further work.

Run `python3 -B verify.py` here. The exact finite calculations check examples and intermediate inequalities. The general theorems follow from the arguments above. No finite replay certifies a complexity assumption or proves a universal Gaussian expectation.
