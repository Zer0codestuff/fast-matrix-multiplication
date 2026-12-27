# TR-05. Divergence in perfect formats, in bounded ranks and under a mode splitting criterion

**Status: partial proof.** Write $N=\prod_j n_j$, $m=\sum_j(n_j-1)$, $s=m+1$ and $D=rs$. Throughout, $d\ge3$, $n_j\ge2$ and $r\ge2$. Assume generic complex identifiability at rank $r$ in the original format, in the sense of [TR-05](https://raw.githubusercontent.com/ajt60gaibb/OpenProblemsInNLA/main/tensor-computations/TR-05/README.md). In particular the general point of the affine complex secant cone has exact rank $r$ and a unique unordered decomposition. Use Frobenius metrics and the Gaussian weighted induced volume of that problem.

**Result.** The ordinary mean condition number is infinite whenever **any** of the following holds.

1. $D=N$, including any yet unclassified identifiable perfect format.
2. $r\le\max_j n_j$.
3. For one mode of size $n$, put $M=N/n$, $h=m-(n-1)$ and $k=\lceil r/n\rceil$. Suppose $kh+r\le M$ and the remaining format has independent affine tangent spaces at $k$ general nonzero rank-one points (their sum has dimension $k(h+1)$).
4. $r\le25$, with no bound on $d$ or the mode sizes, or $N\le512$, with no extra rank restriction. These are computer-assisted statements using the accompanying standard-library verifier.
5. More generally the rank test (1) below passes, including by inheritance from a smaller format or a larger rank as specified below.

The angular mean is finite under the sole original hypothesis. This is already known, see [Colbrook's solution of TR-06 and the formal verification record](https://raw.githubusercontent.com/ajt60gaibb/OpenProblemsInNLA/main/tensor-computations/TR-06/README.md). Section 1 gives the short graph argument for completeness.

The results do not prove the conjecture in every remaining subgeneric format. Neither a counterexample nor a universal argument for the missing rank test is supplied.

## 1. Measure and regular points

[BBV, arXiv:1903.05527v2](https://arxiv.org/pdf/1903.05527), Assumption 1, imposes original-format generic complex identifiability. The **extra** hypotheses of Theorem 1.6 (Theorem 2 in the [journal version](https://doi.org/10.1007/s10208-022-09551-1)) are $n_j\ge3$ for all modes and generic complex identifiability at rank $r-2$ after subtracting two from every mode. In Appendix B, proof of Lemma 4.3, the authors first choose a regular tuple in that smaller format. Its positive tangent volume and positive volumes of products omitting a factor give a positive constant. Embedding the tuple in complements of the two-dimensional mode spans gives the uniform bound needed to add the other summands. Their rank-two proof in Section 3 instead pulls the integral back and bounds the product of all but the last singular value on a nearly cancelling angular region. We use ordered pullback for all ranks. BBV defines its Gaussian constant in the Gaussian Identifiable Tensors definition. The next argument independently proves its required bounds.

Let $S$ be the nonzero real rank-one cone, with complex analogue $S_{\mathbb C}$. Both have charts
$$
(\lambda,x)\longmapsto \lambda F(x),\qquad
 F(x)=\bigotimes_{j=1}^d(e_0+x_j),\qquad x_j\in\langle e_1,\ldots,e_{n_j-1}\rangle,
$$
up to changes of basis, with $\lambda\ne0$. Indeed one recovers $\lambda$ and then each $x_j$ from the pivot and one-index entries. The complex cone without its vertex is smooth irreducible of dimension $s$. Its $r$-fold product maps under addition $\Phi$ dominantly to its irreducible image closure $Y$. By generic uniqueness the general ordered fiber has $r!$ points, so $\dim Y=D\le N$ by the fiber dimension theorem. In characteristic zero the differential has full rank generically (equivalently the coordinate functions have transcendence degree $D$ and generic Jacobian rank $D$). The critical set has dimension at most $D-1$, as does the closure of its image. Remove that closure, the singular locus of $Y$, the smaller secant cone, and the proper exceptional sets for existence and uniqueness. This gives a nonempty conjugation-invariant Zariski open $U\subset Y$ after intersecting with its conjugate.

In real parameter charts the omitted preimage is null. A nonzero polynomial cutting out a proper preimage remains nonzero on each dense chart, and its real zero set is null by induction and Fubini. This also proves real Zariski density. At a real tuple over $U$, real addition is a local diffeomorphism to the smooth $D$-dimensional real locus by the inverse function theorem. Thus $M=U(\mathbb R)\cap\Phi(S^r)$ is nonempty, relatively open, and has exactly $r!$ ordered inverse branches locally. The omitted real inputs have $D$-volume zero since a real algebraic set has real dimension at most its complex dimension. This gives the same integrals as the specified $M_r$.

Here is a useful volume bound. A smooth semialgebraic $D$-manifold in a box of radius $R$ has induced volume at most $C R^D$ for a fixed semialgebraic manifold intersected with these boxes. Indeed the sum of absolute coordinate $D$-projection Jacobians is at least one by Cauchy-Binet. On the regular part of each projection its fibers are discrete semialgebraic sets with a uniform cardinality bound by semialgebraic cell decomposition. Apply the area formula there, with zero contribution from the critical part. This proves the bound, and summing over shells gives $0<Z<\infty$ for $M$. All sets here are semialgebraic by polynomial parametrization and real quantifier elimination.

Apply the same bound to the graph over $M$ containing all ordered tuples of normalized summands. Locally it is a disjoint union of smooth graphs because the summands of a minimal decomposition are pairwise nonproportional. Its output coordinates are bounded by one. The local volume factor for derivative $B=D(p^{\times r}\circ\Psi)$ is $\sqrt{\det(I+B^*B)}\ge\|B\|_2$. Hence Gaussian summation on the graph gives finite angular mean, also for $r=2$.

## 2. A collision criterion and its real integral

In the chart above take a direction $v\in\mathbb R^m$ and other nonzero real rank-one points $b_3,\ldots,b_r$. Denote by $T_b$ any basis matrix of the affine cone tangent at $b$. For $x=0$ (or any chart center), ask for
$$
\operatorname{rank}
 [\,F(x),DF(x),T_{b_3},\ldots,T_{b_r},D^2F(x)[v,-]\,]=D-1. \tag{1}
$$
This is the differential rank of the parametrization $cF(x)+DF(x)v+\sum b_i$ since terms $cDF(x)$ can be subtracted. Only the displayed contraction of the second derivative is needed. The entire second osculating space would give a different test. The stronger version adds the column $C=[z^3]F(x+zv)$ and asks for rank $D$. A complex witness gives a real one by polynomial nonvanishing. All witness conditions persist in a real box of positive volume.

For any ordered real tuple over $U$, in orthonormal tangent bases let $\sigma_1\ge\cdots\ge\sigma_D>0$ denote the singular values of addition. Then $\kappa=1/\sigma_D$ and its product with the volume Jacobian is $q=\prod_{j<D}\sigma_j$. Integrating on any open tube in $S^r$ over $U$ bounds the original unnormalized integral below by $1/r!$ times the pulled back integral of $q\exp(-\|\Phi\|^2/2)$. This follows from the area formula on a countable cover by local diffeomorphisms, with disjoint measurable refinements. No global branch or injective tube is necessary.

Use parameters $t>0,x,v,c,b_3,\ldots,b_r$ and put
$$
a_1=t^{-1}F(x+tv),\quad a_2=(c-t^{-1})F(x-tv),\quad a_i=b_i\ (i\ge3).
$$
Choose bounded open parameter boxes with compact closures about the witness and $0<t<\epsilon$, so $|ct|<1/2$. This gives a full-dimensional open tube with one-to-one coordinates. Recover $t$ from the first pivot, then $c$ from both pivots, and $x,v$ from the average and scaled difference of chart coordinates. Its sum is bounded by the mean value theorem. The cone volume is $|\lambda|^m J(x)\,d\lambda\,dx$ with $J$ continuous and positive, by taking the Gram determinant of $[F,DF]$. The two pivot variables have absolute Jacobian $t^{-2}$ in $(t,c)$ and the two direction variables have Jacobian $(2t)^m$ at fixed $t$. The total volume density is therefore comparable to $t^{-m-2}$, uniformly on the box in ordinary smooth coordinates for the other points.

For the singular values one may use the frames $F_\pm=F(x\pm tv)$ and $L_\pm=DF(x\pm tv)$ and smooth frames at the other points. The change to orthonormal frames and its inverse are uniformly bounded, since cone tangent spaces ignore nonzero scale. Write bars for half sums and $\Delta$ for half differences. Bounded invertible column operations give the blocks
$$
[\,\bar F,\bar L,T_{b_3},\ldots,T_{b_r},\Delta L,\Delta F-t\bar L v\,].
$$
The last two blocks equal $t(D^2F[v,-]+O(t^2))$ and $t^3(-2C+O(t^2))$ by Taylor expansion. Under (1), deleting the final column and dividing the preceding $m$ columns by $t$ gives a uniformly independent frame for sufficiently small boxes and $\epsilon$. Consequently $q\asymp t^m$. For the lower bound take the volume of these $D-1$ columns before division, and for the upper bound use the exterior power norm of the bounded frame times the diagonal of orders $0^{D-m-1},1^m,3$. Uniformly invertible column operations change exterior norms only by constant factors. Under the stronger test every ordered singular value is comparable to the indicated power of $t$, by the min-max principle applied to the full divided frame.

The excluded tuples form a null set even in the open tube. It follows that
$$
Z\,\mathbb E\kappa\ \ge\ c_0\int_0^\epsilon t^m t^{-m-2}\,dt=\infty.
$$
Under the stronger test the unweighted image volume density with multiplicities is comparable to $t^1$ and $\kappa\asymp t^{-3}$. The divergence comes from the source volume despite bounded singular values. No condition on the limiting tensor is needed. For example in $2\times2\times2$ the limit with $c=0$ and all $v_j=e_1$ has rank three. Its two matrix slices span the off-diagonal exchange matrix and the first diagonal unit, with only one rank-one line in this pencil. Two rank-one summands would require two such lines.

Conversely, if (1) fails identically then on any fixed compact box of these coordinates all $(D-1)$-minors in the transformed frame are $O(t^{m+2})$. Minors avoiding the final column lose the leading coefficient and the expansions after division are even. Those using it contain at least $m-1$ linear factors besides the cubic. Thus the fixed-box integral is finite in that case. Generic full rank for $t>0$ alone cannot justify this approach.

## 3. All identifiable perfect formats

Here $Y=\mathbb C^N$. We give an independent argument, requiring no collision rank computation.

For any real linear form $\ell$, the coefficients of
$$
P_\ell(A,z)=\prod_i(z-\ell(a_i)),\qquad
 R_{\ell,j}(A,z)=\sum_i(a_i)_j\prod_{k\ne i}(z-\ell(a_k))
$$
are rational functions of $A$ over the reals. Indeed the inclusion of function fields induced by addition has degree $r!$ by the general fiber count and separability. The $r!$ permutations give distinct automorphisms, so the fixed field is the input field. Reality follows by conjugation. Only a finite list of forms is needed to ensure a common domain for these formulas, by first treating the coefficients as polynomials in the entries of $\ell$. Shrink $U$ to remove the denominators of these finitely many rational functions.

There are open real balls in $U$ of both kinds, one with entirely real unordered decomposition, the other with one nonreal conjugate pair and the remaining summands real. For the latter, use two conjugate rank-one chart parameters and real remaining parameters. This real form of the parameter chart is Zariski dense since the change $(u,w)\mapsto(u+iw,u-iw)$ is complex invertible. One can avoid equal pair members and the exceptional set simultaneously. The invertible complex differential commutes with the respective real structures (conjugation with swap in the source), hence restricts to an isomorphism of their real forms. This proves the claimed openness. The same proof without a swap works in the first ball.

Join their centers by a segment and translate the segment by small vectors in the perpendicular hyperplane. Almost every such segment misses the smaller complex secant cone, whose real part has dimension at most $(r-1)s=N-s<N-1$, by projection onto that hyperplane. Each segment meets the complement of $U$ at only finitely many parameters since its endpoints lie in $U$. On each remaining interval the conjugation type is constant by local invertibility and uniqueness. Somewhere an all-real interval is followed by one of non-real type.

At their common endpoint $A_*$ the ordered real decompositions on the left must escape every bounded set. Otherwise a subsequence has a limit consisting of $r$ distinct, nonzero, pairwise nonproportional real summands, since $A_*$ avoids the smaller cone. Choose $\ell$ separating these summands. All coefficients above, restricted to the line, have finite subsequential limits and hence removable singularities there. The limiting $P_\ell$ has $r$ simple real roots, so these roots persist as simple real roots on both sides. For each root $z_i$ the coordinate formula
$$
(a_i)_j=R_{\ell,j}(A,z_i)/\partial_z P_\ell(A,z_i)
$$
then forces every summand to be real on the right, a contradiction.

Along the all-real interval the norm of the tuple is a smooth permutation-invariant function, with directional derivative bounded in absolute value by $\kappa$ at unit speed. Unbounded variation forces infinite line integral. Fubini over the positive-volume set of translates proves divergence since the Gaussian has a positive lower bound on this bounded cylinder and the induced volume is ordinary Lebesgue volume. This argument uses ambient open balls when $D=N$. For $D<N$ straight line segments need not lie on $Y$.

## 4. A mode splitting theorem

Write the tensor space as $A\otimes V$ with $\dim A=n$, $\dim V=M$. Write $y=G(z)$ for a Segre chart in the remaining factors of projective dimension $h$, $y'=DG(z)b$, $Q=[t^2]G(z+tb)$, $C_3=[t^3]G(z+tb)$. Use general $z,b$ and general other base points $y_3,\ldots,y_r$. Label the basis of $A$ by $e_1,\ldots,e_n$ in this section. Put the collision at $e_1\otimes y$ with chart path
$$
(e_1+te_2)\otimes G(z+tb).
$$
Use the other summands $e_j\otimes y_i$ by partitioning their indices into bins $I_j$. Give bins 1 and 2 one initial place each for the collision and distribute the remaining $r-2$ indices so the occupancies $t_j=|I_j|+\mathbf1_{j\le2}$ are at most $k=\lceil r/n\rceil$. This is possible since $nk\ge r$.

Suppose the hypotheses in result 3 hold. Define $H=\langle y,y',y_3,\ldots,y_r\rangle\subset V$. We claim $\dim H=r$ and in $V/H$ the following lists are independent, separately for each bin.

* For $j>2$ take all the $h$ chart derivatives at each point indexed by $I_j$.
* For $j=1,2$ take those same derivatives and also $DG(z)$ on a complementary basis to $b$ in $\mathbb R^h$, followed by $Q$.

Here are the details. Any $t\le k$ general affine tangent spaces of the base are independent, by deleting blocks. For an occupied bin $j>2$, first take these $t=t_j$ tangent spaces. Their span $W$ has dimension $t(h+1)$. The vector space $V/W$ has dimension at least $r-t\ge2$ by $th+r\le M$. The projected base spans this quotient since decomposable vectors span $V$. Its projective map cannot be constant, so a general point and its general first derivative are independent modulo $W$ (a rational map with zero differential generically is constant in characteristic zero). Add the remaining $r-t-2$ simple points independently, one by one, by spanning. This proves the assertion for that bin. An empty bin has no derivatives to check.

For a collision bin first take the $t=t_j$ tangent spaces including the one at $y$. We have $\dim W=t(h+1)$, leaving room for $r-t\ge1$ more vectors. The general $Q$ is nonzero modulo $W$. Indeed, fix the other $t-1$ general points and project away their tangent span. If the assertion failed, polarization would put all second derivatives of the projected chart in the span of its value and first derivatives at general $z$. This span has dimension $h+1$ and its differential as a Grassmannian map would vanish, since differentiating each spanning column gives a vector in the same span. It would be constant on an open chart ball, hence contain the whole projected base by polynomial identity. The quotient has dimension $M-(t-1)(h+1)>h+1$, contradicting spanning. Now add $Q$ and the remaining $r-t-1$ simple points independently. This gives exactly the claimed lists before passing to the quotient, including the $r$ generators of $H$. There are finitely many nonempty Zariski open conditions, so they hold simultaneously, also with real data.

In the stronger test of Section 2, the columns contain $A\otimes H$ after elementary operations. First-mode derivatives and the value give $A\otimes y$ and likewise $A\otimes y_i$ for ordinary points. The derivative along $b$ gives $e_1\otimes y'$ and the contracted second derivatives in the other first-mode coordinates give $e_j\otimes y'$ for $j\ge2$. These are $nr$ independent columns. Pass to $A\otimes(V/H)$. The remaining ordinary columns are precisely the derivatives in their respective bins. From the collision the remaining columns are
$$
e_1\otimes DG(z)u,\qquad
 e_2\otimes DG(z)u+e_1\otimes D^2G(z)[b,u],\qquad
 2e_1\otimes Q,\qquad
 e_2\otimes Q+e_1\otimes C_3,
$$
where $u$ runs over the complementary basis. In the third column we used $y'=0$ in the quotient. Project any relation first to bins $j\ge2$, then to bin 1. The independent lists force all coefficients to vanish. This proves the strong test with $nr+rh=D$ columns.

For $r\le n$, $k=1$ and $h+r\le M$ is automatic under the original hypothesis. Indeed full ordinary differential rank at general points $a_i\otimes y_i$ implies the $y_i$ are independent from the blocks $A\otimes y_i$. Modulo their combined span, the $h$ derivatives at any one $y_i$ tensored with $a_i$ must remain independent. Hence $M-r\ge h$. This proves result 2, including arbitrarily unbalanced admissible cases. As a concrete family outside the higher-rank BBV hypothesis, $2\times n\times n$ at $r=n\ge3$ is identifiable: after normalizing an invertible first slice to identity, a general second slice has simple spectrum and its spectral projectors determine the summands.

Result 3 also applies at unbounded ranks beyond the largest mode. For example take $2\times a\times a\times a$ with $a\ge3$ and $r=2a$. The base $2\times a\times a$ has independent tangents at two points by the disjoint coordinate neighborhoods of $000$ and $111$. Here $2(2a-1)+2a\le2a^2$. The conclusion in this example is conditional on original-format identifiability as throughout.

## 5. Exact computation and inheritance

**Monotonicity.** A strong witness stays strong on deleting ordinary summands. It also stays strong on increasing any one mode. Write that mode first and the other factors as in Section 4. In the old witness, write the collision point as $e_1\otimes y$ and its chart velocity as $a'\otimes y+e_1\otimes y'$. We may take $a'\ne0$ and $y'\ne0$ by openness. Changes to charts based at the point can also be avoided by using the basis whose first vector is the current pivot vector plus its chart offset, leaving the other basis vectors unchanged. The old columns include independent generators of $A\otimes\langle y,y',y_3,\ldots,y_r\rangle$ exactly as above, whether or not the other first-mode factors are coordinate vectors. Thus the $r$ base vectors are independent. For one added basis vector $e$ extend all old factors and the velocity by zero. The only new columns are $e$ tensored with those $r$ base vectors, in a direct complement to the old ambient space. To append a new mode, first regard it as a singleton. The required base vectors in this case are the old value, velocity and ordinary points, independent by the original column test. This proves the same argument for the first enlargement of a singleton. Permuting modes does not change rank.

**Two deterministic exclusions.** The following exceptions to the scans have no admissible ranks at the indicated values. These proofs avoid inferring defectivity from a failed modular trial.

* At $(2,2,a,a)$ and $r=2a-1$ the parameter dimension is $4a^2-1$. Two square flattenings pairing a binary factor with each of the two $a$-factors have determinant zero on the secant cone. Their determinant polynomials are irreducible since each is the ordinary generic matrix determinant (the singular matrices are the closure of products of rectangular matrices of inner size $2a-1$, with a simple determinant zero at corank one). They are distinct up to scalar: in indices $(i,j,k,l)$ the tensor $\delta_{i,j}\delta_{k,l}$ gives identity for both, but swapping the two entries of this identity permutation indexed by $(1,1)$ and $(2,2)$ as **columns** in the $(i,k)$ versus $(j,l)$ flattening gives an invertible permutation there and a zero row at $(i,l)=(1,1)$ in the other flattening. Thus their common zero locus has codimension at least two.
* At $(3,4,4)$ and $r=5$ the parameter dimension is 45. On the chart with invertible first slice, normalize the slices to $I,B,C$ by left multiplication, retaining the original first slice as 16 additional coordinates. The block matrix with rows $(0,I,B),(-I,0,C),(-B,-C,0)$ has rank at most 10, since each rank-one tensor contributes the Kronecker product of a skew three-by-three matrix with a rank-one matrix. Eliminating the first two blocks gives rank $8+\operatorname{rank}[B,C]$. The commutator map to the 15-dimensional traceless space is submersive when the common centralizer consists of scalars, by trace duality applied to its differential. This open set meets the secant cone: take $B$ diagonal with distinct entries and $C$ all ones, using four diagonal terms and one additional term. Matrices of rank at most two have dimension 12 by the invertible two-by-two pivot chart and irreducibility by rectangular factorization. Imposing trace zero reduces dimension by at least one, since trace is not identically zero there. Therefore the secant cone on this nonempty open set has dimension at most $16+32-(15-11)=44$. Irreducibility gives the same bound globally.

In particular $(3,3,3;4)$ and $(2,2,2,2;4)$ already fail $D\le N$. The other named examples must also be separated from questions of uniqueness. See [Chiantini, Ottaviani and Vannieuwenhoven, Theorem 1.1](https://arxiv.org/pdf/1403.4157) for their bounded subgeneric analysis and [Hauenstein et al.](https://arxiv.org/abs/1501.00090) for the perfect examples. The proof here uses no conjectural classification.

**Replay.** Run the adjacent file with

~~~sh
python3 -B verify.py
~~~

Both optimized modes are refused. The two scans use only the dimension bound, the two proved exclusions, result 2 and witness inheritance.

* For sorted formats $N\le512$, take $r=\lfloor N/s\rfloor$, subtracting one if the top value is an excluded rank. Whenever $r>\max n_j$, certify that rank and inherit down. There are 543 such maximal witnesses covering 5,456 pairs above the largest mode, without claiming every pair identifiable.
* For each $2\le r\le25$, only modes $2,\ldots,r-1$ remain after result 2. Recursively append sorted modes. Stop a branch at its first prefix of length at least three satisfying $D\le N$ and avoiding the two exclusions. This terminates since the product grows at least exponentially in length and the sum at most linearly for fixed $r$. Every remaining admissible format has a stopped prefix, possibly itself. Sort the stopped prefixes by product and discard any containing an already certified format after padding on the left with ones. Monotonicity proves coverage. The scan certifies 696 minimal witnesses, the largest with 966 entries.

For each witness choose $x=0$ and the first nonpivot unit direction in each mode. The support of the cubic column consists of exactly three excited factors all in that direction. Ordinary chart points have integer coordinates in $[0,126]$. A nonzero minor modulo 127 is a nonzero integer minor, hence certifies real rank. The seed loop is a deterministic search for witnesses, with failure stopping execution. The code checks the ranks after the ordinary blocks, the contracted second derivatives, and the cubic. Its packed elimination stores nonnegative 32-bit lanes. A lane before reduction is at most $127+126\cdot127N$ by one pivot addition per ambient coordinate. The assertion prevents any carry between lanes. After masking out seven low bits per lane the remaining part shifts right by seven without crossing lanes. Adding back the low bits implements reduction modulo $2^7-1$, with the loop bound given by the maximum of quotient plus remainder over the preceding interval. Both 0 and 127 represent zero. Named examples additionally use independent scalar modular elimination.

The polynomial coefficient check computes the even and odd leading terms row by row. For an entry of degree $k$ on the velocity line, the radial derivative times $t$ multiplies that entry by $k$. The odd residual therefore has multiplier $1-k$ in odd degrees and starts at degree three with multiplier $-2$. The full divided rank certifies the singular orders by Section 2, without estimating a singular value numerically. The exact shell integrals sum to $2^K-1$ on $[2^{-K},1]$. These finite calculations certify the algebraic hypotheses. The analytic implication and the unbounded limit are proved above.

## 6. What remains

The original conjecture still requires a general argument in the subgeneric range outside these criteria and the previously known BBV cases. In particular with $D<N$, $r>\max n_j$, and unbounded dimensions, the independent tangent spaces of $r$ distinct general points have not here been shown to imply (1) at a two-point collision. One cannot apply a smooth-projective tangential variety dimension theorem to the projection away from $r-2$ general tangent spaces without addressing the base locus and possible singularities. The finite scans do not settle this issue. The [problem repository](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/tensor-computations/TR-05/README.md) and [October 2026 status check](https://clopen.solutions/OP-00125/) record partial status. The literature search for this note found no later general resolution.
