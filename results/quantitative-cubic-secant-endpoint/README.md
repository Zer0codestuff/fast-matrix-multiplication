# An effective lower bound at twice the dimension for cubic secant equations

Over the complex numbers take the multiplicities $(1,1,1)$, $(2,1)$ or $(3)$, with one space of dimension at most $d$ per color. A pure point is the product of the indicated powers of one vector in each color. Write $\alpha_r$ for the least degree of a nonzero homogeneous equation of the closure of sums of $r$ pure points, with value infinity if there is none.

**Theorem.** There are absolute constants $c_0,c_1>0$ such that, for all sufficiently large $d$, in all three formats,
$$
 r\ge 2d-c_0 d/\log\log d
 \quad\Longrightarrow\quad
 \alpha_r\ge c_1 d\log\log d .
 \tag{1}
$$
In particular this gives a rate at $r=2d$. The constants and starting dimension in this proof are very unfavorable. For ordinary tensors and fixed ratios strictly above three, [a separate argument](../three-factor-secant-degrees-above-three-times-dimension/README.md) gives a power improvement.

This manuscript uses the exact signed model, normalized local coordinates and split-pair argument in Sections 3 to 6 of the [cubic manuscript](../cubic-secant-equation-threshold-and-directional-budgets/README.md), denoted by C, and the smoothed maximum from [the three-factor argument](../three-factor-secant-endpoint-and-compression-rank/README.md). We give the quantitative replacements for the limiting steps. Two points matter for the rate. A small singular tail gives a strict loss by an induction going to **half** the rank. Only a weighted error of order $1/K$ is needed for degrees up to $Kd$, even though the price per slot is of order $1/K^2$.

## 1. A stable rank estimate for a Gaussian matrix

Let $T=\sum z_i T_i$ with independent standard circular complex Gaussians ($\mathbb E|z_i|^2=1$), in arbitrary rectangular dimensions. Assume
$$
 D=\sum T_i T_i^*\le I,\qquad E=\sum T_i^* T_i\le I,\qquad
 t=\mathbb E\|T\|_F^2\le R
$$
for an integer $R\ge2$. Write $e_j(T)$ for the expected sum of squared singular values after the first $j$ and $a_j(T)$ for the **pointwise** sum of squared absolute $j$-minors. Thus $a_j$ is the elementary symmetric function on squared singular values. Wick expansion gives
$$
 \mathbb E\operatorname{tr}((TT^*)^2)=\operatorname{tr}D^2+\operatorname{tr}E^2\le2t,
 \qquad t\le\sqrt{2jt}+e_j(T)\le t/2+j+e_j(T).
 \tag{2}
$$
We also use $\mathbb E\|T\|_F^{2l}\le l! R^l$, by diagonalizing the Gaussian covariance and using convexity.

For homogeneous holomorphic polynomials $f,g$ on this Gaussian space,
$$
 \mathbb E |fg|^2\ge \mathbb E |f|^2\,\mathbb E |g|^2,\qquad
 \mathbb E(\|T\|_F^2 |f|^2)\le (\deg f+1)t\,\mathbb E|f|^2.
 \tag{3}
$$
For the first inequality in (3), write the coefficients as symmetric tensors. The Gaussian norm squared is degree factorial times squared tensor norm, by the monomial moments. In the permutation sum for the squared norm of the symmetrized product, permutations respecting both groups give the right side. Each exchanging $l$ indices between the groups gives a nonnegative term, the trace of the product of the two positive partial Gram matrices on $l$ indices (contract the unexchanged indices first). For the second inequality rotate each linear entry to a coordinate and use the same moments. Both arguments allow sums of squares by expansion.

Set $\delta_0=1/(100R)$. Recursively, for $1\le r\le R$, put
$$
 j=\lfloor r/2\rfloor,\quad u=\delta_j/(10^6 R)^2,\quad
 \delta_r=u^{1000r}.
$$
These thresholds decrease, with $\delta_r\le\delta_{r-1}/2$ and $\log(1/\delta_R)\le\exp(O(\log^2(2R)))$ by the halving recursion. We claim
$$
 e_r(T)\le\delta_r,\quad 1\le r\le R
 \quad\Longrightarrow\quad t\le2r-1+r/(10R).
 \tag{4}
$$

If $e_{r-1}\le1/4$ this follows from (2). Otherwise $\mathbb E\sigma_r(T)^2>1/5$. Hence an independent copy $Z$ has $\sigma_r(Z)\ge u$ and $\|Z\|_F\le u^{-2}$ with probability at least $u^3$, by Cauchy-Schwarz, the fourth moment and Markov. Put $v=u^{20r}$. We can fix such a $Z$ for which the expected squared distance of $Z+v e^{i\theta}T$ to rank at most $r$, averaged over $T$ and uniform angle, is at most $2\delta_r/u^3$. Indeed the unrestricted expectation equals $(1+v^2)e_r(T)$.

Use singular bases of $Z$, with leading $r$ by $r$ block $P$, and write
$$
 Z=\begin{pmatrix}P&0\\0&Z_0\end{pmatrix},\qquad
 T=\begin{pmatrix}A&B\\ C&G\end{pmatrix}.
$$
On $\mathcal D=\{\|T\|_F\le u^{-2}\}$ the Schur complement at complex argument $w$,
$$
 Z_0+wG-w^2 C(P+wA)^{-1}B,
$$
is analytic for $|w|\le v$. Its Frobenius norm on the circle is at most $10u^{-3}$ times the distance to rank $r$. In fact, if that distance is at least $u/4$, use the norm bound $2u^{-2}$ on the complement. Otherwise approximate by a nearest rank-$r$ matrix. Its leading block and the original one have inverse norm at most $2/u$, and both sets of off-diagonal blocks have norm at most $u/3$. Subtract the two Schur complements using the inverse difference formula, with the approximating complement zero.

Parseval on this circle, keeping coefficients one and two, gives
$$
 \mathbb E\,{\bf1}_{\mathcal D}(\|G\|_F^2+\|CP^{-1}B\|_F^2)
 \le 200 u^{-9}v^{-4}\delta_r\le u^{800r}.
$$
The fourth moment on the complement now gives $\mathbb E\|G\|_F^2\le u^{800r}+2R^2u^4\le1/(100R)$.

At least one of $B,C$ has $e_j\le\delta_j$. Indeed, otherwise set $l=j+1$. Both arms have at most $r$ singular values, so $\mathbb E\sigma_l^2>\delta_j/r$ for each. Jensen and (3) give
$$
 \mathbb E\,a_l(B)a_l(C)\ge(\delta_j/r)^{2l}.
$$
At least half this lower bound remains on $\mathcal D$ by the second estimate of (3) for degree $2l$ and Markov. But $2l>r$, so
$\|CP^{-1}B\|\ge\sigma_l(C)\sigma_l(B)/\|P\|$
in operator norm. When both values are positive intersect the inverse image under $P$ of the leading left $l$-space of $B$ with the leading right $l$-space of $C$, and lift a unit vector through $B$. Therefore on $\mathcal D$
$$
 a_l(B)a_l(C)\le 4^r u^{-8(l-1)-4}\|CP^{-1}B\|_F^2.
$$
The last two displays contradict the bound $u^{800r}$. If an arm has fewer than $l$ singular values its tail is already zero, so the argument includes empty arms.

The top rows and the first columns each cost at most $r$ in expected squared norm. Use the one leaving the small-tail arm and $G$ uncovered. Compressions retain both covariance bounds. For $r=1$ the arm costs at most $\delta_0$. Otherwise induction gives cost at most $2j-1+j/(10R)$. Adding the bound for $G$ proves (4).

## 2. A finite local target

Let $K$ be a sufficiently large integer, and write
$$
 \lambda=1/(100K^2),\quad B_0=1/\lambda,\quad
 \epsilon=1/(10^4 K),\quad \sigma=K^{-20}.
$$
At an active size $p$, let $n_i$ be the column lengths of the selected types, with colors included and zero padding, and let $m=\max n_i/p$. Take the potential
$$
 \Phi(n,p)=\max_{w_i\ge0,\ \sum w_i=1}
 \left(\sum_i w_i n_i+\tfrac12\sigma p(1-\|w\|_2^2)\right).
$$
Use finite lists padded throughout the descent, including at least $3p$ entries per color at the initial size. The potential lies between the maximum length and that length plus $\sigma p/2$, and is coordinatewise nondecreasing. At zero active size set it to zero.

We will prove that at every $p\ge p_0(K)$ with
$\log\log p_0(K)=O(K)$, every nonzero polarization admits a surviving block of size $b$ and supported tail $n'$ with
$$
 \Phi(n,p)-\Phi(n',p-b)+\lambda b\ge \tfrac12+1/(30K).
 \tag{5}
$$
Use the reduction in C Section 3, including arbitrary spectators. A surviving $B_0$-block suffices. Otherwise C (22) with maximum height $mp$, using $j=1,2$ for the height terms and $j=3$ for a constant term, implies $m\ge 1/(100 B_0^2)$ for $p$ larger than a fixed polynomial in $K$. Here the coset bound is applied to the active representation, which embeds by height. The optimizing weights are
$$
 w_i=(n_i/p-t_*)_+/\sigma,\qquad m-\sigma\le t_*<m
$$
by projection onto the simplex. Only the first $L=\lceil 6/m\rceil$ columns per color can have positive weight. We call these lists the initial columns and write $H=3L$, an upper bound on their total count. In (4) we may take $R=H$. All these cutoffs are polynomial in $K$.

## 3. Separating the letter scales

Take $T_0=\lceil 200/\epsilon\rceil$ and a large integer $M$ specified below. Use $h_0=L,\ h_{i+1}=M h_i^2$ through $T_0$. In each color remove the first $L$ columns then $L$ rows. At each subsequent stage $i$ remove $h_i-h_{i-1}$ further columns then as many rows. Use a single nested isometric embedding as in C Section 4, with columns odd and rows even. Empty letters have zero population. The identities of C (7) and (8) use only whole first-column or first-row steps, so apply in this order.

For a random slot in the squared word distribution and a given stage $i>0$, sum the weights of its initial odd letters if the slot also meets that stage, taking zero otherwise. Summed over the stages the expectation is at most $2\sum w_i n_i/p\le2m$, since each marked occurrence has only two companions. Choose a stage of cost at most $\epsilon m/100$. Write $l,h=Ml^2$ for the cutoffs immediately before and at that stage. Track letters through $l$, forbid the intervening stage in a successful head, and collapse all later steps to residual marks of type given by the remaining diagram after $h$. This collapse just reverses the isometry on each fiber. Its residual height and width are at most $s=3p/(h+1)$. The initial odd populations are exactly $n_i$.

Call a slot useful if it has two tracked odds and a tracked even ($X$), or one tracked odd in color $c$ and two residual marks ($Y_c$). Apart from slots meeting the intervening stage, the probability of a slot with an odd letter that fails this test is
$$
 O(l^3/p+l^2/h).
 \tag{6}
$$
A fully specified triple of ordinary letters with odd parity cannot repeat. A specified pair of ordinary letters with one residual can occur at most $s$ times, by the trivial or sign type forced on those residual positions. See C Section 5, counting internal placements separately. Slots with no odd letter are allowed.

Keep the normalized $X,Y_c$ coordinates of C Section 5, tracing the residual pairs. On all other slots record the pattern of tracked odd positions and total parity, keeping those odd indices and tracing all other factors. This last operation can be made on raw elementary positions. Each sector has fixed parity, so permutation signs cancel between bra and ket. The output is a permutation-invariant state of one-site dimension $D_1=O(l^3)$. This channel preserves the expectation of the sum of replacements $i\mapsto j$ of tracked odd letters of one color, including diagonal counts, and their products on distinct slots. Indeed these operators preserve the sectors and act on the retained factors. On normalized $X$ orbits they are the ordinary action on alternating pairs, and on $Y_c$ the action on the single odd letter.

By [Christandl, König, Mitchison and Renner, Theorem II.7](https://arxiv.org/pdf/quant-ph/0602130), the heads through size $H$ differ in trace norm from mixtures of tensor powers by at most $e=4HD_1^2/p$. Use the measure for size $H$ and trace down, pinching the single-site states into the same sectors. Two $X$ slots have zero antisymmetric mass. Thus for the random $X$ corner $V$ we have $\mathbb E((\operatorname{tr}V)^2-\operatorname{tr}(V^2))\le2e$. Keep only its leading eigencomponent $xx^*$. The expected discarded trace is at most $\sqrt{2e}$ since $\operatorname{tr}(V^2)\le\|V\|\operatorname{tr}V$. With subnormalized states the head error is now at most $e'=e+H\sqrt{2e}$.

Let $D_{\rm all}$ be the summed one-body marginal on tracked odd letters, using every sector. It is positive semidefinite and block diagonal by color. For the tracked populations $N_i$,
$$
 \mathbb E\|D_{\rm all}-\operatorname{diag}(N_i/p)\|_F^2
       =O(l^2(e'+1/p)).
 \tag{7}
$$
For diagonal entries use the exact one- and two-slot count moments with within-slot corrections $O(1/p)$, and for distinct indices use the unsigned two-slot exchange. Its expectation is $-(\langle C_{ij}\rangle+O(p))/(p(p-1))=O(1/p)$ by C (7), with the omitted same-slot terms counted separately. The operators have norm at most three per slot. The retained nonuseful sectors here prevent any error from a large number of discarded odd indices.

Write $B_c$ for the $Y_c$ corners and $X_e$ for the skew matrices of $x$ indexed by even letters as in C (11). The useful marginal
$D_*=\sum X_e X_e^*+\bigoplus B_c$
satisfies $0\le D_*\le D_{\rm all}$. On a set of mixture measure at least $1/2$,
$$
 D_*\le m'I,\quad m'=m(1+\epsilon),\qquad
 \sum_i w_i(D_*)_{ii}\ge (1-\epsilon)m .
 \tag{8}
$$
Indeed the weighted discarded mass has expectation at most $\epsilon m/100+O(l^3/p+l^2/h+e')$ by (6) and the stage choice. Use Markov at $\epsilon m/2$ and (7) at norm $\epsilon m/4$. The weighted population is at least $m-\sigma$, and all tracked odd populations are at most $mp$. We take $M$ and then $p$ sufficiently large as quantified below.

## 4. A quantitative Pfaffian witness

Fix a realization of (8). Form the skew generators of C Section 7 from the $X_e$ and $b_j f_j^t-f_j b_j^t$, where the $b_j$ are square-root columns of the $B_c$ and the $f_j$ distinct auxiliary unit vectors. For the standard Gaussian combination $S$ both covariances are at most $m'I$ and $\mathbb E\|S\|_F^2\le2$. The ordinary row covariance is $D_*$ and the auxiliary block is diagonal with entries $\|b_j\|^2$. Skew symmetry gives the other covariance by transpose.

Retain the positive-weight rows with $(D_*)_{ii}/m'\ge 1/2$, in descending weight order. Write $a$ for the largest retained weight. By (8) the initial weighted normalized trace is at least $1-2\epsilon$, so discarded weight is at most $4\epsilon$ and retained weighted normalized trace is at least $1-6\epsilon$. For each nonempty retained prefix of length $k$ use $T_k=S_{[k],:}/\sqrt{m'}$ and let $r_k$ be the least $j$ with $e_j(T_k)\le\delta_j$. It exists since $j=k$ works and is positive by the diagonal cutoff. The normalized energy is at most $k\le H$. By (4), for the successive weight differences $\Delta w_k$ on this list, ending at zero,
$$
 \sum_k\Delta w_k r_k\ge\tfrac12-3\epsilon+0.45a .
 \tag{9}
$$

The following estimates are uniform in $l,h$. Put $U=\exp(C\log^2(2K))$, allowing a larger absolute $C$ in successive bounds. With probability at least $\exp(-U)$ all prefix singular values $\sigma_{r_k}(S_{[k],:})$ are at least $\exp(-U)$ and $\|S\|_F$ is polynomially bounded in $K$. To see this, minimality gives
$\mathbb E\sigma_{r_k}(T_k)^2>\delta_{r_k-1}/2$.
The product of all $a_{r_k}(S_{[k],:})$ has expectation at least
$\prod_k(m'\delta_{r_k-1}/2)^{r_k}\ge\exp(-U)$
by Jensen and (3). Its terms are squared polynomials of degree at most $H^2$ before squaring. At least half the expectation remains at $\|S\|_F^2\le 4(H^2+1)$ by (3). Here each factor is at most $2^H(4(H^2+1))^{r_k-1}\sigma_{r_k}^2$, and the product is at most $\exp(\operatorname{poly}(K))$. Thresholding at one quarter of the expectation lower bound proves the assertion.

On this event retain a row in the scan if its distance from the already selected span exceeds $\tau=\exp(-U)/(2\sqrt H)$, using the common singular threshold above. In each prefix the projections to the selected span give Frobenius error at most $\sqrt H\tau$, so the selected set $J$ has at least $r_k$ members there. Its weight $W_J$ is at least the right side of (9). Its squared volume is at least $\tau^{2|J|}$. In particular $W_J\ge 0.49$ and $|J|a\ge W_J$.

For an arbitrary skew matrix and a same-size column set $I$, the determinant of $S[J,I]$ up to sign is the Pfaffian with blocks $S[J,J], S[J,I], S[I,J], 0$ in that order. Every column-copy index must pair across. Expand this matrix as the restriction on the concatenated list $(J,I)$ plus the correction $-S[I,I]$ in the last block. Multilinearity of exterior powers expresses the determinant as a signed sum of
$\operatorname{Pf} S[J\cup L]\operatorname{Pf} S[I\setminus L]$
over $L\subseteq I$ disjoint from $J$ with both sizes even. Repeated indices give zero, and here square brackets with a single set denote principal submatrices. By Cauchy-Schwarz, then summing over $I$ and using Cauchy-Binet,
$$
 \tau^{2|J|}\le 2^{|J|}\!
 \left(\sum_{A\supseteq J,\ |A|\le2|J|}|\operatorname{Pf} S[A]|^2\right)
 \exp(\|S\|_F^2/2).
 \tag{10}
$$
Indeed $A$ and the complementary list $I\setminus L$ recover $I,L$. The sum of all squared Pfaffians is bounded by the exponential using the unitary two-by-two normal form of a complex alternating form, or the squared norm of its exterior exponential. Only even sizes are summed.

Call a principal set of size $2b$, $1\le b\le H$, successful if its ordinary weight plus $\lambda b$ is at least $1/2+1/(20K)$. Every superset in (10) qualifies, since
$$
 W_J+\lambda |J|/2\ge 1/2-3\epsilon+0.45a+0.245\lambda/a
 \ge 1/2+1/(20K).
$$
Thus the expected sum of squared successful Pfaffians over Gaussians and mixture is at least $\exp(-U)$, increasing $C$ once more. This use of an aggregate avoids dividing by the number of ambient minors.

## 5. Returning to a block

Use the ordered coefficient map of C Section 6 with $k$ slots of type $X$ and $\ell_c$ of type $Y_c$, $b=k+\ell\le H$. Denote by $M_{\rm ord}$ its direct sum over **all** successful ordinary exterior sets and commuting even monomials, keeping ordered residual factors. Here success uses the same $b$ and ignores auxiliary indices. Head words going to different outputs have disjoint support, and at most $(3b)!$ raw words contribute to any index after fixing the exterior set and even monomial. The color residual counts are fixed by the species. In particular squared operator norms are at most $\exp(O(H\log(2H)))$, independent of $l$.

In the product mixture, the expectation of the squared norm of this map is given by the ordered sum of squares in C (14). To relate it to (10), fix the auxiliary subset, with $\ell_c$ indices from each color, and an even monomial with multi-index $\gamma$ of degree $k$. Each auxiliary index forces its own factor. In the exterior exponential the coefficient is, up to sign, the ordered coefficient of C (14) divided by $k!$. The auxiliary Gaussian variables occur once each. Gaussian integration multiplies its squared modulus by $\prod_e\gamma_e!$, by orthogonality. In the ordered norm each such choice occurs $\prod_c\ell_c!$ times, and repeated square-root columns give zero when the very same index repeats. Thus the Gaussian sum for these indices is the ordered sum times
$$
 \frac{\prod_e\gamma_e!}{(k!)^2\prod_c\ell_c!}\le1 .
$$
No residual symmetry is imposed yet. There are at most $(H+1)^4$ choices of the sizes. The trace error $e'$ costs at most $e'\exp(O(H\log(2H)))$ per choice. Hence for some sizes the **actual** $\|M_{\rm ord} F\|^2$ is at least $\exp(-U)$, with adjusted $C$.

Let $P_D$ average residual permutations in each color. As in C (13), those preserving pairs contribute
$\prod_c\ell_c! t_c^{\ell_c}/\prod_c d_c!$
times this squared norm, where $d_c=\kappa_c\ell-\ell_c$ and $t_c=\prod_e(\kappa_e-\mathbf 1_{e=c})!$. This factor is at least $1/(3b)!$. The total absolute error in the average due to split pairs is bounded by
$$
 \exp(O(H\log(2H)))\left[
 \sqrt{lH(\xi+H/p)}+\sqrt{1/(\xi p)+6/(\xi h)}
 \right],\qquad \xi p\ge4 .
 \tag{11}
$$
Here are details on uniformity. A particular concrete $Y$ symbol at a prescribed position with fewer than $\xi p$ outside copies has probability at most $\xi+b/p$ by exchangeability conditional on its count. Take the union over positions and $O(l)$ symbols, then Cauchy-Schwarz for the discarded part. On the other words use the split-pair calculation of C Section 6. Average the output pair swaps with matching outside copies, then square. For distinct outside copies conjugate the two resulting disjoint three-cycles by paired swaps from one input source to matching outside copies excluding those two. Exactly one moved coordinate at the input source is replaced. Its averaged star has norm at most $s/(\xi p-2)$ by branching on that subset. This remains true for one color. This gives the second square root of (11). Within each coefficient sum there are at most $(3b)!$ words, so the sum of products of conditional norms costs at most this factor times the total squared word mass by Cauchy-Schwarz. This is why the estimate does not grow with the number of exterior sets or even monomials.

Take $\xi=1/(l\sqrt M)$, so (11) is at most $\exp(O(H\log(2H)))(O(M^{-1/4})+O(\sqrt{lH^2/p}+\sqrt{l\sqrt M/p}))$ with polynomial factors in $H$ absorbed. The symmetrized norm squared is consequently still at least $\exp(-U)$ with adjusted constant.

Let $Q$ prescribe the union of the successful head counts just used, forbidding the intervening stage. It commutes with the full block projector $P$. The number of odd letters is $2k+\ell$ and there are $k$ even letters. Outside (6) at least $k$ slots must be $X$ by the odd count, and at most $k$ by the even count. Thus no slot without an odd letter remains, and the residual counts force the prescribed species. Apply the raw exterior and commuting multiplication followed by residual symmetry as in C (12). It factors through $PQ$ since every color permutation leaves it invariant. On the normalized internal orbits all internal placements add with their normalization factors, each at least one. All sector orders give equal contributions by simultaneous invariance. Its norm on the direct sum is bounded by the same word count argument. The discarded input norm is $O(\sqrt{H(l^3/p+l^2/h)})$. We obtain
$$
 \|PQF\|^2\ge\exp(-U).
 \tag{12}
$$

## 6. A spectral cutoff on the original vector

The letter selector $Q$ need not preserve parent or tail types. We therefore transfer a function of the content operators on $F$ itself. At a head elementary position $u$ let $J_u$ be its full star divided by $p$ and $P_j(u)$ test the letter there. Set $c_j=\epsilon_j(N_j-1)/p$ for a nonempty ordinary letter, with sign negative on odd letters and positive on even ones. Give empty classes and the residual mark value zero. Uniformly,
$$
 \|(J_u-c_j)P_j(u)F\|=O(\sqrt{h/p})\quad(j\text{ ordinary}),\qquad
 \|J_u P_D(u)F\|=O(1/h+h^{3/4}p^{-1/4}).
 \tag{13}
$$
The first estimate is the outgoing sum formula of C (8), using at most $2h$ other classes. To see the second, the full star-square formula of C Section 4 in a color of size $N=\kappa_c p$ gives
$$
 \|J_uF\|^2=\sum_j c_j^2 N_j/N+O(h/p+1/h^2).
$$
Indeed each removed strip has contents differing from the signed consecutive list by $O(h)$, while residual contents are bounded by $s$. For an ordinary letter, boundedness of the star and the first estimate permit replacing $J_u^2P_j(u)F$ by $c_j^2 P_j(u)F$ with error $O(\sqrt{h/p})$. Sum against $F$ or the residual component and use self-adjointness, giving (13) after a square root.

Put $g(x)=\min(1,(-x-t_*)_+/\sigma)$. Order the head last in each branching chain and let $T$ sum $g$ of the successive normalized Jucys-Murphy elements there. Write $G$ for the diagonal sum of $g(c_j)$ on head words. For every diagonal contraction $A$ of the head labels alone, treating a residual mark as one label,
$$
 \|(T-G)AF\|\le
 E_0=O\left(\frac H\sigma
 (h^{3/2}/\sqrt p+1/h+h^{3/4}p^{-1/4}+hH/p)\right).
 \tag{14}
$$
Indeed for a single position split $A$ by its letter. The remaining selector on the other positions commutes with the star going only to the tail. This star differs from either the full star or the successive element by at most $3H/p$. Apply (13) separately, then the scalar spectral inequality
$\|(g(J)-g(c))v\|\le\sigma^{-1}\|(J-c)v\|$
for the successive element. Sum over the ordinary letters and the one residual mark.

On $Q$, $G+\lambda b\ge1/2+1/(20K)-3H/(\sigma p)$ since the initial odd letters have their exact populations. Choose a smooth compactly supported cutoff $\chi$ on the relevant range, zero below $1/2+1/(25K)-\lambda b$ and one from $1/2+1/(22K)-\lambda b$ through $3H+1$. Its Fourier first absolute moment is polynomial in $K$ by rescaling fixed smooth transitions and integrating by parts three times. Duhamel's formula with $A=\exp(iuG)$ in (14) gives
$$
 \|(\chi(T)-\chi(G))F\|\le\operatorname{poly}(K) E_0.
$$
Now $QP\chi(G)F=PQF$. By (12) we have $QP\chi(T)F\ne0$. The operator $T$ is scalar on joint parent and tail types by branching, hence commutes with $P$. Some **supported** strip of $PF$ thus has $T+\lambda b\ge1/2+1/(25K)$. On it $T\le\sum_i w_i(n_i-n_i')$, since a removed bottom box has content $i-n_i$ with $i$ the within-color index.

Finally test the parent potential at the tail optimizer. The two optimizers differ in Euclidean norm by at most $O(H/(\sigma p))$ by nonexpansiveness of simplex projection, $\sum n_i=3p$ and removal of $3b$ boxes. The potential drop is at least the removed weight at the tail optimizer, hence at least $T-O(H^2/(\sigma p))$. This proves (5).

## 7. Accounting and scope

For clarity all size choices can be made in the following order. The powers and factorials of $H$ in Sections 4 and 5, and the bounds involving $\log(1/\delta_H)$, require a final signal no smaller than $\exp(-U)$ for some $U=\exp(C\log^2(2K))$ fixed before the choice of $M$. Increase $C$ to absorb the finitely many constant powers and polynomial factors. Take $M=\lceil\exp(U^2)\rceil$. Use a common upper bound $\bar h$ for $h_{T_0}$ obtained by starting the recurrence at $\lceil 600 B_0^2\rceil+1$. It suffices to take $p_0=(M\bar h)^{100}$ rounded up. Indeed the finite-state error is $O(Hl^6/p+H^{3/2}l^3/\sqrt p)$, the terms with $l^2/h$ are $1/M$, and (11), (13), (14) and the smooth cutoff cost only the displayed powers of $M^{-1}$ and $p^{-1}$ times polynomial or factorial factors. This also ensures $\xi p\ge4$. Since $\log\bar h\le2^{T_0}\log(M(\lceil600 B_0^2\rceil+1))$, we get $\log\log p_0=O(K)$.

Telescope (5) and finish below $p_0$ with singletons. For every degree $p\le Kd$ the least number of pure terms for a nonzero evaluation is at most
$$
 \frac{d+(\lambda+\sigma/2)Kd}{1/2+1/(30K)}+p_0
 \ \le\ 2d-d/(20K)
$$
whenever $K$ is sufficiently large and $p_0\le d/(100K)$. Take $K=\lfloor c\log\log d\rfloor$ with sufficiently small absolute $c>0$. This proves (1), allowing for integer rounding.

The argument gives a lower bound on equation degree. It does not construct an explicit tensor of border rank above a linear threshold, nor establish optimal growth at the endpoint. The Gaussian integrations are deterministic identities. They involve no sampling assumption. External review and formal verification of this argument are pending.

## 8. Replay and a guard against a false transfer

Run `./replay.sh` with Python 3.10 or later. It compares an exact standard-library computation to `verified.json` and also requires failure with `-O` and `-OO`. Use `shasum -a 256 -c SHA256SUMS` for file integrity.

A finite example explains the order in Section 6. In the permutation module on $p$ positions let $F$ be the all-ones vector, $P$ symmetrize the last $b$ positions, and $Q$ select those positions. For $2\le b<p$ let $T$ sum the negative parts of the last $b$ successive elements, divided by $p$. Each negative part before scaling is the projector onto the direction with $j-1$ initial ones followed by $1-j$ and then zeros, as follows directly by summing swaps with $j$. Thus $pT$ is an orthogonal projector. We have $QP(pT)F=0$ but $(pT)PQF\ne0$. Indeed the first of those directions has nonzero pairing with the indicator of the last $b$ positions. Both $Q$ and $T$ commute with $P$. The second order of operations alone would report spectral support absent from the original vector. This is a test of the operator inference, independent of the later size estimates.

The verifier checks 120 such failures of the reversed inference and 1,480 basis cases of the valid commutations. It also checks 85 Schur coefficients using bordered determinants, 64 Wick contractions on matrix pencils, 26,120 mixed minor expansions, 756 summed volume bounds, 127 Gaussian versus ordered exterior norms, nested strip identities and exact rational inequalities in the accounting. The examples include intersecting row and column sets and repeated Gaussian indices. These computations do not check arbitrary dimensions or replace the limiting estimates or the external finite de Finetti theorem.
