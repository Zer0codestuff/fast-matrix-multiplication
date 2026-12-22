# The exact finite-catalyst rank threshold for ordinary matrix multiplication

22 December 2026. A nonzero finite tensor D is returned if input resource diagonal(r) tensor D restricts to T tensor D, or degenerates to it in the geometric model. The same D must be present in the output, not merely a tensor of equal size. Let AR(T) denote ordinary asymptotic rank. Over every field, the least r for such an **exact** returning restriction, and the least r for such a **geometric** returning restriction, are both
```
floor(AR(T))+1   for T an ordinary rectangular product with all three wires >1.
```
If one wire has size one, ordinary rank already equals asymptotic rank and is attained without a catalyst, so the least r is the product of the other two dimensions. In particular no finite returned tensor can attain exactly N^(9/4) scalar slots for ordinary square multiplication with N>1 when N^(9/4) is integral. This is stronger than repeating that the exponent is 9/4. It does not improve uncatalyzed rank.

For any concise trilinear tensor, not necessarily a multiplication tensor, the same strict nonattainment holds whenever its asymptotic rank is strictly greater than its largest factor dimension. The integer threshold then follows as well. The boundary argument below is specific to ordinary matrix multiplication (or other repeated-slice families with the same minimum-rank property).

**Quantitative square consequence.** Put a=min(dim D_1,dim D_2,dim D_3) after removing null directions. If r<=ceil(N^(9/4)) for a returned-D geometric restriction to ordinary N-square multiplication, then
```
a >= N exp(-O((log log N)^2)).
```
A more general additive lower for any a substantially below N^(1/4) is in §5. In particular a pair wire of arbitrarily large dimension cannot remove the previously established square finite additive gap. All limits and logarithms below can use either fixed base.

## 1. Opposed helpers work for an arbitrary common resource

Let S be any trilinear source tensor. Suppose T and U are each restrictions of S, with potentially different maps on all legs. The same argument applies to two geometric degenerations. Write the maps for T as A,B,C and for U as X,Y,Z, using separate target mode summands. Let a_T,b_T be the first two dimensions of T and p the third dimension of U. Then
```
T direct sum U  is a degeneration of
S direct sum helper(p,b_T,1) direct sum helper(1,a_T,p),         (1)
```
where the first helper is the tensor sum_(alpha,j) A_(alpha,j) B_j C_alpha and the second is sum_(i,alpha) A'_i B'_(i,alpha) C'_alpha. Structural coefficients are one.

Apply (A+e X) tensor (B+e Y) tensor (C+e^-2 Z) to S. The only negative terms are
```
e^-2 (A tensor B tensor Z) S,
e^-1 (X tensor B tensor Z) S,
e^-1 (A tensor Y tensor Z) S.
```
For the first two, contract against the same physical B_j and C_alpha and put the corresponding negative vectors, with their powers of e, on the A_(alpha,j) inputs of the first helper. These are unrestricted linear placements. For the third, contract against A'_i and C'_alpha and map the second helper's B'_(i,alpha) to the corresponding negative vectors. The survived order zero is exactly T direct sum U. No factorization of S into a diagonal list was used. If the certificate maps have poles in another parameter z, use a common Laurent field, perform these exact cancellations there, and take e=z^L with L greater than all remaining coefficient pole orders. Then the positive e powers vanish when z specializes. This is valid in every characteristic.

This is the resource extension of the earlier opposed-helper proof and the free-lunch antecedent in [Alman and Li, CCC 2026](https://arxiv.org/abs/2605.21738). In the application below S=diagonal(r) tensor D may be highly non-diagonal. In particular we do not split its catalyst into rank-one slots, which would cost its ordinary rank and prevent spectral cancellation.

## 2. Strict nonattainment above the largest physical dimension

Let R=AR(T)>max(n_1,n_2,n_3) and suppose r=R is an integer and D gives a returning geometric restriction. Iterating with D only once gives a degeneration from diagonal(r^m) tensor D to T^m tensor D. Work over the algebraic closure, and choose a normalized spectral point phi with phi(T)=R. Spectral points are additive and multiplicative and monotone under geometric degenerations. The latter follows from tensor powers and polynomial coefficient extraction in the asymptotic preorder. They are positive on nonzero tensors because a scalar is a restriction.

At least one wire of phi has positive exponent w. Otherwise all ordinary matrix multiplication tensors have value one, and every finite tensor is a restriction of a sufficiently large ordinary multiplication tensor (for example via a padded diagonal tensor restriction of a pair of physical wires arranged to realize an outer basis and the output map). Then phi(T)<=1, contradiction. Permute the positive wire to join the first two legs. The pure wire of size r^m on those legs, call it U, has third dimension one and is a restriction of diagonal(r^m). Therefore U tensor D and T^m tensor D are both outcomes of the same resource diagonal(r^m) tensor D.

Apply (1) to them and divide its spectral inequality by phi(D). The T^m term equals r^m and already spends all the diagonal budget. The U term is R^(m w). The helper terms are each a fixed D-dependent constant times n_1^(m w) or n_2^(m w), because their wire on the first two legs has size one of these physical dimensions times a fixed catalyst dimension. The other helper edge sizes come only from the third leg of the fixed D. Since R>max n_i and w>0, the U term exceeds both helper charges combined for large m. Contradiction. The argument is for any fixed finite D even if its own rank is enormous. It uses no estimate for the rate at which ordinary powers approach the asymptotic rank.

For clarity, the standard outer tensor X_i Y_j Z_ij is an ordinary multiplication tensor with one wire of size one. Any tensor with first and second dimensions n_1,n_2 is its restriction by a linear map on the third leg. That is the elementary universal ordinary resource used to show that some wire exponent is positive; no assumption about the spectrum of all T being attained at a geometric point is needed.

## 3. The flattening boundary, and the exact attainment above it

For ordinary matrix multiplication put the largest physical flattening on the first leg: write T=M(M,N;K), with holder dimension MN. Assume all three wires exceed one, so K>1. If AR(T)=MN and r=MN, the first dimension of diagonal(r) tensor D and T tensor D is the same, after deleting null directions of D. The first map in any geometric certificate is generically invertible, because the limiting target is first-concise. In the exact model it is simply invertible.

Let rho be the minimum rank of a nonzero first slice of D over the algebraic closure. It is positive. Take a source first-slice direction supported on one diagonal packet and having rank rho. Pull back this direction by the invertible generic first input map, then normalize its Laurent vector to have a nonzero native reduction. All minors of order rho+1 of the mapped slice vanish before and after reduction; no boundedness of the individual maps is required, only that the normalized total family specializes. On the other hand, every nonzero target first slice is K repeated copies of an M-by-N literal matrix of D-slice blocks. At least one constituent block is nonzero and has rank at least rho, so the target slice has rank at least K rho. This contradiction rules out r=MN. The same argument shows the finite necessary inequality
```
r >= MN + ceil((K-1)/dim D_1)
```
by taking K-1 independent source packets each with a line of rank-rho slices. Their preimage has a nonzero vector if (r-MN)*dim D_1<K-1.

Conversely, for any tensor and integer r>AR(T), some exact native power satisfies R_native(T^m)<=r^m. Asymptotic rank over a field equals asymptotic rank over its algebraic closure: one fixed power's exact certificate uses a finite coefficient extension, which can be simulated for all further powers at a fixed scalar cost by expanding its coordinates and projecting back. Put R0=diagonal(r) and use the telescope
```
D = direct sum_{j=0}^{m-1} (T^j tensor R0^(m-1-j)).
```
R0 tensor D and T tensor D have identical middle blocks. The first's endpoint R0^m restricts exactly to the second's endpoint T^m. Thus this catalyst returns exactly over the base field. A smaller r than AR(T) is excluded by a maximizing spectral point. Together with §2 and the ordinary boundary argument, this proves the formula. When one ordinary wire has size one the ordinary tensor has rank equal to its largest factor dimension by the coordinate algorithm and flattening.

## 4. A spectral dimension bound independent of catalyst structure

At the symmetric square spectral point each pair wire has exponent 3/4. Then for any concise D,
```
phi(D) >= max(dim D_1,dim D_2,dim D_3)^(3/4).                (2)
```
Take one full slice basis on the largest leg. Lexicographic elimination with respect to the other two legs' physical matrix entries gives distinct pivot cells. Use additive row and column weights giving distinct lexicographic cell weights, and rescale each slice basis vector by the reciprocal pivot weight. The resulting limit is a masked outer product: one independent first-coordinate variable per edge of a bipartite graph P, and shared row and column coordinates. P has exactly the largest dimension number of edges. This step uses arbitrary basis change on the chosen slice leg, not a simultaneous rank-one decomposition.

For this mask tensor, tensor powers and a returned column label give a dense rectangle of asymptotically equal area. Explicitly, in a fixed power P^h, bucket rows by dyadic degree. A bucket with s rows and t nonempty columns retains at least a poly(h)^-1 fraction of the edges and has minimum row degree delta at least half the mean. Column permutations, chosen by the union bound or all t cyclic shifts, cover its complete rectangle in q<=t copies with q=O(t(1+ln(st))/delta). They form a restriction after adding a q-valued label shared on the masked-input and the corresponding output legs; the other operand is unchanged. Assign each dense entry to the first covering permutation. Crop its columns to q floor(t/q) and split off the same q-valued pair wire. This is a geometric or exact returned-label comparison of that mask power to a rectangle of area s floor(t/q)>=|P|^h/poly(h), with a single q-wire factor on both sides. Under phi this factor cancels by multiplicativity; since both rectangle wire exponents are 3/4, take hth roots and let h grow. This proves (2). The graph completion is the already pinned mask method in `thin-spectral-substitution` used for a fixed equal-wire character, not a new cover theorem.

## 5. Square size versus the smallest catalyst leg

At T=M_N choose a maximizing character with balanced wire exponents. The public square exponent is 9/4. The differentiable exact rectangle curve at (1,1,1), and saturation there, force all three wire exponents to be 3/4. Use this same character throughout. Rotate the smallest catalyst factor into the third leg and call its dimension a. For any auxiliary ordinary M(s,s;t) of border rank at most r, it supplies the second certificate U tensor D. Here U has its long wire on the first two legs so its third dimension is p=s². Equations (1) and (2) give
```
r >= N^(9/4) + (t s²)^(3/4) - 2 (a N² s²)^(3/4).            (3)
```
Indeed the two shared helpers have values at most
```
(N² s² a dim D_1)^(3/4),  (N² s² a dim D_2)^(3/4),
```
and dividing by phi(D) loses at most the factor a^(3/4) on each. A pair-wire catalyst rotated so that its singleton is third has a=1 regardless of its other dimensions.

Let x=ln N, L=(1+ln x)², g=2+ln(a)/x. If g<=9/4-C0 L/x, choose an absolute e=C1 L/x and the dimensions
```
t=floor(N^(g+e)),  s=floor(N^(3 sqrt(g+e)-2(g+e)-2e)).
```
Take C0 sufficiently large after C1 so the second exponent is positive by enough to absorb floors. The published all-shape geometric border bound has absolute squared-log-log overhead. Its exponent here is
```
(g+e)+s_exp+s_exp²/(4(g+e)) <= 9/4-2e.
```
Thus the auxiliary rank fits even at the baseline r>=N^(9/4). Since t/(aN²) grows by at least N^e/2, the positive term in (3) dominates its two helper charges. This gives
```
r >= N^(9/4) + N^((9/4)(2 sqrt(g)-g)) exp(-O(L)).             (4)
```
Constants are absolute. For a=1 it recovers the additive power (9/2)(sqrt(2)-1) uniformly in the size of the pair wire. More generally a=N^o(1) retains this exponent up to o(1) for any catalyst structure.

Finally apply (4) at N^4, iterating the same catalyst four times. If r<=ceil(N^(9/4)) then r^4<=N^9+O(N^(27/4)). But if a<=N exp(-C L) for sufficiently large absolute C, the exponent in (4) at N^4 lies above 27/16 by enough to dominate its squared-log-log error; its derivative at g=9/4 is -3/4. Hence the lower additive term grows faster than N^(27/4), contradiction. This proves the claimed all-leg bound. The qualitative nonattainment from §§2–3 does not require the published rate bound.

## 6. Prior scope and replay

[Alman–Li, CCC 2026](https://arxiv.org/abs/2605.21738) and the existing opposed-helper square bound in `results/square-finite-border-gap/README.md` are the method antecedents: the new change is the entire arbitrary source tensor in (1), the application with an unchanged tensor catalyst, and the resulting strict finite threshold. [Sand](https://harjassand.github.io/research/catalytic-tensor-conversion/) concerns decision complexity of finite cancellation; [Li](https://arxiv.org/abs/2611.04175) treats asymptotic catalyst variants and does not settle exact finite attainment. [OpenAI's November proof](https://github.com/openai/math/tree/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026), [Vassilevska Williams' rectangular spectral theorem](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf), and [Uznański's December rank bound](https://github.com/izulin/thinmatmul) supply the spectral and finite auxiliary comparators. Current December arXiv/GitHub searches found no matching all-formats finite threshold or all-leg square size requirement. The easy above-threshold telescope and the prior 1.86396 uncatalyzed additive exponent are not claimed as new.

Exact replay checks the opposed-helper identity for dense non-diagonal source tensors, literal ordinary repeated-slice rank, the exact tensor-power telescope, and numerical exponents with rational interval bounds. General and asymptotic statements follow from the proofs above, not from small tests.
