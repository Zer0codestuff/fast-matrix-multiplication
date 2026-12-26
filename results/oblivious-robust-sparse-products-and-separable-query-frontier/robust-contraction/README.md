# Oblivious separable sketches for robust sparse products and tensor contractions

## Theorem

Fix an output order \(d\ge1\). Let \(X\) be an arbitrary real tensor with axis lengths \(n_1,\ldots,n_d\) and \(N=\prod_i n_i\). Given \(1\le k\le N\) and \(0<\delta<1/2\), there is a distribution on a list of queries
\[
  X\times_1 L_1\cdots\times_d L_d
\]
chosen entirely before any answer is seen. Every \(L_i\) has entries in \(\{-1,0,1\}\), at most one nonzero in each column, and at most \(n_i\) rows. Each query has output volume at most \(k\). The list has \(O_d(\operatorname{polylog}(2N/\delta))\) queries and total output volume \(O_d(k\operatorname{polylog}(2N/\delta))\). Each map can be evaluated at any supplied original index in polylogarithmic time and stored implicitly in polylogarithmic space. From the answers alone, the decoder takes \(O_d(k\operatorname{polylog}(2N/\delta))\) arithmetic/comparison operations and returns an \(O_d(k)\)-sparse tensor \(\widetilde X\) satisfying
\[
 \|X-\widetilde X\|_\infty\le \frac{\|X_{-k}\|_F}{\sqrt{k}}
 \qquad\text{with probability at least }1-\delta.
\]
Here \(X_{-k}\) deletes the \(k\) largest-magnitude entries (ties fixed arbitrarily). The success guarantee is for each fixed input tensor independent of the sketch seed, not a simultaneous uniform guarantee over all tensors. In particular exact \(k\)-sparse inputs are recovered exactly. The decoder does not know the noise norm and never reads an input entry or makes an extra query.

For matrix multiplication \(X=AB\), every query is literally the product \((L_1A)(BL_2^T)\). It follows that **any exact sparse matrix multiplication bound** \(T(n,m_{\rm in},k)\) gives robust sparse multiplication in
\[
 \widetilde O(m_{\rm in}+k+T(n,m_{\rm in},k))
\]
for square size \(n\), confidence \(1-n^{-c}\) and fixed \(c\), by a nonadaptive reduction. Each subsidiary multiplication has dimensions at most \(n\), at most \(m_{\rm in}\) input nonzeros and at most \(k\) output entries. The separate \(n\)-scale budget-estimation step is absent (the conventional sparse multiplication time may itself include \(n\)). Rectangular axes are allowed. The same transformation works for an exact sparse algorithm for any fixed multilinear tensor contraction whose free indices each occur in one input tensor only, using the same input sparsity and at most \(k\) potential outputs per call. This is a general-purpose numerical/algebraic result. No new ordinary dense-MM exponent or measured hardware speed is claimed.

The prior comparison is the ESA 2026 paper [Bringmann, Fischer and Nakos, Robustifying Sparse Matrix Multiplication, arXiv:2607.01427v1](https://arxiv.org/html/2607.01427v1), Definition 1, Theorem 2, especially Sections 1.3, 3 and 4. Their black-box robustification uses a data-dependent column-budget vector extracted from prior sketches via knapsack, then groups columns using those budgets. It has an explicit \(O(n\log^4n)\) additive term. Their Section 1.3 also explains why bypassing the tail-norm estimation by guessing the correct scale was a difficulty. The present decoder never estimates or guesses that norm, and all its products are fixed before any sketch answer. Pagh's earlier compressed multiplication already uses nonadaptive random linear sketches but has time \(\widetilde O(m_{\rm in}+nk)\), by evaluating polynomial products, rather than a polylogarithmic list of full separable compressed products of at most \(k\) positions. Thus nonadaptivity alone is not claimed new. The advance is the oblivious black-box reduction at the current robust sparse multiplication exponent, with a near-output decoder, and extension to fixed-order contractions. Current checks through Dec 26, 2026 include the [refereed ESA proceedings version](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ESA.2026.157), [Bennett, Gajulapalli, Golovnev and Warton, Output-Sparse Matrix Multiplication Using Compressed Sensing (APPROX/RANDOM 2026, arXiv:2508.10250v1)](https://arxiv.org/abs/2508.10250v1) (exact output sparsity, rather than robust tail error), [Graia arXiv:2608.18496](https://arxiv.org/abs/2608.18496) for deterministic exact sparse products, [Sketching Sparse Matrices arXiv:1303.6544](https://arxiv.org/abs/1303.6544) for a single tensor-product sketch under distributed sparsity, [Kronecker RIP arXiv:2409.08699](https://arxiv.org/abs/2409.08699), ICLR 2026 hierarchical Kronecker recovery, and [Engineering Compressed Matrix Multiplication arXiv:2601.09477](https://arxiv.org/abs/2601.09477). These concern different sketch models or operating assumptions. [Heddes, Nunes, Givargis and Nicolau, Approximating Tensor Network Contraction with Sketches, arXiv:2603.07387v1](https://arxiv.org/html/2603.07387v1), Section 1.1 and Theorem 1, treat input-relative approximations from independent sketches, not exact compressed-contraction oracle outputs. Their output-relative independent-sketch obstruction does not apply to the oracle here. Searches for nonadaptive robust sparse matrix MM, separable sparse recovery with arbitrary concentrated support, Smolyak/CountSketch/hyperbolic cross and 2025-26 arXiv/GitHub results found no equal-scope reduction. Smolyak's algebraic inclusion-exclusion itself is classical, as are CountSketch and hierarchical heavy-hitter search. Their combination here is what removes the concentrated-row/concentrated-column obstruction.

## 1. Hyperbolic prefix cancellation

The first construction is a point estimator for an unknown tensor \(Y\) on arbitrary finite axis sets. It handles arbitrary support concentration. Let \(T\ge1\) and \(H=2^T\). On each axis independently choose a pairwise-independent uniform \(T\)-bit hash of its labels, and independent pairwise-independent Rademacher signs \(s_i(x)\) for those labels. Use the same hash and signs at all scales. At prefix length \(t\in[0,T]\), the sketch map sends each label to its length-\(t\) prefix bucket with sign \(s_i(x)\). If \(2^t\) is at least the axis length, use the identity bucket map instead, with the same signs, at that scale and all subsequent scales. This caps every dimension by its axis length and keeps collision indicators nonincreasing with \(t\). Even for singleton axes the convention holds.

For a requested index \(x=(x_1,\ldots,x_d)\), a point read of the compressed tensor at its bucket tuple, multiplied by \(\prod_i s_i(x_i)\), equals the contraction of \(Y\) with the signed product of the one-axis bucket tests. For the coefficient calculation write \(A_{i,t}(x_i,y_i)=1\) if their buckets agree, zero otherwise; \(A_{i,-1}=0\). Their signs are common and omitted temporarily. The linear estimator is the finite difference combination
\[
 K_T(x,y)=\sum_{\mathbf t\ge0,\ \sum t_i\le T}\prod_{i=1}^d(A_{i,t_i}-A_{i,t_i-1}).
 \tag{1}
\]
It is implemented by only the outer layers of this simplex:
\[
 K_T(x,y)=\sum_{j=0}^{\min(d-1,T)}(-1)^j\binom{d-1}{j}
 \sum_{\mathbf u\ge0,\ \sum u_i=T-j}\prod_i A_{i,u_i}.
 \tag{2}
\]
Indeed, after expanding (1), the coefficient at a nonnegative vector \(\mathbf u\) is the alternating sum \(\sum_{r=0}^{\min(d,T-\sum u_i)}(-1)^r\binom dr\). For a nonnegative slack smaller than \(d\) it is the stated signed binomial; for slack at least \(d\) it vanishes. No contribution has negative indices since \(A_{i,-1}=0\).

For matrices, (2) is the difference of the two diagonals of bucket rectangles:
\[
 K_T=\sum_{t=0}^{T} A_{1,t}A_{2,T-t}
      -\sum_{t=0}^{T-1} A_{1,t}A_{2,T-1-t}.
\]
It cancels same-row collisions down to the finest column hash, and similarly for same-column collisions. More explicitly, for distinct coordinates on both axes with common prefix lengths \(a,b\in[0,T]\), the coefficient is \(-1\) if \(a,b<T\) and \(a+b\ge T-1\), \(+1\) if \(a=b=T\), and zero otherwise. The general estimate below includes identity caps, all hash collisions and repeated prefix lengths.

For general \(d\), let \(J=\{i:x_i\ne y_i\}\), \(h=|J|\). For the equal axes \(A_{i,t}=1\) and their difference sequence is one at \(t=0\) only. On any differing axis, the collision indicator sequence consists of ones through some \(a_i\in[0,T]\), then zeros. Its difference sequence is \(+1\) at zero and \(-1\) at \(a_i+1\) if this lies within ([0,T]). Use \(a_i=T\) if the full prefix collides; any identity at a fine scale can only shorten \(a_i\). Thus (1) is
\[
  K_T(x,y)=\sum_{S\subseteq J:\ \sum_{i\in S}(a_i+1)\le T}(-1)^{|S|}.
\]
For \(x=y\) this equals one. Otherwise, \(|K_T|\le 2^h\le2^d\), and the sum vanishes if \(\sum_{i\in J}(a_i+1)\le T\), because then all subsets occur. If it is nonzero and \(T\ge d\), then \(\sum_{i\in J}a_i\ge T-h+1\). There is some vector \(u_i\in[0,a_i]\) on these \(h\) axes summing exactly (T-h+1). Each such event has probability at most \(2^{-(T-h+1)}\) by independent hashes and the prefix collision bound, valid also after identity caps. The number of compositions is \(\binom{T}{h-1}\). Consequently uniformly for any \(x\ne y\),
\[
  {\mathbb P}[K_T(x,y)\ne0]\le B_d(T)/H,
  \qquad B_d(T)=2^d(T+1)^{d-1}.
  \tag{3}
\]
We did not require independent collisions for multiple pairs of indices in an axis.

With signed bucket tests, the actual estimator is
\[
  \widehat Y_x = \sum_y K_T(x,y)\,Y_y\prod_i s_i(x_i)s_i(y_i).
  \tag{4}
\]
Its desired coefficient is exactly one. For fixed \(x\) and hashes, the sign multipliers of distinct \(y,z\ne x\) are orthogonal in expectation: their product has expectation zero on an axis where \(y_i\ne z_i\). All hashes and signs are independent of \(Y\). It follows for any decomposition \(Y=D+E\) with \(|\operatorname{supp}D|\le k\) that
* the contribution of \(D\) to the estimation error is zero except on an event of probability at most \(k B_d(T)/H\) (union over the other supported coordinates);
* the estimation error for \(E\) has squared mean at most \(4^d B_d(T)\|E\|_F^2/H\).

No bound on the magnitude of the supported entries is needed. The noise estimate is unconditional, not conditioned on successfully isolating \(D\).

Choose \(T\) before the input is seen so that \(T\ge d\) and \(H\ge C_d k B_d(T)\), where the constant \(C_d\) will be chosen below. Taking the smallest such integer gives \(T=O_d(1+\log k)\); hence \(H=O_d(k(1+\log k)^{d-1})\). For any fixed (Y,D,E), Chebyshev and the union bound yield probability at least \(1-\eta_d\) that
\[
  |\widehat Y_x-Y_x|\le \|E\|_F/(8\sqrt k)
\]
for any fixed small positive constant \(\eta_d\), by increasing \(C_d\). For zero noise the error is exactly zero on the isolation event. The more useful version for the next step is that (Y,D,E) can be random, independent of the point-estimator hash and signs: if \(|\operatorname{supp}D|\le k\) always and \(\mathbb E\|E\|_F^2\le R^2\), then the same bound holds with \(R/(8\sqrt k)\). This follows by averaging the support-collision bound and the unconditional squared error for \(E\) above. This argument avoids conditioning on a random sketch norm or any input promise.

## 2. Candidate recovery with no noise-scale estimate

Write \(X=C+E\), where \(C\) consists of the \(k\) largest entries (with the tie convention in the theorem), and let \(R=\|E\|_F\), \(\tau=R/\sqrt k\). Neither \(R\) nor \(\tau\) is used by the algorithm. We use them only to prove a ranking guarantee.

Partition each axis into consecutive binary-tree groups, refining all axes one level per step until singleton groups. Concretely, for zero-based indices of an axis of length \(n_i\) set \(b_i=\lceil\log_2 n_i\rceil\); the group number of index \(x_i\) at level \(l\) is \(\lfloor x_i/2^{\max(0,b_i-l)}\rfloor\). The number of nonempty groups is at most \(n_i\); each group has at most two nonempty children, with no child expansion past singleton levels. Tensor groups are boxes in the Cartesian product of these partitions. Let \(L=\max_i b_i\), and also consider level zero if \(L=0\).

For each level and each repetition independently choose 4-wise-independent Rademacher signs \(\xi_i(x_i)\) on each original axis, independently across axes. Aggregate \(X\) to a tensor \(Y\) of group coordinates by summing each box with the product of those signs. For a group \(G\),
\[
 \mathbb E Y_G^2=\|X_G\|_F^2,
 \qquad
 \mathbb E Y_G^4\le 3^d\|X_G\|_F^4 .
 \tag{5}
\]
The first formula follows from sign orthogonality. For the second, condition on all but one axis and apply the fourth-moment formula for 4-wise independent signs. Induct over the axes: if \(Y=\sum_i\xi_iY_i\), then
\(mathbb E Y^4\le3\sum_{i,j}\mathbb E(Y_i^2Y_j^2)\le3\left(\sum_i(\mathbb E Y_i^4)^{1/2}\right)^2\).
Use the induction bound on each subtensor and sum its squared Frobenius mass. No independence of the \(Y_i\)'s is assumed.

Use independent point-estimator hashes and signs on the **group indices**, with the common scales from Section 1. The group aggregation of \(C\) has at most \(k\) nonzeros regardless of cancellations, and the group aggregation of \(E\) has expected squared Frobenius norm exactly \(R^2\) by (5), summed over the boxes. Consequently the random-input version of (4) gives
\[
 {\mathbb P}\big[|\widehat Y_G-Y_G|>\tau/8\big]\le\eta_d
 \tag{6}
\]
for every fixed group. If \(R=0\), the strict event in (6) is simply the event of a nonzero error.

We now choose explicit constant margins. Let \(p_d=9/(16\cdot3^d)\), \(\eta_d\le p_d/32\) and \(c_d=\sqrt{p_d/2048}\). For a nonzero group, Paley-Zygmund applied to \(Y_G^2\) in (5) gives probability at least \(p_d\) that \(|Y_G|\ge\|X_G\|_F/2\). Thus if \(R>0\) and \(\|X_G\|_F\ge\tau\), then
\[
 {\mathbb P}[|\widehat Y_G|\ge3\tau/8]\ge p_d-\eta_d.
\]
If instead \(\|X_G\|_F\le c_d\tau\), then by Markov on \(Y_G^2\) and (6),
\[
 {\mathbb P}[|\widehat Y_G|\ge\tau/4]
 \le64c_d^2+\eta_d\le p_d/16.
\]
For \(R=0\), each nonzero group instead has probability at least \(p_d-\eta_d\) to have a strictly positive estimated magnitude, and any zero group has probability at most \(\eta_d\) of a positive estimated magnitude. These inequalities are all unconditional on the aggregation signs.

Take \(M=O_d(\log(2N(L+1)/\delta))\) independent repetitions per level, sufficiently large that the relevant binomial tails are at most \(\delta/(4N(L+1))\) per group. Define the group's score to be the \(\lceil p_d M/2\rceil\)-th largest absolute estimate. A Hoeffding bound with the constant gaps to \(p_d/2\), and a union bound over the at most \(N(L+1)\) groups across all levels, gives the following simultaneous event with probability at least \(1-\delta/2\):
* every group of Frobenius norm at least \(\tau\) has score at least \(3\tau/8\), and every group of norm at most \(c_d\tau\) has score strictly below \(\tau/4\), when \(R>0\);
* every nonzero group has positive score and every zero group has zero score when \(R=0\).

The group success event is uniform for this fixed tensor over all possible groups, so adaptive *decoding* may use the same event, even though no adaptive **queries** are permitted.

At any level, at most \(k\) groups contain any supported coordinate of \(C\). All remaining groups are disjoint groups of \(E\); at most \(k/c_d^2\) of them can have norm greater than \(c_d\tau\) when \(R>0\). Thus fewer than \(K=\lceil (2+c_d^{-2})k\rceil\) groups can have score at least \(\tau/4\). If \(R=0\), at most \(k\) groups have positive score. Starting with the root box, evaluate scores of the children of the retained groups and keep the \(K\) largest scores, or all children if fewer. Break ties deterministically. Each group containing an entry of magnitude greater than \(\tau\) remains retained through every level, because its score is at least \(3\tau/8>\tau/4\) and the number of competing groups above \(\tau/4\) is less than \(K\). For \(R=0\) the same induction retains every nonzero entry. This guarantees inclusion at the finest level without knowing the threshold.

At the leaves use a separate set of independent point-estimator repetitions on the original tensor \(X\), with no group signs, and take their median as the stored value. Union bound after median amplification over the \(N\) possible coordinates gives simultaneous absolute errors at most \(\tau/8\) with probability at least \(1-\delta/2\), including exact zeros when \(\tau=0\). Put zero outside the retained positions, omitting explicit zero outputs. Every omitted entry has magnitude at most \(\tau\). The claimed exact constant-one relative-tail infinity guarantee follows.

No enumeration over \(N\) is used in the algorithm. At a level the decoder evaluates at most \(2^dK\) scores, each by \(M\) point estimates; each estimate adds the fixed layer combination (2) of at most \(O_d((T+1)^{d-1})\) bucket coordinates. Sorting or order selection is on these lists only. All group membership, child and bucket indices can be computed from the actual queried index. The union over all possible groups and coordinates is purely in the proof.

## 3. Literal nonadaptive query volume and implicit maps

At each level and repetition, each term of (2) is a product of bucket maps applied to the aggregated tensor. Composition of the group map (one nonzero signed entry per original index) with the bucket map is still one signed entry per index. The maps of all terms share the appropriate hash and signs, which is essential in (1). They are chosen from the index lengths, \(k,\delta\) and independent seed material before any tensor is observed. No later choice depends on scores or on recovered coefficients.

The unsplit volume of a term with \(\sum u_i\le T\) is at most \(2^{\sum u_i}\le H\), and each dimension is at most the corresponding original axis length by the identity cap. If the literal volume \(V=\prod_i r_i\) exceeds \(k\), partition each bucket axis into consecutive intervals of lengths at most \(b_i\). Fill the \(b_i\)'s in order: use \(b_i=r_i\) until the product would exceed \(k\), then take \(b_i=\lfloor k/\prod_{j<i} b_j\rfloor\), and all further \(b_i=1\). Their product is between (k/2) and \(k\), so the number of boxes is at most \(\prod_i\lceil r_i/b_i\rceil\le2^{d+1} V/k\). When \(V\le k\) keep the original term. Each box is a separate tensor contraction of restricted signed bucket maps, again with at most one nonzero per column. All these restrictions are predetermined; reassembly is just putting the arrays into their proper positions. Neither a full high-volume oracle query nor a sparse output promise outside the compressed shape occurs.

The layer count \(O_d((T+1)^{d-1})\), the bound \(H=O_d(k(1+\log k)^{d-1})\), \(L=O(\log N)\), and \(O_d(\log(2N/\delta))\) repetitions prove the query count and total volume assertions. Tables can be stored densely at their actual capped sizes or as sorted sparse lists with logarithmic lookup; reading/zero-padding the compressed outputs costs near their total volume. All address, counter and sign-generation costs are polylogarithmic.

An explicit source of random maps avoids a hidden scan of an axis. Represent indices by binary strings of length at most \(b=\lceil\log_2 N\rceil\), using a zero bit if \(N=1\). A random binary affine map into \(T\) bits with independent uniform coefficient bits gives pairwise uniform hash values for distinct inputs; the prefix events then have their stated probabilities. Pairwise signs are random affine polynomials on the index bits, with value used as the sign exponent. For 4-wise signs use a random squarefree binary polynomial of degree at most three in the \(b\) bits, with independent uniform coefficients. Its evaluations on any at most four distinct indices are independent fair bits: for each designated index, a product of at most three affine coordinate separators is one there and zero at all the other given indices. The evaluation matrix on the polynomial coefficient space therefore has full row rank. This is an elementary finite construction using \(O(b^3+Tb)\) bits per independent seed, with polynomial evaluation cost in (b,T). No finite field search or table of \(n_i\) random values is required. Distinct axes, levels, repetitions and the two sign roles use independent seeds except for the required sharing of bucket tests in a single estimate.

## 4. Absorption into products and arbitrary contraction networks

For \(X=AB\), signed one-sparse maps act on rows of \(A\) and columns of \(B\). For each predetermined query compute its compressed inputs by scanning just the sparse input representations, mapping the single row/column index and sign, collecting identical entries by sorting, and omitting zeros. Every original nonzero contributes to at most one compressed entry per input per query, so input sparsity never grows. This also applies to the split queries of Section 3, whose maps may have some all-zero columns. The maps do not touch the inner contracted dimension. The exact product has at most \(k\) possible entries by the literal box volume, hence satisfies the exact sparse multiplication algorithm's promise irrespective of cancellations. For unequal axis lengths use the rectangular oracle bounds, or pad to the original maximum dimension for the displayed square bound. Only polylogarithmically many calls are needed; their construction cost is \(\widetilde O(m_{\rm in})\) and their decoding cost \(\widetilde O(k)\). A randomized exact sparse multiplication oracle can be amplified per call, with canonical exact output equality, so that its total extra failure probability is at most \(\delta/2\); use \(\delta/2\) instead of \(\delta\) in the sketch theorem. The entire list including these repetitions is independent of observed query values. All calls can run in parallel, or the sparse inputs can be scanned once while accumulating all compressed banks if that memory is available. There is no low-space streaming claim.

More generally, an algebraic contraction is a sum over internal indices of products of entries of a fixed list of input tensors, leaving the prescribed \(d\) free indices uncontracted. Assume each free index belongs to exactly one input tensor. Applying the separable signed maps to the free indices commutes with the internal sums and products, and can be pushed into the input tensor\(s\) that own those indices. Every original nonzero of each input maps to at most one new coordinate because these are one-sparse maps along each occupied free direction. Shared internal indices, including arbitrary topology and repeated incidences, are not altered. Thus the exact sparse contraction oracle with output bound \(k\) can answer each query; the same robust theorem applies without any special graph structure. This conclusion requires the stated free-index ownership. It does not assert a general transform for nonlinear or non-multilinear operations.

The sketch/decoder argument uses only signed sums, integer coefficients depending on fixed \(d\), comparisons, indices and exact arithmetic. For integer inputs of word length \(w\), fixed order and fixed contraction network, compressed inputs grow by \(O(\log N_{\rm all})\) bits and products/sums by \(O_d(w+\log N_{\rm all})\) bits, where \(N_{\rm all}\) bounds all index-domain cardinalities including internal ones. Therefore the exact finite-bit analogue holds whenever the sparse oracle supports those widths, with the explicit polylogarithmic sketch overhead. Common-fixed-grid dyadics follow by carrying the known grid scale. Arbitrary independent rational denominators or huge independent floating exponents are not covered by this bit claim. The proof otherwise works on the exact RealRAM.

A direct consequence, if an output consisting of exactly \(k\) retained coordinates is desired and a \((1+\epsilon)\) relative Frobenius tail approximation suffices, is to reduce the pointwise error to \(aR/\sqrt{k}\) with \(a=O(\epsilon)\). Apply the theorem at \(k'=\min(N,\lceil k/a^2\rceil)\), using \(\|X_{-k'}\|_F\le R\), or exact recovery if \(k'=N\). Keep the \(k\) largest magnitudes of its approximation. If \(S,T\) are the true and chosen \(k\)-sets, each missing \(x_s\) has magnitude at most \(\lvert x_t\rvert+2aR/\sqrt{k}\) for a bijection with extra \(t\)'s. Summing squares and using \(\sum_{t\in T\setminus S}|x_t|^2\le R^2\) bounds the missing squared energy penalty by \(4aR^2+4a^2R^2\). The approximation error on the chosen set contributes at most \(a^2R^2\) more, giving the stated relative guarantee. This corollary has the \(k'\) sparse-oracle cost, not the original \(k\) cost.

## Exact controls and limits

The standalone verifier evaluates the literal signed box products and the finite-difference identities with integers/Fractions; the tests check boundary coefficients, all possible prefix collision-length patterns in small orders, covariance and fourth-moment controls, and an actual nonadaptive beam decoder on concentrated sparse/noisy products. They are algebraic checks, not hardware timings or a proof by empirical success. The probability proof above is independent of those test instances.

The complementary [separable-query converse](../separable-query-converse/README.md) proves that a family of different aspect ratios is necessary, even for exact sparse recovery with arbitrary dense separable maps.
