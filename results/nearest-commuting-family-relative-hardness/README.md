# Constant relative-gap hardness of optimal joint diagonalization and nearest commuting Hermitian matrix families

28 December 2026. **Theorem.** Unless P=NP, no polynomial-time approximation scheme exists for global orthogonal (unitary) approximate joint diagonalization of a family of symmetric (Hermitian) matrices in squared Frobenius error. This holds even with O(log n) input matrices of order n, each with a bounded number of nonzero entries per row, positive definite with condition number at most 3 (or arbitrarily near 1), and with rational (Gaussian-rational) entries of polynomial bit length. In particular no PTAS exists for the actual nearest commuting family in the same norm. The gap is a fixed absolute multiplicative factor greater than one; the input and threshold have polynomial numeric magnitude after common rational rescaling. This is a global optimization hardness theorem, not a local convergence or approximate-commutation theorem. We do not settle the case of two input matrices, nor the best normal approximation of a single nonsymmetric matrix.

## 0. Direct prior and scope

The standard objective and equivalence to the nearest commuting family are classical; see Glashoff–Bronstein, [1305.2135](https://arxiv.org/abs/1305.2135) and the formulation of Bronstein–Glashoff–Loring, [Making Laplacians commute](https://arxiv.org/abs/1307.6549) (2013). Colombo–Vlassis, [NeurIPS 2016, p.2](https://proceedings.neurips.cc/paper/2016/file/7884a9652e94555c70f96b6be63be216-Paper.pdf), give the joint optimization and say that global optimization is expected to be hard, but do not give an approximation-hardness reduction. He–Kressner [2212.07248](https://arxiv.org/abs/2212.07248) give robust approximate joint diagonalization when a near-commuting model is given; this is not global relative optimality. The direct recent orthogonal partial formulation is [2409.02005](https://arxiv.org/abs/2409.02005). The unrelated recent tensor superdiagonal-energy problem is [2612.02869](https://arxiv.org/abs/2612.02869). Our bounded repeated primary arXiv/GitHub/2025–26 searches found no equal-scope relative-gap hardness theorem for the matrix-family objective. This is not a claim that arbitrary nonconvex orthogonal optimization first becomes hard here.

The sole external hardness input is Petrank, [The Hardness of Approximation: Gap Location, Computational Complexity 4 (1994), Theorem 4.4, manuscript p.18](https://csaws.cs.technion.ac.il/~erez/Papers/gap.pdf#page=18): for B >= 3, bounded three-dimensional matching has a hard gap at location one. Thus for a fixed B=3 there is a fixed rational gamma>0 such that distinguishing a perfect matching of q disjoint triples on three q-element parts from a maximum matching of size at most (1-gamma)q is NP-hard, even with degree at most B. We use only this classical combinatorial source. The weighted clique simplex optimization below is a strict-support variant of classical Motzkin–Straus; its exact stability is proved here.

## 1. Bounded-degree graph with disjoint versus intersect-once clique choices

Start from the promised gap instance with m triples and three parts of size q. There are m <= Bq triples. Form a four-uniform exact-cover instance as follows. Make four disjoint copies of the original elements. For each original triple e and copy i, add a new private dummy vertex d(e,i) and the 4-set e in copy i union {d(e,i)}. Add the dummy-only set {d(e,1),...,d(e,4)} for each e. This gives U=12q+4m elements and S=5m sets. In a YES instance choose the same original perfect matching in all four copies and choose the dummy-only sets for every unselected original triple. This is a genuine perfect cover. In a NO instance, every disjoint family of 4-sets leaves at least 12 gamma q original-copy elements uncovered, independently of the dummy choices. This follows by restriction to the actual disjoint 3-sets in each copy. Each original-copy element has incidence <=B and each dummy incidence 2.

Construct a simple graph G on these U external vertices plus 16 private vertices per 4-set e. Index e's private vertices by (i,j), 1<=i<=4 and 0<=j<=4 with j != i. Order e's four external elements u_1,...,u_4 arbitrarily. Edges are the union of the following cliques:
* four row cliques R_i = {(i,j): j != i};
* one all-private extra column C_0 = {(i,0): 1<=i<=4};
* four external column cliques C_j = {u_j} union {(i,j): i!=j}, j=1,...,4.
Every displayed clique has four vertices. There are no other edges. Private vertices are distinct across sets, and no edges between external vertices exist.

Every K4 is one of these displayed cliques, and no larger clique exists. To see the first assertion for an all-private clique, it lies inside a single gadget and two different vertices sharing a row (column) but not a column (row) force every other common private neighbor to be in the same row (column). If the clique contains an external vertex, all remaining vertices belong to a single gadget, and this external vertex has neighbors only in its one column of that gadget. This also proves the maximum size assertion. Distinct K4's intersect in at most one vertex, inside gadgets by row/column incidence, across gadgets by at most their one external vertex. The maximum degree D is at most max(6,3B,6)<=16. The graph order n=12q+84m <=(12+84B)q.

A selected whole 4-set can be represented by its four external columns and C_0, covering all 16 private vertices and its four external elements. An unselected set is represented by its four rows. Hence YES gives a K4 partition of G. Conversely, in any disjoint K4 packing let u be the total number of uncovered vertices. In a gadget with r selected external columns, the number of unoccupied private vertices is congruent to 16-3r mod 4, since every selected all-private K4 uses four private vertices. If 1<=r<=3, at least one private vertex is uncovered. Thus there are at most u_private such partial gadgets. Keep precisely the fully selected four-sets, discarding the at most 3 u_private external elements covered in partial gadgets. The retained sets are disjoint and leave at most u_external+3u_private<=3u external elements uncovered. In the NO case at least 12 gamma q original-copy elements remain uncovered, so u>=4 gamma q. Consequently every NO K4 packing covers at most (1-g)n vertices, where
    g = 4 gamma/(12+84B) > 0.
This applies to arbitrary packings, not only partitions; n and the number of edges are linear in the original instance size.

## 2. Strict weighted Motzkin–Straus objective and dimension-free near-max localization

For a simplex vector x on G put
    f(x) = sum_i x_i^2 + 4 sum_{ij in E, i<j} x_i x_j.
Its maximum is at most M=7/4, attained whenever the graph contains a K4. Indeed if two nonadjacent coordinates i,j are positive, fix their sum s and all other coordinates and move the mass entirely to one of the two ends. Under the mixture of ends with probabilities x_i/s and x_j/s, the expected objective is f(x)+2x_i x_j because their only quadratic terms are their own squares. In particular a maximizing vector is supported on a clique. On an r-clique the objective is 2-sum x_i^2 <=2-1/r <=M, with equality only on a uniform K4. This proves the upper bound even without a K4, and exact maximum when at least one K4 exists.

We prove the stronger uniform quantitative assertion: every x with f(x)>=M-eta, eta=10^-18, is concentrated on a genuine K4 K, with total mass off K <10^-6 and each on-K mass >1/5. This uses only D<=16, not n.

For any nonedge, the preceding end-mixture identity and global upper bound imply 2x_i x_j<=eta. Choose an index i of maximum mass. Since f(x)<=(1+2D)x_i and f(x)>1, we have x_i>=1/(1+2D)>=1/33. Let O be the complement of the closed neighborhood of i. Every x_j on O is <=(33/2)eta<=17eta. Write s=sum_O x_j. All terms touching O total at most (1+4D)17eta<=1105eta: the diagonal contributes <=17eta, and the sum over edges touching O is bounded by sum_i x_i sum_{j in O cap N(i)} x_j <=D*17eta (edges inside O may be counted twice, harmless). The terms supported on the closed neighborhood have total <=M(1-s)^2 by normalization and the global bound, including the zero case. It follows that
    M-eta <= M(1-s)^2+1105eta,
so s<=633eta.

Let K now denote the indices in the closed neighborhood with x_j>=sqrt(eta). Any two such labels are adjacent, by the nonedge product bound. At most 17 coordinates belong to this neighborhood, so the mass tau outside K satisfies
    tau <= 633eta+17sqrt(eta) < 10^-6.
In particular K is nonempty. Normalize the restriction to K, obtaining y on the simplex. Then ||x-y||_1=2tau. Every partial derivative of f on the simplex lies between 0 and 4, as it is 2x_i+4sum_N(i)x_j, so
    f(y)>=M-eta-8tau.
Since a clique of size <=3 has f<=5/3=M-1/12, K must have four vertices. On K the identity f(y)=2-sum y_i^2 yields
    sum_{j in K} (y_j-1/4)^2 = M-f(y) <= eta+8tau < 10^-4.
Thus each y_j>0.24 and each x_j=(1-tau)y_j>1/5. Strict positive mass outside K is allowed, and no global support truncation of the actual basis was assumed.

## 3. Orthogonality transfers the packing gap to the exact joint diagonalization objective

For an orthogonal or unitary basis Q with columns v_l set x^(l)_i=|v_l(i)|^2. Call a column good if f(x^(l))>=M-eta. Associate to each good column a K4 K from section 2. Two distinct associated K4's cannot intersect: the graph construction says their intersection would consist of one vertex j, and that vertex contributes a term to the inner product of magnitude >1/5. All other terms have absolute sum <=2sqrt(10^-6): split the terms outside the overlap into those outside the first K4 and the remaining terms outside the second K4, and apply Cauchy–Schwarz. This contradicts exact orthogonality, over either field. For any one K4 at most four good columns can be associated with it: Bessel's inequality gives sum_l ||P_K v_l||_2^2<=4, while each associated good column has mass >1-10^-6 in K. The distinct associated K4's therefore give a genuine disjoint packing, so the NO case has at most (1-g)n good columns. Consequently for every orthogonal or unitary Q in a NO instance
    sum_l f(x^(l)) <= (M-eta*g)n.                              (1)
In the YES case take the exact partition and a block-diagonal normalized real 4-by-4 Hadamard matrix on each clique (entries +/-1/2), with columns permuted as necessary. This real orthogonal matrix also works over C. Every column has uniform squared mass on a K4, so the optimum sum is exactly Mn.

Define primitive Hermitian matrices A_alpha:
* one E_ii for each vertex;
* E_ij+E_ji for each edge i<j;
* over C only, the additional i(E_ij-E_ji) for each edge, where this i preceding the parentheses denotes the imaginary unit.
For a real unit vector v use the real bank, and for a complex unit vector v use the complex bank. Then exactly
    sum_alpha (v^* A_alpha v)^2 = f((|v_i|^2)_i).
The real and imaginary off-diagonal forms each are real Rayleigh quotients; over C their squares sum to 4|v_i v_j|^2. The primitive matrices are pairwise orthogonal in the real Frobenius inner product. Their total squared Frobenius norm is C0=n+2|E| (real), or n+4|E| (complex), at most (1+2D)n. For the ordinary joint diagonalization squared loss
    J(Q;A)=sum_alpha ||offdiag(Q^* A_alpha Q)||_F^2
we thus have J=C0-sum_l f(x^(l)). YES has opt C0-Mn; NO has opt >=C0-Mn+eta*g*n.

This is also exactly the minimum squared Frobenius distance to a commuting family of real symmetric or complex Hermitian matrices: such a family has a simultaneous orthonormal diagonalizer, and for each fixed basis the optimal diagonal coefficients are its actual Rayleigh quotients. The latter are positive whenever the original matrices are positive definite. No restrictions on the output eigenspaces, beyond actual orthonormality, enter (1).

## 4. Physical logarithmic-size compression, positivity and a fixed relative gap

Set c=eta*g>0 and let delta be a fixed positive rational <=c/[10(1+2D)^2], using the uniform D=16 if desired. Let h be the primitive-bank size (O(n)). There is a deterministic polynomial-time construction of a sign code C with h columns and L=O(log(2+h)) rows, where L is a perfect square, every entry is +/-1/sqrt(L), all column norms are one, and distinct-column correlations have magnitude <=delta. Indeed choose L a square at least 4 delta^(-2) log(4h) and at most a constant times that threshold plus one. For each already chosen sign column the fraction of all sign vectors violating the correlation criterion is <=2 exp(-L delta^2/2), by the elementary Rademacher Hoeffding bound. The union over <=h previous columns is strictly less than one. Scan sign vectors lexicographically and add any passing vector. Since delta is a fixed constant independent of n, 2^L and the total work are polynomial in h, and all comparisons and coefficients are rational. One can choose L by a binary length bound rather than real logarithms.

Define Z_a=sum_alpha C_(a,alpha) A_alpha. Their total squared Frobenius energy remains exactly C0 by orthogonality of the primitives and unit code columns. For any actual unit v, with w_alpha=v^* A_alpha v,
    sum_alpha |w_alpha| <= sum_i |v_i|^2 + 4 sum_edges |v_i||v_j| <= 1+2D.
The real case uses the same conservative bound. Thus
    |sum_a(v^*Z_a v)^2 - sum_alpha w_alpha^2|
       <= delta sum_(alpha!=beta) |w_alpha w_beta|
       <= c/10.                                                (2)
This is uniform in v, not a probability argument over actual optimizing bases. The primitive support locations are unchanged, so every Z_a has at most D+1 nonzeros per row. Its operator norm is at most 1+2D by the absolute row sum bound for Hermitian matrices. Add a common shift bI, b=2(1+2D), to each Z_a. Then Z_a+bI is positive definite with spectrum in [b/2,3b/2] and condition number <=3. Larger fixed b gives any desired upper bound 1+xi, xi>0. Since the shift affects no off-diagonal element in any orthonormal basis, the squared-loss objective is literally unchanged. The optimum commuting approximants in a chosen basis are also positive definite. Multiply every matrix by sqrt(L) if literal Gaussian-integer or integer entries are desired. This scales squared losses by the positive integer L and changes neither relative gap nor condition number.

By (1) and (2) the compressed shifted YES loss is <=T, and the NO loss >=T+(4c/5)n, where
    T = C0 - Mn + (c/10)n.
The threshold and matrix entries have polynomial bit length, and the construction takes polynomial time. T<= (1+2D)n. A fixed sufficiently small rational e.g. c/[10(1+2D)] therefore makes an alleged (1+e)-relative approximation of the minimized squared Frobenius loss distinguish the YES and NO cases (with ample slack for finite numerical error). This is a genuine relative residual gap, not just a hardness for maximizing diagonal energy or for an exact tie. For distances measured in the unsquared Frobenius norm take a correspondingly smaller constant. The conclusion also holds for arbitrary-near-scalar positive definite contractions by common positive rescaling: that rescales both optimal loss and error tolerance; it is not hardness of the usual absolute-error near-commuting task. No two-matrix or single nearest-normal claim is made.

## Reproduction

The exact fixtures verify literal clique structure, switch and counting gadgets, weighted end-mixture and localization inequalities, real and complex Rayleigh/Frobenius identities, orthogonal YES bases, and code compression/shift invariants using exact rational and Gaussian-rational arithmetic. Independent exact replays reproduced all 18,026 controls byte-for-byte; the proof was independently reviewed. The symbolic proof above covers all input sizes; finite checks do not replace the proof.
