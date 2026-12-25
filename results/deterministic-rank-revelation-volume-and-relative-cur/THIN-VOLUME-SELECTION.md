# Deterministic rank-sensitive column-subset selection at every cardinality

25 December 2026. **Rank-sensitive and all-cardinality extension** of [the exact-coordinate selection theorem](COORDINATE-RRQR.md). This upgrades the square-order bit bound to a thin-input bound and includes all oversampling cardinalities. The central claim concerns ordinary numerical column subset selection.

Let V be n-by-r with exact orthonormal columns, 1<=r<=n, supplied by a sufficiently accurate compact dyadic approximation, and pick r<=k<=n. For each admitted exact bounded-integer MM exponent a, a deterministic algorithm, for every fixed positive arithmetic exponent slack, uses

    O(n r^(a-1+slack) poly(Lenc,log(n/eps)))

actual bit operations (at r=1 use ordinary linear work), and O(log(n/eps)) bounded fixed-grid working precision after input handling, to choose exactly k distinct physical row indices J, with

    tr((V_J^* V_J)^-1) <= r+(1+eps)r(n-r)     if k=r,
    tr((V_J^* V_J)^-1) <= 16 r(n-r+1)/(k-r+1) if r<k<=n.             (A)

The first exact-cardinality quality is inherited from the preceding swap-DPP proof; the second is a uniform constant-factor bound relative to the classical oversampled volume-sampling Frobenius target. k=n is trivial. The selected rows, not their linear combinations, have full column rank. No use of an n-by-n dense projector in the thin algorithm. For full-row-rank wide X of size r-by-n, ordinary stable thin LQ (or Gram normalization under a supplied row-condition upper bound K) transfers the result to original columns: `||X_J^dagger X||_F² = tr((V_J^* V_J)^-1)`, and total time has an extra polynomial log(K) factor if normalizing a conditioned input. The guarantee is deterministic, all k, arbitrary fixed rank, with the exact-r quality sharper. It is not exact FDVS-optimal quality for every oversampling k, no arbitrary numerical rank-sensitive spectrum acquisition, no leverage sparsifier, no hardware claim.

**Prior gate:** Kozyrev--Osinsky arXiv:2610.08576v1 (October 2026), §1.4 and Theorem 1 give deterministic FDVS O(nkr) arithmetic, achieving r(n-r+1)/(k-r+1) exactly as a quality bound (with faster structured implementation assumptions as discussed there). At k=r, this companion improves n r² to n r^(a-1+slack) while retaining the quality up to 1+eps, and the same running time works for all oversampling k with a constant factor. The [exact-coordinate theorem](COORDINATE-RRQR.md) explicitly credits projection DPP/volume sampling, LDL conditioning Poulson 1905.00165, Gu--Eisenstat and the 2025--26 randomized/greedy literature. The randomized fast DPP dynamic sampling 2024 does not provide our deterministic inverse-trace-preserving selector. No assertion that this is a new expected volume-sampling quality identity. The new mechanisms are a low-rank Schur jet carry with global conditioning guard and a cardinality/conditioning simultaneous deterministic potential from two first derivatives, with no high-degree coefficient extraction. Fresh direct 2025--26 arXiv/GitHub searches found no equal-scope deterministic thin near-MM algorithm.

## 1. Oversampling: two analytic laws suffice without high-degree determinant coefficients

The preceding exact-cardinality proof used the p law of a projection DPP of P=VV*, followed by a uniform single swap. Here fix k>r, set m=n-r, h=k-r, and choose q=h/(2m) in (0,1/2] (if k=n we can simply return all). In implementation approximate q by a dyadic within a fixed small relative constant, conservatively round DOWN so q<=h/(2m) and q>=.99 h/(2m), or use exact rational scalar q with dyadic arithmetic error guards. We use exact rational q for exposition.

Base law p_q: sample an r-set H from the projection DPP then independently add each of its absent coordinates with probability q. This is the ordinary DPP with marginal kernel

    K_q=q I+(1-q)P.

One proof is that every subset inclusion moment expands as det of qI+(1-q)P by multilinearity of principal minors. For a full J, sum over all H contained in J and use Cauchy--Binet:

    p_q(J)=q^(|J|-r)(1-q)^(n-|J|) det(V_J^* V_J)                  (1)

for |J|>=r, with zero weights if not enough rank. This law never outputs a rank-deficient selected matrix. Define alternative law a_q by choosing uniformly one of the r columns in an orthonormal basis V to drop, drawing the resulting rank-(r-1) projection DPP, then adding independent q-Bernoulli absent coordinates. The mixture is invariant under the basis because Cauchy--Binet gives weight det(P_H)/r for each (r-1)-set H. Consequently for each J with p_q(J)>0,

    a_q(J)/p_q(J)= (q/r) tr((V_J^*V_J)^-1).                      (2)

Here the numerator pre-augmentation sum is e_(r-1)(V_J^*V_J)/r. The other law may have support on sets of smaller rank that the base law never produces. This only helps the upper bounds below, and is not silently discarded from a prefix probability.

Let F be any prefix event of positive base mass. Define

    T(F) = a_q(F)/p_q(F) + (4/h) E_pq[|J|-r | F].               (3)

All terms nonnegative. At empty prefix T=1+(4/h)q m=3. Across the two possible next decisions, the p-positive branches have weighted mean of T at most T(F), since a_q can put extra mass on a p-zero branch and the second term is an ordinary conditional expectation. Thus a deterministic supported branch has T<=T(F), not requiring both distributions to have the same support. Implement robust choices exactly as in the preceding proof: force the larger ordinary branch when the small one has probability <=O(1/n), otherwise choose smaller approximate potential with absolute tolerance c/n. Choose constants such that starting from 3, total inflation is below 3.5. For example threshold 1/(1000n) and candidate score errors <=1/(1000n) suffice. All chosen ordinary pivots have magnitude inverse-polynomial in n. At a full p-positive leaf T<4 implies |J|-r<h, hence |J|<=k, and (2) gives tr inverse <4r/q <=8 r m/h at exact q. If dyadic rounding down q by factor .99 is used, T remains <=3.5 and trace <=(7/.99)r m/h <8 r m/h. Add any remaining physical indices to get EXACT k. This adds PSD rows to V_J^*V_J and cannot increase its inverse trace. Comparing to r(m+1)/(h+1), the bound is at most 16 times the target for h>=1. No random choices are used by the algorithm.

## 2. First-derivative prefix potential and condition guards

There is a constant-size jet for (3), unlike extracting an order-n exact elementary-symmetric coefficient to condition on fixed oversampled cardinality. Start with kernel

    K(s,q)= q I+(1-q)(1-s)P.

Interpret it as independently thinning the r projection eigenvectors each with drop probability s, then augmenting each absent physical coordinate with q-Bernoulli. The law at s=0 is p_q and its derivative at zero is r(a_q-p_q), since exactly one deleted projection eigenvector occurs with first-order probability rs. Every finite prefix probability is therefore differentiable here, including when a_q has mass outside base support, and

    a_q(F)/p_q(F) = 1 + (1/r) partial_s log p_(s,q)(F)|s=0.

Also from (1), the support of the base law does not change with q in (0,1), and

    E_pq[|J|-r | F] = q m + q(1-q) partial_q log p_q(F).         (4)

Track only the two first derivatives of log absolute signed prefix determinant via scalar signed pivot derivatives. The initial matrix jets are base K_q, derivative - (1-q)P for s, and I-P for q. Work in the three-coefficient ring with formal s,t both square-zero and st=0. No mixed derivative needed. Candidate pivot on coordinate i is base conditional diagonal minus exclusion flag, with the same two derivative coefficients. Add each pivot derivative divided by its nonzero base to the accumulated scalar. The potential is computed from (3)/(4), constant work. Formula (4) includes cardinality of FULL completion, not just how many selected so far. Recomputing prefix by inverse is unnecessary.

Condition guard again precedes any delicate computation. At a p-positive prefix with T<4, weighted averaging over its p-positive full completions ensures some full extension J of positive p mass with T(J)<=T(F)<4. By (2), V_J^*V_J >= q/(4r) I. For the base kernel K_q and any chosen prefix I included E excluded, inclusion block (K_q)[I,I]>=q I, and exclusion block (I-K_q)[E,E]>=(1-q) q/(4r) I. Indeed for J^c, I-P[Jc,Jc]=I-V_Jc V_Jc*, whose smallest eigenvalue is at least lambda_min(V_J^*V_J) (if J^c empty the block is absent), by the identity V^*V=I. These lower bounds survive restriction to I/E. The same signed-block coercivity as the exact-cardinality proof gives polynomial norm bound on inverse of each true processed prefix, uniform in any subprefix. Since q>=c/n, its degree-two inverse powers and (4) coefficients remain polynomial. Candidate inverse for a non-small pivot is polynomial by one-step block inverse even before its potential is accepted. Therefore rounded comparisons yield the promised deterministic guarantee with absolute guard as in preceding §2--4. This is NOT a dependence on any small original numerical singular value of X.

## 3. Thin-input core: O(n r^(a-1+slack)) rather than n^a

The exact-r swap algorithm's four-coefficient conditional kernel, and the oversampling algorithm's three-coefficient kernel, admit the SAME physical low-rank core representation. Write on all currently unprocessed coordinates U

    K_U = d I_U + V_U G V_U^*,                                   (5)

where V remains the original n-by-r orthonormal basis, G is an r-by-r matrix over the respective small truncated ring, and d is a common scalar jet. Exact r starts d=0,G=I. Oversampling starts d=q+t, G=(1-q-t)(1-s)I (in the degree-one ring). Split the fixed physical coordinate order into blocks B of at most r entries. Form only the block K_B from (5), using r-by-r products after padding, and execute the preceding recursively batched coordinate decisions within it; use the corresponding determinant derivative potential. For exact r, when conditioning a block add u D_I+v D_E to its shifted pivot matrix; for oversampling only subtract exclusions. After all decisions in B, let this signed jet matrix W_B=K_B-D_E plus those exact-r flags if applicable. Update

    G_new=G-G V_B^* W_B^-1 V_B G.                                (6)

This is the literal Schur complement for all other unprocessed coordinates, since the off-diagonal coupling from d I is zero. No n-by-n matrix is formed; neither per-index core update nor per-index dot products against ALL remaining rows. All work per block, including exact matrix inverse, local recursive decisions, and (6), is O(r^(a+slack) polylog(n/eps)). There are ceil(n/r) blocks, proving the rank-sensitive bound. The previous fully square recursion is a special case. For r=1 use O(1) sized products. The original basis is only accessed blockwise plus optional initial validation, and all stored core coefficients require O(r²) words beyond basis/indices; within a block the sum of recursive matrix sizes is O(r²) if depth processed serially. This is not a claim about arbitrary exact-rank input retrieval.

The exact core after ANY prefix F can also be expressed directly by original scalar/core jets d,G0:

    G=G0-G0 V_F^* (d I_F+V_F G0 V_F^*-D_E+flag jets)^-1 V_F G0.

This identity follows from formula (5) for the original Schur complement and is valid even if the core becomes singular after enough inclusions. Since ||V_F||<=1 and the accepted prefix inverse is polynomially guarded, every coefficient of G is polynomially bounded independently of the block count. Never invert G. The block inverse W_B is a principal block of the overall inverse of the larger accepted prefix (as appropriate via Schur), so the inverse and derivative guards follow from the exact-r or oversampling condition proof. Both core coefficients and every relevant coupling use fixed-degree expressions.

For literal fixed-grid precision, implement via approximate input Vhat near V and global perturbation analysis. The initial full kernel represented by Vhat differs in each coefficient from the reference by zeta times a polynomial. At a block, local recursion forms a rounded K_B; selection errors are controlled by the preceding proof's local right-subblock perturbation invariant. That local decision computation does not overwrite the original stored core. Form the next-core update from the original base block K_B derived from current Vhat,G, with the SAME accepted diagonal flags, computing ordinary inverse and all jet operations to uniform local absolute error zeta' (including any error in forming K_B). Polynomial local sensitivity of (6) makes this possible with O(log(n/eps)) grid bits. Any core round error E at the block end changes the exact conditional future kernel by Vhat_U E Vhat_U*, which is a perturbation embedded on the original not-yet-processed coordinate block. It leaves all prior signed pivot blocks and couplings unchanged. Thus along the full computation, the accumulated original perturbation coefficient norm is at most zeta times poly(n) plus O(n zeta') (and local right-ancestor depths O(log r) within a block). The exact conditional kernel jets for SAME accepted flags depend on this overall perturbation by only a fixed polynomial thanks to global prefix inverse guards, not a product of n conditioning factors. The exact core itself may be compared to its original-reference expression to bound actual magnitudes; equivalently the core round error accumulates via the same formula using original block couplings, and the next-step input polynomial bounds follow by bounding the r-dimensional updates together with a persistent auxiliary core.

Here is a precise guard of the last assertion without assuming a global future kernel norm controls G on a near-null V_U. Augment the conceptual original matrix by an auxiliary r-coordinate block that is never selected. Use cross K_(i,aux)=Vhat_i G0 and K_aux,aux=G0. With exact flags only on physical prefix coordinates, the auxiliary conditional block is EXACTLY G after Schur, and its couplings to future physical coordinates are Vhat_U G. An error E in (6) corresponds to adding [Vhat_U;I] E [Vhat_U;I]^* on future plus auxiliary coordinates, with coefficient norm <=C||E||. Thus the same telescoping perturbation invariant bounds the actual core through the auxiliary block of the original conditional jet, with no circular small-eigenvalue of V_U argument. The auxiliary block is just an analysis device and r-by-r stored core; no full augmented n-by-n input is built. Guards for derivatives of its Schur use only the already verified physical-prefix inverse; the auxiliary base need not be a DPP kernel. The local physical kernel and auxiliary can both be computed from the core with exact small products then rounding. This closes actual O(log(n/eps)) grid precision even across n/r sequential blocks, not merely log-polynomial word size.

## 4. General wide full-row-rank matrices and exact fixture scope

For tall thin V with columns orthonormal, statement (A) is immediate. For X full row rank, X=L V^* with L invertible (thin LQ/polar). If one supplies condition bound K, form X X* in r-by-r products across blocks and compute guarded inverse square root on r order, allowing precision polynomial in log K; V=X*(XX*)^-1/2. Alternatively use ordinary stable thin LQ by row/column block QR. All work O(n r^(a-1+slack) poly(Lenc,log(nK/eps))). With hypothetical exact V in the proof and sufficient stored accuracy, the returned J is a valid original physical selection; X_J= L V_J^* full row rank and X_J^dagger X=V_J(V_J^*V_J)^-1 V*, giving its Frobenius norm squared exactly the inverse trace. For prescribed exact r the quality is 1+eps above classical inverse-trace objective, and for oversampling all k constant approximation. This improves the dimension/rank exponent of deterministic volume subset selection without solving the NP-hard exact volume optimization. The algorithm also yields the rank-r original-column QR theorem of the previous packet. No new ordinary MM exponent or arbitrary huge-scale claims.

Exact controls check the oversampled DPP augmentation/drop derivative identity, literal conditional expectation and prefix potential at all small masks, two first-derivative jets, actual exact and fixed-grid rank-sized core carry, exact cardinality and trace inverse at r and k>r. The exact finite controls supplement the mathematical proof.
