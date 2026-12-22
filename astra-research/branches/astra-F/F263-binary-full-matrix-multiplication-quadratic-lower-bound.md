# F263 — Binary full matrix multiplication: 3n²−O(n^{3/2}) lower bound for quadratic circuits

**Prior-art update:** See F265. The November 2026 published 9/4 exponent claim, if used, implies stronger asymptotic formal and functional-quadratic bounds. This note gives an independent proof and compares its error term to historical results, not a current asymptotic rank record.

**Theorem.** For n≥1, let Q₂(n) be the least number of products of two affine linear forms in the joint entries of X,Y needed to compute all entries of the ordinary n×n product XY over F₂, with arbitrary affine-linear combinations of inputs and those products for outputs. This includes the usual homogeneous quadratic model, and every bilinear tape is a special case. Then for every integer 1≤t≤n,

    R_F2(MM_n) ≥ Q₂(n) ≥ 3n² − n(2^t−1) − 2n²/2^t,                 (1)

with rounding up if not integral. In particular

    Q₂(n) ≥ ceil(3n² − 3n^{3/2} + n).                              (2)

When n=2^(2t−1), (1) is 3n²−2√2 n^{3/2}+n, on that subsequence. It applies to *all* outputs and all inputs, not a probe and not a restricted tape family. This is not a bound for unrestricted arithmetic circuits of arbitrary depth, not a border-rank bound, and not an improvement to the exponent of matrix multiplication. The improvement over the explicit error term in Shpilka's binary Theorems 1–3 is from n^{5/3} to n^{3/2}. Reservation: absence of stronger independently valid finite-field results in the literature is not a theorem.

## 1. Binary code from a quadratic output bank (Shpilka's Lemma 8, polarization form)

Take r product gates L_j(X,Y)M_j(X,Y), with coefficient vector C_j (an n×n matrix of coefficients in all outputs) and possible affine-linear residual in the outputs. For Z∈Mat_n, put γ_j(Z)=Σ_{i,k}(C_j)_{i,k}Z_{i,k}. The pairing with the target output is Q_Z(X,Y)=Σ_{i,k} Z_{i,k}(XY)_{i,k}. Polarize any function Q on the joint vector u=(X,Y) by
    B_Q(u,v)=Q(u+v)−Q(u)−Q(v)+Q(0).
Affine-linear terms cancel. A product of two affine-linear forms polarizes to L_j^lin⊗M_j^lin + M_j^lin⊗L_j^lin, a bilinear form of matrix rank at most two, also in characteristic two. In the target, order X,Y variables separately. The polar matrix has diagonal blocks zero and off-diagonal blocks H,H^T, where H represents the mixed pairing of X against Y. By arranging the common inner index of X and Y, H is block diagonal with n copies of Z, so the polar rank is exactly 2n rank(Z). Therefore
    wt(Γ(Z)) ≥ n rank(Z),  where Γ(Z)=(γ_1(Z),…,γ_r(Z)).
This follows since only the counted active gates contribute, of rank at most two each. Thus the γ_j span Mat_n^*: if they all vanish at Z then rank(Z)=0. This proof works even when the circuit is asserted to agree only as a function on F₂ inputs, because polarization is computed from its evaluations. It uses no division by 2 and no assumption that the gates themselves are bilinear.

## 2. Grouped Boolean-support lemma

Suppose a polynomial P in finitely many Boolean variables, grouped into N disjoint groups, has total degree at most D, and has some nonzero evaluation on the Boolean cube. Replace every x_i^m (m≥1) by x_i in each term; this preserves cube values and does not increase degree. The resulting multilinear polynomial is nonzero, as it has the same nonzero evaluation. Choose one monomial with nonzero coefficient. Its support meets at most D groups. Set every variable in all other groups to zero. This removes monomials that use those variables, and cannot change the chosen monomial coefficient. The resulting multilinear polynomial is nonzero and is also nonzero **as a cube function**: if a multilinear polynomial were zero at every vector 1_S, its coefficient c_S would be zero by induction on |S| in P(1_S)=Σ_{J⊆S} c_J. Consequently a nonzero evaluation exists using only those ≤D groups. In particular this lemma is not an invalid appealing-to-genericity argument over F₂.

Choose N=n² independent forms among the γ_j (distinct gate slots). Equip Mat_n with their dual coordinate basis B_1,…,B_N. Write each of t matrix variables Z_1,…,Z_t in that coordinate basis. Group their t coordinates together at each index k of the basis. Consider the Boolean-function certificate

    P(Z_1,…,Z_t) = ∏_{0≠a∈F₂^t} det(Σ_i a_i Z_i).

Its total degree is at most D=n(2^t−1), not n times the number of unordered pairs in a size-2^t set. The reason is that an additive subspace has only 2^t−1 distinct nonzero differences. It has a nonzero evaluation: represent multiplication by elements of F_(2^n) on that n-dimensional binary vector space, and take t linearly independent elements. All nonzero sums give invertible maps. Coordinate change into the chosen B_k basis preserves this functional witness. The support lemma yields an evaluation of P where all the Z_i are in the span of at most D common B_k, leaving at least N−D designated gate slots identically zero on W=span(Z_1,…,Z_t). Nonzero P ensures all nonzero combinations give invertible matrices, and in particular the Z_i are linearly independent. If D>N the numerical bound still follows using |J|≤min(N,D).

## 3. Count and minimize

For uniform Z∈W, probability of an invertible Z is exactly 1−2^(−t); Z=0 otherwise. Its expected code weight is at least N(1−2^(−t)). On the other hand at least N−|J| gate slots vanish identically, and every other slot's linear form is either zero on W or has nonzero probability precisely 1/2. Hence
    N(1−2^(−t)) ≤ (r−N+|J|)/2 ≤ (r−N+D)/2,
giving (1). There is no assumption of independence between the gate forms or their events. For (2) choose x=2^t within a factor √2 of √(2n), with ties chosen in 1≤t≤n (n=1 choose t=1). Indeed √(2n) is within factor √2 of the range [2,2^n], since 2^n≥2√n for n≥1, and in any gap consecutive powers differ by 2. Write u=x/√(2n). Then n x+2n²/x=√2 n^{3/2}(u+1/u)≤3n^{3/2}. This proves (2). For n=256 the optimized exact lower from (1) is 184,576. The theorem concerns both quadratic and bilinear models, and only the stated additive deficit versus 3n².

## 4. Primary references and searches to avoid false baselines

- Amir Shpilka, *Lower Bounds for Matrix Product*, SIAM J. Comput. 32 (2003), 1356–1369, [DOI 10.1137/S0097539702405954](https://doi.org/10.1137/S0097539702405954), [arXiv:cs/0201001](https://arxiv.org/abs/cs/0201001). Lemma 3 is the grouped polynomial-coordinate compression idea, Lemma 6 multiplies determinants over all pair differences of k separately chosen matrices, Theorems 1–3 give the explicit O(n^{5/3}) error, and Lemmas 7–8 give respectively the bilinear and quadratic code transfers. The tightened counting here comes from choosing an entire additive linear subspace, which has only 2^t−1 differences and a division-field functional witness, then averaging directly on the subspace.
- The frequently repeated 3n²−2√2 n^{3/2}−3n title claim of Massarenti–Raviolo is explicitly withdrawn: [2014 corrigendum, DOI 10.1016/j.laa.2013.12.009](https://doi.org/10.1016/j.laa.2013.12.009), also [author repository PDF, p. 11](https://sfera.unife.it/bitstream/11392/2396140/1/Mas_Rav.pdf#page=11). The replacement estimates are in [arXiv:1211.6320v2](https://arxiv.org/abs/1211.6320v2); they have a binomial-in-p error coefficient, not the withdrawn small order.
- The 3n²−4n^{3/2}−n number from an early Landsberg version was likewise corrected. [Landsberg arXiv:1206.1530v2](https://arxiv.org/abs/1206.1530v2), published [DOI 10.1137/120880276](https://doi.org/10.1137/120880276), explicitly notes the previous mistake and gives instead (3−1/(p+1))n²−(1+2p·binom(2p,p−1))n. Neither old headline can be used as a valid comparator.
- Recent technical literature still cites Shpilka for the 3n²−o(n²) binary bound: [Chengu Wang, arXiv:2603.07280v11 introduction](https://arxiv.org/abs/2603.07280v11) and [Conditional Complexity Hardness, STACS 2026, introduction](https://drops.dagstuhl.de/storage/00lipics/lipics-vol364-stacs2026/html/LIPIcs.STACS.2026.28/LIPIcs.STACS.2026.28.html). Searches for newer valid 3n²−O(n^{3/2}) ordinary binary rank/quadratic estimates did not identify one; this is not exhaustive and no world-priority claim is made.

## Replay

Run python3 f263-replay/check_polar_shortening.py. It independently verifies 480 target polar ranks on ordinary square and rectangular coefficient matrices, 384 gate polar rank bounds, 128 sparse full-rank planes in random coordinate banks (including cases where the support budget is strictly below n²), and 4,995 integer-power optimization checks. Odd tests in the replay are ancillary; the theorem and prior-art comparison in this note are **binary**. The nonvanishing/weight argument above is the proof; the finite replay serves to falsify indexing, rank, budget and constant errors.
