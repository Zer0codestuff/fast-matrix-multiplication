# C1109. Universal pair-additive valuation law for saturated seven-term formal division formulas

This applies to a formal seven-product approximation of **any nonsingular bilinear tensor** \(K^4\times K^4\to K^4\) whose residue satisfies: every nonzero vector in any input yields an invertible linear map. Division quaternion multiplication with cyclic reduced trace has the hypothesis in all three modes. For the general statement demand the same nonsingularity in all three modes; for a nonsingular bilinear map this also follows on cyclic dual modes by testing a nonzero output functional and using input invertibility. No characteristic restriction. Choose primitive coefficient columns in three roles, and scalar weights \(w_i\). Then the valuation data in all three roles are literally the same and determined by **one rational pair potential** \(p_{ij}\), unchanged with term ordering:
\[
  \nu\|A_{ijk}^{\wedge3}\|=p_{ij}+p_{ik}+p_{jk},\qquad
  \nu\det A_{ijkl}=\sum_{\substack{\{a,b\}\subset\{i,j,k,l\}\\a<b}}p_{ab},
 \quad \nu(w_i)=-\sum_{j\ne i}p_{ij}.
\]
Identical formulas hold for the other roles \(B,C\). The potential is uniquely determined by the 35 wedge valuations. Pair-additivity is a necessary valuation identity, not a sufficient realizability or nonsingularity theorem. It does not imply the potential itself is an ultrametric metric.

## 1. Cyclic division forces equal three-wedge and four-determinant values

All four-column determinants in every role are nonzero: cut the complementary triple in a different mode and consider the nonsingular four-term contraction, whose factorization forces both four-column matrices invertible. Therefore every smaller subset is also independent generically. Write \(K_a(I)\) for primitive triple content (valuation of its exterior coordinate gcd), \(D_a(J)\) for quadruple determinant valuation, and \(v_i=\nu(w_i)\).

For disjoint triples \(I,H\) with sole remaining index \(k\), cut using primitive annihilators in distinct modes \(a,b\). The output is primitive, so its unique surviving scalar gives
\[
  v_k+D_a(I+k)-K_a(I)+D_b(H+k)-K_b(H)=0. \tag{1}
\]
Compare \(b,c\) with \(a\) fixed. Thus \(D_b(J)-K_b(J-k)=D_c(J)-K_c(J-k)\) for every \(J,k\in J\). Two triples whose union has four indices have the same difference \(K_b-K_c\); the triple adjacency graph is connected, so that difference is a global constant \(c_{bc}\), and \(D_b-D_c=c_{bc}\) too.

For a primitive triple cut in mode \(a\), the complement \(J\) leaves four rank-one dyads whose contraction determinant is a unit. Substitute (1) into its four scalar evaluations, using mode \(b\) for the other triple \(J-k\). This yields
\[
   D_c(J)-3D_b(J)+\sum_{k\in J}K_b(J-k)=0.
\]
Use either of the other modes as \(c\) with \(b\) fixed, so the duplicate equations force \(D_c=D_a\). Cyclic repetition gives **identical** \(D,K\) in all roles, and \(2D(J)=\sum_{k\in J}K(J-k)\). None of these divisions is in the coefficient field: we only divide integer valuations after deriving equalities.

## 2. A small exact combinatorial certificate

Replace each \(D\) in (1). For each fixed \(k\) the expression
\[
 K(I)+K(H)-\sum_{P\subset I,\ |P|=2}K(P+k)-\sum_{P\subset H,\ |P|=2}K(P+k)
\]
is independent of the complementary partition \(I,H\) of the other six indices. These give 133 explicit homogeneous rows on the 35 triple values \(K\). Append any pair-additive \(K(I)=\sum_{P\subset I}p_P\): all rows vanish and the common expression is \(-2\sum_{j\ne k}p_{kj}\). The converse is the fixed-size exact certificate `python3 fmm_C1109_universal_valuation_pair_certificate.py`: rank of the constraint rows is 14 over \(\mathbb Q\), rank of the 35×21 triangle-vs-pair incidence matrix is 21, and every constraint annihilates each incidence column. Therefore pair-additivity is exact and unique. Substituting it into the earlier expressions gives the asserted \(D,v\). Replay and JSON outputs are pinned separately. The proof does not approximate valuations or require a representation-theoretic dimension claim.

## 3. Application: all-monoheaded quaternion lens with at least three first-splitting levels

Use C1102/C1108. Let \(d_a\) be first scalar splitting depth in mode \(a\), \(r\) its common first transverse slope depth, and \(\delta_a(ij)\ge d_a\) the pairwise low-level gap, equal to \(d_a\) between different first-splitting clusters. For a triple visiting at least two lens levels, low rescaling by \(\varepsilon^{-d_a}\) and transverse rescaling by \(\varepsilon^{-(r+d_a)}\) gives the parabolic frame \(1,\tau,\tau^2\) at first splitting. A repeated lens pair's first normalized divided difference is its true parabola tangent (C1107), so its extra ratio \(\varepsilon^{\delta_a(ij)-d_a}\) must be extracted. Thus
\[
   K_a(I)=r+2d_a+\sum_{\substack{P\subset I,\ |P|=2\\P\text{ lies inside a lens cluster}}}
                                                \bigl(\delta_a(P)-d_a\bigr)
    \quad\text{for every lens-mixed triple.}
\]
The lower bound follows because every unscaled triple wedge needs both low directions and one high direction at minimum (any alternative using two high rows has no smaller scale); after extracting the repeated pair gap, the low-low-high Hermite minor is a unit. For three distinct lens levels the formula forces the same \(d_a=d\) in all modes by §1. For a pair of the same cluster, augment with any outside index; its mixed triple forces the same \(\delta_a(ij)=\delta(ij)\) in all roles. Write \(g=r+2d\).

Except for profile \((5,1,1)\), the mixed-triple rows of the incidence map already have rank 21 in every 7-index partition with at least three lens levels, verified exactly by the same certificate. (For \((5,1,1)\) the rank is 20.) Hence in each nonexceptional such profile
\[
 p_{ij}=g/3+\delta(ij)-d
\]
where \(\delta(ij)=d\) on different lens clusters. Therefore every four-minor valuation is exactly \(2g+\sum_{\{i,j\}\subset J}(\delta(ij)-d)\), and \(v_i=-2g-\sum_{j\ne i}(\delta(ij)-d)\). This is a new scalar normalization for the monoheaded parabolic regime, not an exclusion: the fourth physical row and the higher-order alternator still need to be controlled. In the easiest all-distinct lens case all those corrections vanish; the fourth independent direction first appears at depth \(g=r+2d\), and every full minor attains that Smith profile. One cannot reuse the multiheaded \(0,0,r,r\) rescaling or its grade-one alternator unchanged.
