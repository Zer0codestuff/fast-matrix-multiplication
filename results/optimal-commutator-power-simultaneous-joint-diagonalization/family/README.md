# The optimal commutator power simultaneously for arbitrary finite families
28 December 2026. **Main theorem.** For any m self-adjoint n-by-n contractions X_1,...,X_m over R or C let
    Delta = [ sum_{i<j} ||[X_i,X_j]||_F²/n ]^(1/2).
There are self-adjoint commuting contractions Y_i on the SAME n-space and over the SAME field satisfying
    (1/(nm)) sum_i ||X_i-Y_i||_F² <= C Delta log(2+1/Delta).       (1)
The constant C is absolute, including dependence on m. For Delta=0 or m=1 return the given family. If Delta>=1 the zero family suffices. In particular with all normalized pair commutator norms at most delta, the normalized root-mean-square simultaneous error is O(sqrt(m delta log(2+1/(m delta)))) when m delta<=1 (using a larger constant), rather than losing a power at every new matrix. The exponent 1/2 is optimal as a supremal power by the 2-by-2 pair scaling example in the companion two-matrix proof. We do not prove the log-free endpoint.

There is an actual Las Vegas arithmetic algorithm, expected
    O(m n³ log(2n) log(2nm/Delta) + m² n³)
work for 0<Delta<1; no exponentially large dilation or frame is formed. Unit-cost arithmetic, square roots, comparisons and random bits, no exact large-degree algebraic eigenvalue primitive. The verified output is a common orthonormal diagonalizing basis and actual real diagonal coefficients. No bit or hardware-speed claim. The two-matrix deterministic theorem and exact frame rounding are in the [two-matrix companion](../pair/README.md), with full proof and exact fixture.

Priority: [Bansil–Kachkovskiy 2608.31000v1](https://arxiv.org/pdf/2608.31000v1) Theorems 1.1–1.3 and Corollary 1.4 give 1/3 for two under the stronger constraint that the first perturbed matrix commute with its original, and exponent 1/(3^(m-1)) in norm for general families. Their Introduction credits earlier [Glebsky 1002.3082](https://arxiv.org/abs/1002.3082) and Filonov–Kachkovskiy methods. Their constrained lower does not apply here. [Kachkovskiy–Safarov 1403.2021v2](https://arxiv.org/pdf/1403.2021v2) proves power 1/2 in operator norm for two and develops a smooth normal extension; operator-norm simultaneous three-matrix statements can be obstructed, as recorded in Bansil–Kachkovskiy §1.2. Our output is in normalized Frobenius norm with no commutation constraint with the originals. The sequential positive-partition measurement dilation, implicit Parseval rounding potential, and removal of the dimension log by truncating the remaining rank constitute the new unrestricted family theorem. Standard spectral calculus and the probability chain of successive measurements are not new claims. Current direct arXiv/GitHub 2025–26 searches for unrestricted normalized-HS optimal power and this simultaneous bank compiler did not identify equal-scope work; this is a bounded gate.

## 1. Commuting dilation, with only polynomial dependence on family size
Assume 0<Delta<1. In each Xi's spectral coordinates use the normalized hat functions phi_j and clipped centers alpha_j from §1 of the two-matrix proof, mesh h=sqrt(Delta). Set F_ij=phi_j(X_i) self-adjoint and use only nonzero hats. Then sum_j F_ij²=I, at most 2n occupied hats at each i, ||(alpha_ij I-X_i)F_ij||_F² summed over j <=nh², and for every X_l
    sum_j ||[X_l,F_ij]||_F² <=16 ||[X_l,X_i]||_F²/h².
These are literal eigenbasis squared entry bounds.

For a label tuple j=(j_1,...,j_m), define J_j=F_(m,j_m)...F_(1,j_1). The stacked operator J=(J_j)_j is an isometry, by summing j_m first, then back to j_1. Define T_i on the huge conceptual direct sum to be scalar alpha_(i,j_i) on block j. All T_i commute and are contractions. For each i, the difference T_i J-J X_i has tuple entries
    F_m...F_(i+1) (alpha_i I-X_i) F_i ...F_1
    + sum_{l<i} F_m ... F_(l+1) [X_i,F_l] F_(l-1)...F_1.
Here abbreviate F_k=F_(k,j_k), alpha_i=alpha_(i,j_i). This follows by moving X_i left from the far right through F_1,...,F_(i-1); it commutes with F_i. In the first term's stack Frobenius square, all later and earlier labels can be summed out exactly: left summation uses sum F_k*F_k=I, right summation uses sum F_k F_k*=I and cyclicity of trace. The same holds for each commutator term, leaving only its own sum. Triangle inequality in the stacked Hilbert space gives
    ||T_i J-J X_i||_F <= sqrt(n)h + 4/h sum_(l<i)||[Xi,Xl]||_F.
Consequently by Cauchy–Schwarz on at most m summands,
    E:=sum_i ||T_i J-J X_i||_F² <= 2nm h² +32nm Delta²/h²
                              <=34nm Delta.                  (2)
No independence between the operators is intended.

Index a frame column by a tuple j and a final standard basis coordinate k, u_(j,k)=J_j*e_k. It is Parseval: sum uu*=I. Let C_i=J*T_iJ and M=J*(sum_i T_i²)J. Each C_i is a self-adjoint contraction. We have
    sum_i ||C_i-X_i||_F² <= E,
    Phi_0=Tr(M)-sum_i||C_i||_F²
         =sum_i||(I-JJ*)T_i J||_F² <= E.                    (3)
Indeed the off-subspace terms annihilate J X_i.

## 2. Simultaneous same-dimensional rounding and a verifiable bound
Given a remaining orthogonal projection Q of rank r, write B_i=Q C_i Q and Phi(Q)=Tr(QM)-sum_i||B_i||_F². For each label tuple and coordinate with Qu!=0, v=Qu/||Qu||, probability p=||Qu||²/r defines a probability distribution and E vv*=Q/r by Parseval. The frame identity for each real diagonal label alpha_i is
    sum_(j,k)||B_i Q u-alpha_i Q u||²
       = Tr(Q J*T_i² J)-||B_i||_F².
Expansion uses C_i=sum alpha_i u u*, and the Parseval identity. Sum over i: the right side is Phi(Q)>=0. Set a(v)=sum_i(||B_i v||²-(v*C_i v)²)>=0, so E a(v)<=Phi(Q)/r by minimizing each scalar residual. On removal Q'=Q-vv*, exact Hermitian block splitting gives
    Phi(Q')=Phi(Q)-v*Mv+sum_i [2||B_i v||²-(v*C_i v)²],
    E[Phi(Q')|Q]=(1-1/r)Phi(Q)+E[a(v)|Q]<=Phi(Q).
The conditional statement holds for every actual Q, so adaptive choices cause no issue. Select such vectors at random until remaining rank r0=floor(n Delta) below n, then complete Q by any orthonormal basis. The diagonal retention of each C_i in the resulting common basis defines Y_i (each a contraction). Each selected vector removes exactly 2a(v) of off-diagonal squared mass summed over i. The terminal off-diagonal loss is at most m r0. Conditional expectation and the nonincrease yield
    E_random sum_i||C_i-Y_i||_F² <=2 Phi_0 H +m r0,
    H=sum_(r=r0+1)^n 1/r <=1+log(2/Delta).
With (2),(3) and squared triangle inequality this proves the expected bound C nm Delta(1+H). Markov gives an actual good output with probability at least 1/2 using an explicit doubled bound, e.g. 10000 nm Delta(1+H) also covers the finite arithmetic approximation below. Compute and check the actual squared error to original X_i; accept only below that threshold. Retrials are fresh, expected at most two, and every accepted output has exact commuting basis. This is a charitable upper bound, not a random failure claim for the accepted result.

## 3. Polynomial arithmetic without generating the conceptual frame
Use actual Jacobi approximate diagonalization of each X_i as in the two-matrix proof, with Frobenius error <= Delta sqrt(n)/(100m), returning exactly orthogonal basis W_i and literal Rayleigh diagonals. Write Xtilde_i=W_i diag(x_i) W_i*, a contraction. Then
    ||[Xtilde_i,Xtilde_j]-[X_i,X_j]||_F
          <=2||Xtilde_i-X_i||_F+2||Xtilde_j-X_j||_F
          <= Delta sqrt(n)/(25m).
Thus the aggregate normalized commutator of the approximate family is at most (1+1/25)Delta by triangle inequality in the pairwise stack. Use dyadic h within [sqrt(Delta)/2,sqrt(Delta)], find occupied hats by binary search (no enumeration of empty intervals), and apply §§1–2 to Xtilde. The budget E in (2) increases by at most factor 5, and approximation back to original X_i adds only O(nm Delta) to the squared triangle bound. All J,F definitions below are made with those actual finite arithmetic diagonal banks. The spectral setup is O(m n³ log(2n) log(2nm/Delta)) by the exact-Jacobi heap argument. No exact algebraic eigenvalue computation is assumed.

Define linear channels E_l(H)=sum_j F_lj H F_lj, each unital. In W_l coordinates, this channel is entrywise multiplication by the known kernel K_ab=sum_j phi_j(x_a)phi_j(x_b) (at most two products per pair), followed by changing basis back. Thus one channel costs O(n³) arithmetic. By summing the conceptual labels from the right, with D_i^(p)=sum_j alpha_ij^p F_ij² for p=1,2 computed in W_i coordinates,
    C_i= E_1(...E_(i-1)(D_i^(1))...),
    M= sum_i E_1(...E_(i-1)(D_i^(2))...).
All are physical n-by-n matrices; O(m²n³) operations. Store C_i and M.

**Exact conditional column sampling with only vectors.** Maintain any actual orthonormal basis W_Q of the remaining range Q. Choose one of its columns w uniformly (integer random bits and rejection), so E ww*=Q/r. For l=1,...,m select j_l with probability ||F_(l,j) w||² (these sum to one), update w to F_(l,j_l)w normalized by that positive length. In W_l coordinates the squared weights are accumulated in O(n) operations using the at-most-two hats per coordinate; the basis changes and updated vector cost O(n²). Finally choose k with probability |w_k|² and form the actual unnormalized frame column u=F_(1,j_1)...F_(m,j_m)e_k by applying the labeled factors in REVERSE stage order, at O(m n²) cost. Telescoping normalization probabilities, conditional on initial w0, give the joint outcome probability |e_k* J_j w0|². Averaging the initial uniform basis column gives ||Q J_j* e_k||²/r, exactly the probability p used in §2. Outcomes with Qu=0 have probability zero. Form v=Qu/||Qu|| with the actual Q basis. Rotate its coordinate unit vector to the last coordinate by one exact unitary Householder operation (or at most r plane rotations, applied to columns); discard that last transformed column and retain v as selected. This updates W_Q and Q in O(n²). In the real case all operations preserve real vectors.

To sample a finite list of nonnegative exact real probabilities, use independent unbiased binary bits to refine a uniform dyadic interval in [0,1] until wholly inside one probability interval. Given L endpoints the probability of ambiguity after b bits is at most 2L 2^-b, so expected O(log(2L)) bits; binary search cumulative sums uses O(log(2L)) comparisons per bit. Zero-mass labels are never returned, and infinite exact ties have probability zero. Here L<=2n+2, so the scalar sampling work is absorbed by the vector cost O(m n²) per selected vector. The actual probability computation has no conditioning on unknown eigenvalues.

At most n selected vectors per trial, O(m n³) work, plus cubic orthonormal completion. Computing diagonal retentions and checking total squared error costs O(m n³) using explicit matrix arithmetic. The checked bound depends on known Delta,H and n,m only. This yields the stated expected running time including setup. The gigantic conceptual direct sum is used only in the proof, never stored or enumerated. The frame sampling avoids any assumption of independent row labels, uniform random orientation of an adaptive subspace, or availability of a quantum measurement oracle.
