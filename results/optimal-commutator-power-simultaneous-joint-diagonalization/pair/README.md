# The optimal commutator power in the normalized Frobenius Rosenthal–Halmos problem
28 December 2026. **Theorem (deterministic, constructive).** Let X,Y be arbitrary n-by-n self-adjoint contractions, over R or C, and let d=||[X,Y]||_F/sqrt(n). There are commuting self-adjoint contractions X',Y' over the SAME field and dimension with
    (||X-X'||_F²+||Y-Y'||_F²)/n <= C d log(2+1/d).
For d=0 take the given pair. Thus the supremal dimension-independent power of the normalized Hilbert–Schmidt commutator is exactly 1/2, rather than the previous 1/3, and the sole gap to the homogeneous lower bound is an accuracy logarithm, not a dimension logarithm. The upper is an actual deterministic polynomial arithmetic algorithm, O(n³ log(2n) log(2n/d)) elementary scalar arithmetic operations with square roots and comparisons for 0<d<1, and direct commuting output for d>=1. No log-free endpoint is asserted. Crucially we do not require X' to commute with the original X (that stronger constrained problem has sharp exponent 1/3).

Priority gate Dec28: [Bansil–Kachkovskiy, 2608.31000v1](https://arxiv.org/pdf/2608.31000v1), Theorems 1.1–1.2, gives the 1/3 norm exponent and its sharpness WITH [X',X]=0; their Introduction records the earlier 1/6 and 1/4 results. Their constrained lower does not apply to the unrestricted theorem. [Kachkovskiy–Safarov, 1403.2021v2](https://arxiv.org/pdf/1403.2021v2), equation (1.3), establishes the exact 1/2 exponent in OPERATOR norm, not normalized Frobenius norm; their Section 3 gives a smooth normal extension construction and is credited as direct conceptual precedent for the commuting dilation below. The new mechanism is the same-dimension Parseval-frame rounding with an explicit decreasing potential and a terminal dimension cutoff. [Glebsky, 1002.3082](https://arxiv.org/abs/1002.3082) and the [Li–Lu–Yu vectorwise joint diagonalization algorithm, 2205.15519](https://arxiv.org/abs/2205.15519) give earlier quantitative results/algorithms. Current direct arXiv/GitHub/2025–26 searches for the unrestricted normalized Hilbert–Schmidt exponent and the precise frame rounding did not locate an equal-scope result. This is a bounded priority check, not an exhaustive guarantee. The operator norm theorem and constrained sharpness are not being reproved.

## 1. A commuting dilation at squared loss O(nd)
For now write X in an orthonormal eigenbasis. Let 0<d<1 and h=sqrt(d). Use the hat functions b_j(t)=max(0,1-|t/h-j|) at the equally spaced centers jh, and put phi_j=b_j/(sum_l b_l²)^(1/2). At most two hats are positive at each t, sum b_j=1, and the euclidean norm of b(t) lies in [1/sqrt(2),1]. The piecewise linear vector curve b(t) has a.e. derivative of norm sqrt(2)/h. Normalizing vectors on this norm interval has Lipschitz bound 2sqrt(2), by adding and subtracting one normalized vector. Hence
    sum_j phi_j(t)²=1,
    sum_j |phi_j(t)-phi_j(s)|²<=16 |t-s|²/h².                 (1)
At a grid boundary the same continuous formula applies. Only hats with nonzero support on the actual spectrum are used. Let P_j be the spectral projection onto that support, and Jv=(phi_j(X)v)_j in the direct sum of Ran P_j. This is a literal isometry because sum phi_j(X)²=I. The ambient dimension of the direct sum is at most 2n.

On block j define Xtilde=alpha_j I, where alpha_j is jh clipped to [-1,1], and Ytilde=P_j Y P_j restricted to that block. Both are contractions and commute because the first is scalar on each block. Let T=Xtilde+iYtilde and Z=X+iY; T is normal. We have
    ||Xtilde J-JX||_F² <= n h²,
    ||Ytilde J-JY||_F² = sum_j ||P_j [Y,phi_j(X)]||_F²
                       <=16 ||[X,Y]||_F²/h².
The identity uses P_j phi_j(X)=phi_j(X); the inequality follows entrywise in the given eigenbasis directly from (1). Thus
    E=||TJ-JZ||_F² <=2nh²+32nd²/h² <=34nd.                 (2)
No spectral gaps are assumed. In the real case the isometry and both commuting Hermitian blocks are real.

Let the simultaneous spectral basis of the commuting blocks be V, with T=V D V*, D complex diagonal and each Re(D_j), Im(D_j) in [-1,1]. Set U=J* V (an n-by-m Parseval frame), C=U D U*, M=U |D|² U*. Then UU*=I, ||C-Z||_F²<=E, and
    Phi_0=Tr(M)-||C||_F²=||(I-JJ*)TJ||_F² <=E.              (3)
This last equality uses normality of T only to identify M with both T*T and TT*. The off-subspace error annihilates JZ and so is bounded by (2).

## 2. A new deterministic same-dimension Parseval rounding
In fact let any Parseval frame U=(u_j), UU*=I and any D diagonal with complex labels z_j be given, with |Re z_j|,|Im z_j|<=1. Let C=UDU* and M=U|D|²U*. For any orthogonal projection Q of rank r, write B=QCQ and
    Phi(Q)=Tr(QM)-||B||_F².
The identity
    sum_j ||B Q u_j-z_j Q u_j||² = Phi(Q)
is obtained by expanding, using (QU)(QU)*=Q and B=QU D U*Q. It holds also for B*, conjugated labels. In particular Phi>=0. For Q=I this is (3). For any j with Qu_j nonzero let v=Qu_j/||Qu_j|| and Q'=Q-vv*. Define
    a(v)=||Bv||²-|v*Cv|², b(v)=||B*v||²-|v*Cv|².
They are nonnegative, precisely the outgoing and incoming off-diagonal squared norms within the still unselected space. Use the auxiliary probability law p_j=||Qu_j||²/r, whose sum is one and under which E vv*=Q/r. Because v*Cv minimizes the squared norm among scalar multiples of v, expansion of the frame identity gives
    E a(v)<=Phi(Q)/r, E b(v)<=Phi(Q)/r.                     (4)
No sampling is actually needed. The exact splitting of B into its vv*, complementary cross, and Q' blocks gives
    Phi(Q')=Phi(Q)-v*Mv+||Bv||²+||B*v||²-|v*Cv|²,
    E Phi(Q')=(1-1/r)Phi(Q)+E a(v)<=Phi(Q).                 (5)
Complex entries cause no issue: v*Cv is the conjugate of v*C*v and both squared norms have the same averaged trace.

Fix any integer terminal rank r0>=0, below n. Put H_r=sum_{l=r0+1}^r 1/l (zero at r0). At each rank r>r0 choose a nonzero candidate v minimizing a(v)+b(v)+2 H_(r-1) Phi(Q'). By (4) and (5) its value is at most 2 H_r Phi(Q). Iterating from Q=I telescopes with nonnegative terminal Phi, so
    sum_selected (a(v)+b(v)) <= 2 H_n Phi_0.                 (6)
The selected actual vectors are orthonormal. Complete them by any orthonormal basis of the terminal range Q (standard coordinate Gram–Schmidt suffices). In that full basis the squared norm of the off-diagonal part of C is exactly the sum on the left of (6) plus the off-diagonal square of the terminal compression; the latter is at most ||QCQ||_F²<=2r0 because Re C and Im C are contractions. Define N by retaining the diagonal entries of C in this basis. Re N and Im N are commuting contractions, over the original field when the frame is real. We have proved
    ||C-N||_F² <= 2 H_n Phi_0 + 2r0.                         (7)
This general rounding lemma is for every finite Parseval frame and literal physical Q; it does not depend on frame conditioning or on a selected subbank being nonsingular. It converts a normal dilation to an actual same-dimensional commuting pair. Choosing the terminal rank is crucial: running all the way to zero would have a dimension logarithm.

Return to (2)–(3), choose r0=floor(nd) (which lies below n). If nd<1 then H_n<=1+log n<=1+log(1/d); if nd>=1 then r0>=nd/2 and H_n<=log(n/r0)<=log(2/d). By (2),(3),(7) and the triangle inequality,
    ||Z-N||_F² <=2||Z-C||_F²+2||C-N||_F²
               <= C_abs n d log(2+1/d).
The exact identity ||A+iB||_F²=||A||_F²+||B||_F² for Hermitian A,B follows since Tr(AB)=Tr(BA) is real. Hence take X'=Re N and Y'=Im N where Re and Im here denote Hermitian parts, not entrywise real parts. This proves the theorem.

## 3. Actual arithmetic algorithm (no exact algebraic eigenvalue primitive)
For d=0 return X,Y directly. For d>=1 return zero matrices. Otherwise compute d by actual matrix multiplication and square root. A finite orthogonal (unitary) Jacobi process gives an exactly orthogonal matrix W and a diagonal real contraction X0 approximating W* X W in Frobenius norm by at most d sqrt(n)/100. Each largest off-diagonal pivot reduces squared off-diagonal energy by at least 2/(n(n-1)) times that energy, from the exact two-by-two diagonalization; each rotation uses only arithmetic, comparisons, square roots, and updates O(n) entries and basis columns. With an index heap storing all off-diagonal magnitudes and updating only affected entries in O(n log(2n)) operations, O(n² log(2n/d)) pivots suffice. The diagonal is already bounded by one (actual Rayleigh quotients). Use Y0=W* Y W; it remains a contraction. Then
    ||[X0,Y0]||_F <= ||[X,Y]||_F+2||X0-W*XW||_F <= 1.02 d sqrt(n).
Take h a dyadic within [sqrt(d)/2,sqrt(d)] by halving. The proof of (2) applies with changed absolute constant, to X0,Y0. The grid only needs at most 2n occupied hat indices: find them by binary search over dyadic endpoints in [-1-h,1+h], O(log(2/d)) comparisons per eigenvalue, without enumerating empty cells. For each nonempty block, Jacobi-diagonalize its compression of Y0 to Frobenius error at most h sqrt(block dimension), using exactly unitary rotations and literal Rayleigh diagonals, not exact roots. The second dilation matrix is now the physical direct sum of these exactly diagonalizable approximants, and remains commuting with the first; its additional error acting on J is at most its full Frobenius error <=h sqrt(2n). Thus (2), and the approximation of original Z rather than X0+iY0, still holds with absolute increased constants. D, V, U and C,M are now actual finite arithmetic banks. All block sizes sum to <=2n, so their total cubic work is at most O(n³ log(2n) log(2n/d)).

To implement (6) deterministically at O(n²) work per selected vector, maintain Q, B=QCQ, M_Q=QMQ, U_Q=QU and the three arrays B U_Q, B* U_Q, M_Q U_Q; these are all n-by-at-most-2n. They are initialized with classical dense cubic multiplication. For each candidate u=U_Q[:,j], v=u/||u||, its a,b and new Phi in (5) are computed by column norms, inner products with the matching stored columns, and scalar scaling; all candidates cost O(n²). With Q'=Q-vv*, update U_Q'=U_Q-v(v*U_Q), B'=(I-vv*)B(I-vv*), and likewise M_Q'. For example B' U_Q'=(I-vv*)(B U_Q-(Bv)(v*U_Q)); these are only two outer-product updates. The other arrays use the same formula. The literal Phi update is (5); simple comparisons choose the minimum. The harmonic weights are exact rational. Complete the terminal basis by coordinate Gram–Schmidt in cubic work. All physical bases are orthonormal in this model, and real when X,Y real. Form N and pull back by W. The classical cubic/log bound follows. This is an exact-real arithmetic theorem with square roots, not a floating-point bit bound or a speed claim.

## 4. Sharpness of the power
Take fixed real symmetric 2-by-2 noncommuting contractions A,B and scale both by t>0. The set of commuting Hermitian pairs in fixed dimension is closed and does not contain (A,B), so its distance in the product Frobenius norm is a strictly positive constant c. By homogeneity, distance from (tA,tB) is >=ct even allowing arbitrary (not necessarily contractive) commuting pairs. Their normalized commutator norm equals c' t² with c'>0. No upper power greater than 1/2 can hold uniformly. This simple classical obstruction is credited to the homogeneity argument in Kachkovskiy–Safarov 1403.2021v2 §1.2. The theorem supplies every exponent below 1/2, and so determines the optimal power exactly. Removing log(2+1/d) remains open in this proof.
