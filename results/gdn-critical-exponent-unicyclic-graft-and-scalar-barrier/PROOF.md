# Sharp critical exponents in every order for classes of generalized doubly nonnegative matrices

Partial results on OpenProblemsInNLA MF-15 (Han, Johnson and Paparella, Question 4.7).

## 0. Status and results

**MF-15 is not resolved here.** The question whether CE_n = 2n-4 for the full class remains open for every n >= 7. Neither a counterexample nor a proof for all matrices is given. What is proved:

1. **Theorem 7.** For every n >= 3, the exponent 2n-4 is correct and sharp on the class of GDN matrices each of whose irreducible diagonal blocks has order at most 4, or is diagonally symmetrizable, or has exactly one directed cycle of length at least 2 in its digraph. On the reducible members of this class the sharp exponent is 2n-5.
2. **Corollary 7.2.** If the order-five theorem of Ye and the order-six theorem of Lu are used as inputs, blocks of order 5 and 6 are also allowed. In particular the critical exponent of the reducible 7 x 7 GDN matrices is exactly 9.
3. **Theorem 8.** For an oriented cycle with a bidirectional pendant path, the diagonal entry at the free end of the path is nonnegative from time 2n-4 on, in every order n. This is the support, and the entry, used by Barritz to show DCE_n >= 2n-4. His construction is therefore optimal on its own support.
4. **Theorem 9.** The scalar data of a diagonal entry (nonnegative first-return weights and a nonnegative real spectrum) give no bound at all, already with four eigenvalues. A proof of DCE_n <= 2n-4 must use the order n-1 nonnegative realization of the returns.

The new tool is Lemma 4, which compares a matrix function with the contribution of the walks that contain no cycle and counts zeros of the difference.

All proofs below are self-contained except for the cited inputs: the Micchelli-Willoughby theorem (symmetrizable blocks), the lower bound of Colbrook, Theorem 4.1 of Barritz (only for sharpness in Theorem 8), and the theorems of Ye and Lu (only in Corollary 7.2). The proofs have had no independent review.

## 1. Notation

G_n is the set of entrywise nonnegative real n x n matrices that are diagonalizable with nonnegative real eigenvalues. For A in G_n and t > 0, A^t is the conventional power, with 0^t = 0. For s > 0 and an integer m >= -1 put

    f_m(x) = x^(m+1)/(x+s),     K_m = K_m(A) = f_m(A) = A^(m+1) (A+sI)^(-1).

For m >= 0,

    K_m = A K_{m-1},     K_m + s K_{m-1} = A^m.                                (1)

A has **level L** (an integer L >= -1) if K_m(A) >= 0 entrywise for all m >= L and all s > 0. By (1) it is enough to have K_L(A) >= 0 for all s > 0. If A has level L >= 0, then A^t >= 0 for all real t >= L: for t = L + a with 0 < a < 1,

    A^t = (sin(pi a)/pi) * integral over s in (0,infinity) of s^(a-1) K_L(A) ds,      (2)

and larger t follow by multiplying by powers of A. This rational form of the problem is the one used by Ye.

For c > 0, the matrix A + cI is in G_n, has the same off-diagonal support, and K_m(A+cI) -> K_m(A) for m >= 0 as c -> 0. In proving levels L >= 0 we may therefore assume that all eigenvalues and all diagonal entries are positive.

The **digraph** of A has an arc i -> k when i != k and A_ik > 0. Diagonal entries are called loops and are never counted as cycles. A cycle has length at least 2.

**Lemma 1.** Let E(x) = sum_k p_k(x) r_k^x with distinct r_k > 0 and real polynomials p_k, not all zero, and let N = sum (1 + deg p_k) over the nonzero p_k. Then E has at most N-1 real zeros, counted with multiplicity.

This is the classical bound for exponential polynomials with real exponents (divide by r_1^x, differentiate, use Rolle and induct).

**Lemma 2.** Let x_0,...,x_k >= 0 and 0 <= k <= m+1. Then the divided difference f_m[x_0,...,x_k] is nonnegative.

*Proof.* By continuity assume distinct nodes. Division gives f_m(x) = q(x) + (-s)^(m+1)/(x+s) with deg q <= m. The divided difference of 1/(x+s) at k+1 nodes is (-1)^k / prod (x_i+s). For k = m+1 the polynomial part vanishes, so the value is s^(m+1)/prod(x_i+s) > 0. For k <= m use induction on m. The case m = -1, k = 0 is clear, and since f_m(x) = x f_{m-1}(x), the Leibniz rule gives

    f_m[x_0,...,x_k] = x_0 f_{m-1}[x_0,...,x_k] + f_{m-1}[x_1,...,x_k].

Both terms on the right are covered by the induction hypothesis when k <= m (for k = 0 the last term is absent). QED

**Lemma 3 (small and symmetrizable blocks).** Matrices in G_n have level -1, 0, 2, 4 for n = 1, 2, 3, 4. If A in G_n and D A D^(-1) is symmetric for some positive diagonal D, then A has level n-2.

*Proof.* n = 1 is clear. For n = 2, interpolation at the two eigenvalues x, y gives K_0 = aA + bI with a = s/((x+s)(y+s)) and b = xy/((x+s)(y+s)) (if the eigenvalues coincide, A is scalar).

For n = 3, 4 assume positive eigenvalues. Fix i, j and let k(x) be the exponential sum with k(m) = (K_m)_ij for integers m >= -1. It has at most n-1 zeros. By (1), if k(M) < 0 with M >= 0, then k(M-1) > 0 and k(M+1) > 0, so there is a zero in each of (M-1,M) and (M,M+1). (*)

These arguments are Ye's. Let n = 3. If i != j, then k(0) + s k(-1) = 0 gives a zero in [-1,0]. If k(M) < 0 with M >= 1, then (*) supplies two further zeros, because k(M-1) != 0, and this exceeds 2. So off-diagonal entries are nonnegative at all levels M >= 1. If (K_2)_jj < 0, then K_2 = A K_1 forces a negative entry in column j of K_1, which must be (K_1)_jj. This contradicts (K_2)_jj + s (K_1)_jj = (A^2)_jj >= 0.

Let n = 4. Two negative levels of the same position are not adjacent, so by (*) they need four zeros, and only three are available. Each position is negative at no more than one level M >= 0. If K_4 had a negative entry in column j, then K_m = A K_{m-1} would give a negative entry in column j at each of the five levels 0,...,4, but the column has four positions.

In the symmetrizable case we may take A symmetric. A theorem of Micchelli and Willoughby states that prod_{q<=k}(A - x_q I) >= 0 for k <= n-1 when x_1 <= ... <= x_n are the eigenvalues. Newton interpolation writes f_m(A) as the sum over k = 0,...,n-1 of f_m[x_1,...,x_{k+1}] prod_{q<=k}(A - x_q I). For m >= n-2 all coefficients are nonnegative by Lemma 2. QED

## 2. The comparison lemma

Let A in G_n have positive eigenvalues and positive diagonal entries d_v. Fix i, j. Let P range over the simple directed paths from i to j (only the trivial path if i = j), let w(P) be the product of its arc weights, |P| its number of arcs, and d_P the list of the |P|+1 diagonal entries along P. Define

    k'(x) = sum_P w(P) f_x[d_P],     f_x(y) = y^(x+1)/(y+s),   x real.

Let r be the number of vertices on the union of these paths, l the largest |P|, and D the smallest length of a walk from i to j that contains a cycle (that is, a walk which does not reduce to a simple path when its loop steps are deleted). Put D = infinity if there is none.

**Lemma 4.** Assume that i is joined to j by some path (or i = j) and D is finite. If D >= n + r - 1, then (K_m)_ij >= 0 for every m >= max(D-1, l-1), and all s > 0.

*Proof.* Let k(x) be the exponential sum with k(m) = (K_m)_ij, and put g = k - k'. The exponents of k are the at most n distinct eigenvalues of A. A value d occurs in f_x[d_P] with a polynomial factor of degree less than its multiplicity in d_P, so the total dimension of k' is at most r. By Lemma 1, g has at most n + r - 1 zeros unless it vanishes identically.

For integers m >= 0, f_m + s f_{m-1} = x^m, so

    k'(m) + s k'(m-1) = sum_P w(P) h_{m-|P|}(d_P),

where h is the complete homogeneous symmetric polynomial. This is the total weight of the walks of length m from i to j that contain no cycle. Hence with (1)

    g(m) + s g(m-1) = W_m,                                                (3)

where W_m >= 0 is the weight of the walks of length m that do contain a cycle. Here W_m = 0 for 0 <= m <= D-1 and W_D > 0. In particular g is not identically zero.

By (3), g(m) = (-s)^(m+1) g(-1) for -1 <= m <= D-1. If g(-1) = 0, then g has D+1 >= n+r zeros, which is impossible. So g(-1) != 0, the values alternate in sign, and g has a zero in each of the D unit intervals between -1 and D-1. Since at most n+r-1 <= D zeros exist, there are no others. Therefore g has constant sign on [D-1, infinity). If this sign were negative, then W_D = g(D) + s g(D-1) < 0, a contradiction. So g(m) > 0 for m >= D-1. Finally k'(m) >= 0 for m >= l-1 by Lemma 2, and k = k' + g. QED

## 3. One directed cycle

**Theorem 5.** Let n >= 3 and let A in G_n be irreducible with exactly one directed cycle in its digraph. Then A has level 2n-4.

*Proof.* An irreducible digraph with exactly one cycle is that cycle through all n vertices. Assume positive eigenvalues and diagonal entries. Fix i, j and let d be the length of the unique simple path from i to j, so 0 <= d <= n-1.

*Case d <= n-3.* Here r = d+1, l = d, and D = d+n, because a walk that contains a cycle goes once more around. So D = n+r-1, and Lemma 4 gives nonnegativity at all levels m >= d+n-1. This is at most 2n-4.

*Case d >= n-2.* Then d >= 1, so i != j and (A^m)_ij = 0 for 0 <= m <= d-1. Let k(x) be as before, with at most n-1 zeros. By (1), k(m) = (-s)^(m+1) k(-1) for -1 <= m <= d-1. So k has at least d zeros in [-1,d-1] if k(-1) != 0 and d+1 zeros there if k(-1) = 0. Suppose k(M) < 0 for some M >= d. As in (*), k(M-1) > 0 and k(M+1) > 0, which gives two zeros in (M-1,M+1), and these are new since M-1 >= d-1 and k(M-1) != 0. The total is at least d+2 >= n, a contradiction. So all levels m >= d are nonnegative, and d <= n-1 <= 2n-4. QED

## 4. Block triangular matrices

**Lemma 6.** Let A = [[B,U],[0,C]] be in G_n, let B have level L_B and let C have level L_C. Then A has level max(L_B, L_C, L_B+L_C+2).

*Proof.* B and C are in the corresponding classes, since diagonalizability and the spectrum pass to invariant subspaces and quotients. The upper right block of f_m(A) is the sum over eigenvalues x of B and y of C of f_m[x,y] P_x U Q_y, with P_x, Q_y the spectral projectors. For integers a, b >= 0 with a+b = m, Ye's identity

    f_m[x,y] = sum_{q=0}^{b-1} x^(m-q) y^q/(x+s) + sum_{q=0}^{a-1} x^q y^(m-q)/(y+s) + s x^a y^b/((x+s)(y+s))     (4)

shows that this block equals

    sum_{q<b} K_{m-q-1}(B) U C^q + sum_{q<a} B^q U K_{m-q-1}(C) + s K_{a-1}(B) U K_{b-1}(C).

Let m >= L_B+L_C+2 and choose a >= L_B+1 and b >= L_C+1 with a+b = m. In the first sum m-q-1 >= a, in the second m-q-1 >= b, so all factors are nonnegative. The diagonal blocks are K_m(B) and K_m(C). QED

**Theorem 7.** Let n >= 3 and let C_n be the set of A in G_n for which every irreducible diagonal block (in the Frobenius normal form) satisfies one of the following:

(a) its order is at most 4;
(b) it is diagonally similar, by a positive diagonal matrix, to a symmetric matrix;
(c) its digraph has exactly one directed cycle.

Then:

(i) every A in C_n has level 2n-4, so A^t >= 0 for all real t >= 2n-4, and 2n-4 is the critical exponent of C_n;
(ii) every reducible A in C_n has level 2n-5, so A^t >= 0 for all real t >= 2n-5, and 2n-5 is the critical exponent of the reducible matrices in C_n.

*Proof.* A block of order 1 has level -1. A block of order k >= 2 has level 2k-4: for order 2, 3, 4 by Lemma 3, in case (b) because k-2 <= 2k-4, and in case (c) by Theorem 5 when k >= 3. This proves the bound in (i) for irreducible A. Now let A have p >= 2 irreducible blocks, of which q have order 1 and u = p-q have order at least 2. Applying Lemma 6 repeatedly (the terms L+2 are positive and add up), A has level

    q + sum over the other blocks of (2k-2), minus 2  =  q + 2(n-q) - 2u - 2  =  2n - q - 2u - 2.

If u >= 1, then q + 2u >= 3 because p >= 2, so the level is at most 2n-5. If u = 0, then q = n and the level is n-2 <= 2n-5. This gives the bounds in (i) and (ii), with (2).

*Sharpness of (i).* Colbrook's matrices are irreducible with exactly one directed cycle, and for each t in (2n-5, 2n-4) one of them has a negative entry in its t-th power (Theorem 1 and Lemma 3 of his note, where m = n-2 and the limit is a positive multiple of 2^(t-2m) - 1).

*Sharpness of (ii).* For n = 3 take the upper triangular matrix with diagonal 1, 2, 3 and superdiagonal 1, 1. Its (1,3) entry at time t is the second divided difference of x^t at 1, 2, 3, which is negative for 0 < t < 1. For n >= 4 use Ye's construction. Let B be a Colbrook matrix of order n-1, which has positive simple spectrum, with (B^(t-1))_{1,n-3} < 0 for a given t with 2(n-1)-5 < t-1 < 2(n-1)-4, and let u be the coordinate vector with index n-3. The matrix [[B,u],[0,0]] is similar to diag(B,0), so it is in G_n, its blocks are of types (c) and (a), and the upper right part of its t-th power is B^(t-1) u. Here t is any number in (2n-6, 2n-5). QED

**Corollary 7.1.** Suppose that for each k with 3 <= k <= n-1 every irreducible matrix in G_k has level 2k-4. Then the critical exponent of the reducible matrices in G_n is exactly 2n-5 (n >= 3). Hence, for the rational form of the conjecture, only irreducible matrices matter.

*Proof.* The proof of Theorem 7(ii) uses only these levels, and the lower bound examples are in G_n. QED

**Corollary 7.2 (uses the results of Ye and Lu).** Theorem 7 remains true if (a) is relaxed to order at most 6. In particular the critical exponent of the reducible 7 x 7 GDN matrices equals 9.

*Proof.* Ye's Theorem 1 is the statement that G_5 has level 6. Lu's Lean development proves CE_6 <= 8 through the statement that K_8 is nonnegative for every matrix in G_6 with positive spectrum (`level_eight_if` in `MF15Proof/Reduction.lean`, whose hypothesis is discharged by `eight_from_remaining noRemaining` in `MF15Proof/Conclusion.lean`). By the shift argument of Section 1, G_6 has level 8. These are the levels 2k-4 needed for k = 5, 6. For n = 7 every irreducible block of a reducible matrix has order at most 6. QED

I read the cited Lean statements but did not rebuild the Lean project.

## 5. A pendant path attached to an oriented cycle

**Theorem 8.** Let p >= 0, g >= 3, n = p+g. Let A in G_n have all its off-diagonal support in the arcs k -> k+1 and k+1 -> k for 1 <= k <= p, together with the oriented cycle p+1 -> p+2 -> ... -> n -> p+1. Then (A^t)_11 >= 0 for all real t >= T, where

    T = 2n-g-1 if g is odd,     T = 2n-g if g is even.

In particular (A^t)_11 >= 0 for t >= 2n-4. For g = 3 the constant T = 2n-4 is best possible for every n.

*Proof.* By the shift A + cI and continuity in c > 0 we may assume that A has positive eigenvalues and positive diagonal entries and that B := A[{1,...,p+1}] is invertible (this excludes finitely many c).

*Degenerate cases.* If one of the arcs k -> k+1, k+1 -> k is missing for some k <= p, take the smallest such k. The set {1,...,k} is then a strongly connected component, so (A^t)_11 is the (1,1) entry of the t-th power of the diagonal block A[{1,...,k}]. That block is tridiagonal with positive off-diagonal products, so it is symmetrizable, and its spectrum is contained in that of A. Its powers have nonnegative diagonal. The same argument with k = p+1 applies if an arc of the cycle is missing. From now on all listed arcs are present.

*Set-up.* Put r = p+1 and D = 2p+g = n+r-1. A closed walk at vertex 1 that leaves {1,...,p+1} has to traverse the cycle, and the shortest one has length D. So for integers k >= 0,

    (A^k)_11 >= (B^k)_11, with equality for k < D and strict inequality for k >= D,     (5)

where strictness for k > D uses the positive loops. B is similar to a symmetric tridiagonal matrix with nonzero off-diagonal entries, so (B^k)_11 = sum_a c_a u_a^k with r distinct real nonzero u_a, all c_a > 0 and sum c_a = 1. The numbers u_a may be negative. Define for real t

    F(t) = sum_a c_a |u_a|^t > 0,     G(t) = (A^t)_11 - F(t).

G has at most n+r terms, hence at most n+r-1 = D zeros with multiplicity, unless G = 0 identically, in which case (A^t)_11 = F(t) > 0 and we are done. For integers k we have F(k) >= (B^k)_11, with equality for even k. So by (5)

    G(k) = 0 for even k with 0 <= k < D;   G(k) > 0 for even k >= D.          (6)

*Case 1: all u_a > 0.* Then F(t) = (B^t)_11 and G vanishes at 0,1,...,D-1. These are all its zeros, and G(D) > 0. So G > 0 on (D-1, infinity) and (A^t)_11 > 0 for t > D-1.

*Case 2: some u_a < 0.* Then p >= 1, so D >= 5. For odd k < D we have F(k) > (B^k)_11 = (A^k)_11, so G(k) < 0. If a < k < b, G(a) < 0, G(b) < 0 and G(k) = 0, then G has at least two zeros in (a,b) counted with multiplicity. (**)

Let D be odd. Suppose (A^t0)_11 < 0 for some t0 > D-1. Then G(t0) < 0. The points 1, 3, ..., D-2, t0 are (D+1)/2 points where G < 0, and consecutive ones are separated by the zeros 2, 4, ..., D-1. By (**) there are at least D-1 zeros in (1,t0). There is one more at 0, and one more in (t0, infinity) by (6). The total D+1 exceeds D, a contradiction. So (A^t)_11 >= 0 for t > D-1, and for t = D-1 by continuity.

Let D be even. The points 1, 3, ..., D-1 are points where G < 0, separated by the zeros 2, ..., D-2. By (**) there are at least D-2 zeros in (1,D-1). There is one at 0, and one in (D-1,D) since G(D) > 0. This is already the maximal number D, so G > 0 on [D, infinity) and (A^t)_11 > 0 for t >= D.

Since D = 2n-g has the parity of g, this is the value of T. For g = 3 and g = 4 we get T = 2n-4, and for g >= 5 we get T <= 2n-6.

*Sharpness for g = 3.* Theorem 4.1 of Barritz gives, for each n >= 3 and 0 < e < 1, a matrix in G_n with this support and negative (1,1) entry at time 2n-4-e. QED

## 6. The scalar relaxation has no threshold

By Barritz's Theorem 1.1 and Corollary 3.1, MF-15 is equivalent to the bound DCE_n <= 2n-4 for diagonal entries. A diagonal entry gives a sequence phi(k) = (A^k)_11 with

    phi(k) = sum_{l=1}^{n} c_l x_l^k,  x_l >= 0 distinct,   phi(0) = 1,   phi(k) = sum_{q=1}^{k} f_q phi(k-q) (k >= 1),   f_q >= 0,     (7)

where f_q is the total weight of the first returns of length q. It is natural to try to prove the bound from (7) alone. This is impossible.

**Theorem 9.** For every integer M >= 1 there is a sequence satisfying (7) with n = 4 and f_q > 0 for all q >= 1, such that the function phi(t) = sum c_l x_l^t is negative at t = M + 1/2.

*Proof.* Choose a, b with 2^(-M-1) < a < 2^(-M-1/2) < b < 2^(-M) and put

    h(t) = (2^(-t) - a)(2^(-t) - b) = ab - (a+b) 2^(-t) + 4^(-t) = sum_{i=1}^{3} b_i m_i^t,   (m_1,m_2,m_3) = (1, 1/2, 1/4).

Then h(q) > 0 for every integer q, because no 2^(-q) lies in [a,b], and h(M+1/2) < 0. For small e > 0 set f_q = e h(q) for q >= 1 and define phi by the recursion in (7). With R(x) = sum_i b_i m_i/(x-m_i), the generating function in x^(-1) is

    sum_{k>=0} phi(k) x^(-k) = 1/(1 - e R(x)) = Q(x)/P(x),
    Q(x) = prod (x-m_i),   P = Q (1 - eR).

P is a monic cubic whose coefficients tend to those of Q. The roots m_i of Q are simple and positive, so for small e the roots x_i of P are simple, real and positive, with x_i -> m_i. Therefore phi(k) = sum_i c_i x_i^k for k >= 1 with c_i = Q(x_i)/(x_i P'(x_i)), and a fourth eigenvalue x_4 = 0 (with 0^0 = 1) accounts for phi(0) = 1. Expanding at first order, P(m_i) = -e b_i m_i Q'(m_i), so x_i - m_i = e b_i m_i + O(e^2) and c_i = e b_i + O(e^2). Hence phi(t)/e -> h(t) for each fixed t > 0, and phi(M+1/2) < 0 for all small e. QED

For matrices, DCE_4 = 4. So for M >= 4 the sequences of Theorem 9 are not diagonal entries of matrices in G_4, and the obstruction lies only in the requirement that f_{q+2} = u^T H^q v with a nonnegative H of order 3.

## 7. What remains open

* CE_n <= 2n-4 for irreducible matrices of order n >= 7 that are not symmetrizable and have at least two directed cycles. The best general upper bound I know for n >= 7 is still Theorem 3.3 of Han, Johnson and Paparella.
* In Theorem 8 only the diagonal entry at the free end of the path is treated, not the other entries.
* Lemma 4 needs D >= n+r-1, that is, long cycles compared with the number of vertices. Matrices with many short cycles are outside its reach.

Numerical optimization in orders 4 to 8 found no violation of 2n-4. It was limited in time, and in orders 7 and 8 it did not always reproduce known late negative times, so it is weak evidence and is not used anywhere above.

## 8. Verification

`python3 -IB verify.py` (standard library only) tests the lemmas with exact rational arithmetic and certifies signs with rational interval arithmetic: Lemma 2 and identity (4) at random rational nodes, the alternation and the final sign of g in Lemma 4, K_{2n-4} >= 0 on cyclic supports for n = 3 to 9, level 2n-5 failing for Colbrook's matrix, the block bound, the lower bounds, Theorem 8 including sharpness for n = 3 to 6, and Theorem 9 for M = 5, 7, 12, 20. The verifier refuses to run under -O or -OO. These are finite checks. The statements for all n rest on the proofs above.

## References

1. X. Han, C. R. Johnson, P. Paparella, The critical exponent for generalized doubly nonnegative matrices, Linear Multilinear Algebra 65 (2017), 1035-1044, arXiv:1407.7059. Theorem 3.3, Question 4.7.
2. M. J. Colbrook, A linear lower bound for generalized doubly nonnegative critical exponents, 11 September 2026, OpenProblemsInNLA, references/colbrook-matrix-functions-2026-09-11/manuscripts/MF-15.tex. Theorem 1, Lemma 3.
3. Z.-N. Ye, The critical exponent of five-by-five generalized doubly nonnegative matrices, December 2026, doi:10.5281/zenodo.25258963. Theorem 1, Corollary 2 and identity (4).
4. R. Barritz, Diagonal reduction for generalized doubly nonnegative matrix powers, December 2026, https://hexagonmath.org/2612.02685v1. Theorems 1.1 and 4.1, Corollary 3.1.
5. S. Lu, mf15-ce6, December 2026, https://github.com/Susie-Lu/proofs-of-matrix-conjectures-in-lean, commit 1985d1fe88037a8d327cbd30b48b6d32a0d5627c.
6. C. A. Micchelli, R. A. Willoughby, On functions which preserve the class of Stieltjes matrices, Linear Algebra Appl. 23 (1979), 141-156. The product statement is quoted as in G. Bharali, O. Holtz, Functions preserving nonnegativity of matrices, SIAM J. Matrix Anal. Appl. 30 (2008), 84-101, arXiv:math/0511325, discussion of Result 14.
7. OpenProblemsInNLA, entry MF-15, https://github.com/ajt60gaibb/OpenProblemsInNLA (checked 27 December 2026).
