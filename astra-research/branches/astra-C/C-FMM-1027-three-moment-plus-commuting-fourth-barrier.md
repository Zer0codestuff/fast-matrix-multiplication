# C1027. Three moment slices plus any commuting fourth force \(4t\)

Private architecture lower, all characteristics. Let \(B:k^{2t}\to k^r,\ C:k^r\to k^{2t}\), and J,K commute on the state space \(k^r\). Suppose
\[
  CB=A_0\otimes I_t,\quad CJB=A_1\otimes I_t,\quad
  CJ^2B=A_2\otimes I_t,\quad CKB=D\otimes I_t
\]
where \(A_0,A_1,A_2,D\) are a basis of \(2\times2\) matrices. Then \(r\ge4t\). No invertibility or Jordan form assumption on J, K or individual scalar slices. In particular K need not be a polynomial in J.

## Proof

Write \(U=\binom{C}{CJ}\), \(V=(B,JB)\), and \(H=UV=\left(\begin{smallmatrix}A_0&A_1\\A_1&A_2\end{smallmatrix}\right)\otimes I_t\). The scalar Hankel has rank at least three, by the elementary rank-three lemma in C1024: a rank-two Schur complement with any invertible block violates two-by-two Cayley–Hamilton/independence, and if all blocks have rank one either upper or lower block projection has rank two, giving a common kernel of the three blocks if total rank were only two. Rank four is already sufficient, so assume rank three and let \((x,y)\), \((\alpha,\beta)\) be scalar right/left null pairs.

Set
\[
 R_1=Bx+JBy,\qquad L_1=\alpha C+\beta CJ
\]
where x and y denote the respective embeddings of a t-dimensional lane factor, and α,β the corresponding projections. Put \(q_R=\operatorname{rank}R_1\), \(q_L=\operatorname{rank}L_1\). These satisfy
\[
 \operatorname{rank}V=3t+q_R,\qquad
 \operatorname{rank}U=3t+q_L,\qquad
 q_L+q_R\le r-3t .
\]
The first two equalities use the actual full kernels of H on the two sides, and the inequality is Sylvester's rank bound on \(UV\). B is injective and C surjective, because the four slices span \(\operatorname{Mat}_2\otimes I_t\) and in particular their span contains an invertible matrix. If y=0 or β=0 this already makes \(q_R=t\) or \(q_L=t\).

Otherwise let \(D'=D\otimes I_t\) and \(Q=C K J B=C J K B\). Exact commutation gives
\[
        C K R_1=D'x+Qy,\qquad L_1K B=\alpha D'+\beta Q .
\]
Multiplying the first on the left by β, the second on the right by y, and subtracting, gives
\[
 \operatorname{rank}\big[(\beta D x-\alpha D y)\,I_t\big]\le q_R+q_L.
\]
We verify that the displayed scalar is nonzero:

* If both scalar null pairs are independent, use x,y as input coordinates and α,β as output rows. The three scalar Hankel slices satisfy \(b_i=c_i\) by their adjacent row and column null equations, including both endpoints (same argument as C1022). Thus they span the three-dimensional symmetric block subspace, and D does not. The scalar is its skew-entry difference.
* Suppose x,y are collinear, y=u nonzero and \(x=\lambda u\). Then \(A_i u=(-\lambda)^i A_0u\) and \(v=A_0u\ne0\) (three independent matrices cannot all kill u). Thus the \(A_i\)'s span precisely the three-dimensional space carrying the input line u into \(kv\). The left null equations imply \((\alpha-\lambda\beta)v=0\). Moreover \(\alpha-\lambda\beta\ne0\): if zero, then \(A_1+\lambda A_0\) and \(A_2-\lambda^2 A_0\) both kill u and are killed by β, a one-dimensional space, contradicting their independence. Hence \(\alpha-\lambda\beta\) is a nonzero normal to v; since D does not map u into v, it gives the required nonzero scalar. The left-collinear case is the transpose of this argument, including when both pairs are collinear.

Therefore \(t\le q_R+q_L\le r-3t\), as claimed. This proof uses finite state ranks and a double residual cancellation, rather than comparison of determinant signs or an operator-frame conditioning estimate.

## Shifted progressions on a possibly singular state

If the three monomial exponents are \(a,a+b,a+2b\) and the fourth is c≥a, absorb \(J^a\) into B and use \(J^b,J^{c-a}\). If c<a this absorption is valid for invertible J but must not be used on a singular J. Nevertheless in the singular case any such **exact** four-monomial realization has the slightly weaker lower
\[
                            r\ge \lceil 7t/2\rceil .
\]

Proof: perturb \(J\) to \(J_\delta=J+\delta I\), invertible over the DVR fraction field, and set \(B_\delta=J_\delta^a B\), \(J_*=J_\delta^b\), \(K_*=J_\delta^{c-a}\). The four corresponding moments specialize to the stated four scalar blocks. The mixed moment \(Q_\delta=C J_* K_* B_\delta=CJ_\delta^{c+b}B\) is regular, despite possible divergence of \(K_*\). Put \(U_\delta=(C;CJ_*)\), \(V_\delta=(B_\delta,J_*B_\delta)\). Take Grassmann limits of \(\ker V_\delta\) and the left kernel of \(U_\delta\), with dimensions \(d_R,d_L\). Both dimensions are at least \(4t-r\). The limiting subspaces lie in the two kernels of the special H; if H has scalar rank four then \(r\ge4t\) by ordinary rank specialization, so assume scalar rank three. Write the limits as \((x,y)\otimes W_R\) and \((\alpha,\beta)\otimes W_L\). The two commuting kernel identities used in the proof specialize on these limiting subspaces because both \(C K_*B_\delta\) and \(Q_\delta\) are regular. Taking their overlap yields
\[
                 (\beta D x-\alpha D y)\langle v,u\rangle=0
                 \quad(u\in W_R,\ v\in W_L).
\]
The scalar is nonzero by the same independence proof as above. If y=0 here, that proof instead uses \(A_0x=A_1x=0\), \(A_2x\ne0\). Then β is nonzero (else both \(A_0,A_1\) would also be killed by α, contradicting their independence), and \(\beta A_2x=0\), so β annihilates the common output line and does not kill \(Dx\). The β=0 case follows by transpose. Hence \(d_R+d_L\le t\), while \(d_R+d_L\ge 8t-2r\). This proves the claimed half-width bound without a fictitious inverse of the original singular operator.

## Envelope consequences

1. Every four-of-six monomial envelope of degree at most five contains a three-term arithmetic progression or consists of an additive rectangle. This finite statement follows by listing the 15 four-subsets of \(\{0,\ldots,5\}\); the attached short integer replay checks it. C1026 handles all additive rectangles even with a common shifted power. A progression starting at the smallest exponent, or any progression on an invertible J, requires \(4t\) by the main theorem. The remaining singular cases require at least \(\lceil 7t/2\rceil\) by the perturbed-kernel argument. In particular no such monomial envelope has 25 states at t=8.
2. For degree-at-most-four quartic **hyperplanes**, C1026's product pencils handle all types except alternating rank two in characteristic two. Its Möbius normalization gives missing-degree-one space \(\langle1,z^2,z^3,z^4\rangle\) with an invertible denominator chosen before changing state coordinates. Now take \(I,J^2,J^4\) and commuting \(J^3\) in the new state (the progression starts at zero). Thus **every** degree-at-most-four polynomial envelope, all characteristics, requires \(4t\) states. This supersedes C1024's weaker quartic number without any singular shift assumption.

None of these statements covers an unbounded change of short slice frame in a border arc or gives a lower bound for general decompositions. Exact primary comparators: Ho–Kalman for the Hankel representation (C1022), Luque–Thibon for additive rectangles (C1026), and F794 for the distinct \(3t\)-state arbitrary commuting exact completion obstruction.
