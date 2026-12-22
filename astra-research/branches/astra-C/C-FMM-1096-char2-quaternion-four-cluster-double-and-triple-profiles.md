# C1096. Two of the three four-cluster profiles are impossible

For a hypothetical characteristic-two division quaternion seven-term formal approximation in the multiheaded regime of C1093, assume the common partition has four clusters. This excludes \((2,2,2,1)\) and \((3,2,1,1)\). The profile \((4,1,1,1)\), at most three clusters, and monoheaded roles are not treated. The notation, first confluent-Hermite determinant formula and cubic residue frames are those of C1093–C1094. Normalize scalar valuations by \(u_i=v_i+2r\); determinant equations below omit this common \(8r\) on each four-set.

## 1. Three doubles and a singleton

For any cut \(I\) with complement \(J\), the normalized determinant equation is
\[
 \sum_{j\in J}u_j+\sum_{g\ {\rm split\ between}\ I,J}\delta_{A,g}
                 +\sum_{g\subset J}(\delta_{B,g}+\delta_{C,g})=0,
\]
where \(g\) ranges over double clusters. This follows directly by first confluence; a repeat wholly in \(I\) cancels from each minor/content ratio. Interchanging members of a split cluster gives constant \(u_g\) on it. If group \(g\) is split, \(h\) wholly in \(J\), and the third double wholly in \(I\), include the singleton in \(J\); comparing cyclic versions gives \(\delta_{A,g}-\delta_{B,g}=\delta_{A,h}-\delta_{B,h}\). Taking all three doubles split with the singleton in \(J\) shows the sum of those differences is zero, hence each is zero as an integer valuation. All roles thus have common gap \(d_g\) on each group. The penalties become \(d_g\) times the number of \(J\) vertices in that double. Comparing all four-sets then gives \(u_g=-d_g\), while \(u_s=0\) on the singleton.

The three scaled role frames on a double are in the same canonical order \(\{(x,y)\in O^2:x-y\in\varepsilon^{d_g}O\}\), by the regular first difference. For scaled weights \(\mu\), the cluster functional is integral precisely if \(\mu_i+\mu_j\in O\), since each \(\mu_i\) has valuation \(-d_g\); then perfectness follows from index determinant \(d_g\). If any of the three sums is nonintegral, take the largest pole among them and contract the full scaled tensor with the constant low row 1 in the other two roles. Modulo regular terms this vector is the sum of the three cluster sums times a representative column of the remaining frame, because within a pair every column difference has order at least \(d_g\). Its leading pole cannot cancel: the three corresponding cubic residue columns are independent. But the contracted block is regular, a contradiction. Thus all three local pairings are integral perfect, giving one common rank-seven order including the singleton.

The order-based alignment of C1095 §2 works using **four** distinct residue sites (it requires only that the full encoder have a residue rank-four minor, and that at least three different residue levels preclude a reducible Möbius relation). The cubic frames give that minor on the four clusters. The alternating trace contradiction of C1092 §3 follows.

## 2. A triple, a double, and two singletons: numerical lattice constraints

Call the triple \(T=\{i,j,k\}\), double \(D\), singleton levels \(s_1,s_2\). Its first gap in role \(A\) is \(\delta_{A,ij}\) for a triple pair \(ij\), and \(d_A\) for the double; put \(S_A=\sum_{i<j}\delta_{A,ij}\). Define \(\ell_A\) as valuation of the scaled triple's second Newton difference. As in C1094 §3, the original triple wedge content is \(r+S_A+\ell_A\); augmenting the triple by a column at a distinct level \(g\) has unscaled determinant \(2r+S_A+\ell_A+\eta_{A,g}\). Here \(\eta_{A,g}\ge0\), and at most one distinct level \(g\) has \(\eta_{A,g}>0\), by projection of the cubic from its tangent. For the double \(g=D\), the value of \(\eta\) might a priori vary with its chosen member when it is positive; only the singleton evaluations of \(\eta\) are used below.

Take \(I\) one member each of \(T,D,s\); then \(J\) has two different indices \(i,j\) of the triple, the other double member and the other singleton. The roles' equations show the singleton valuations are equal, say \(u_s\), and the double ones equal, say \(u_D\): changing which member or singleton is chosen leaves all gap terms unchanged. For first-factor cut \(A\) the gap term is
\[
     \delta_{A,ik}+\delta_{A,jk}+d_A+\delta_{B,ij}+\delta_{C,ij}.
\]
Cyclic comparison gives \(S_A-2\delta_{A,ij}+d_A\) independent of role. Summing over the three triple pairs first, then subtracting, gives \(q_{ij}:=\delta_{A,ij}+d_A\) independent of role, and \(S_A+3d_A=\sum q_{ij}\). Now take \(I\) one triple index plus both singletons; \(J\) has two triple and both double indices. The gap term in cut \(A\) is \(\sum q_{ij}+q_{ij}-2d_A\), where the sum ranges over three pairs and the extra \(q_{ij}\) is for the pair included in \(J\). Comparing roles gives \(d_A=d_B=d_C=d\), hence all triple gaps also agree, write \(\delta_{ij}\) and \(S\). The two equations just used simplify to
\[
 u_i+u_j+u_D+u_s+S+\delta_{ij}+d=0,\qquad
 u_i+u_j+2u_D+S+\delta_{ij}+2d=0.
\]
Thus \(u_s=u_D+d\).

Take \(I\) two triple indices \(ij\) and singleton \(s_a\); \(J\) has remaining triple index \(k\), double and the other singleton. This gives
\[
 u_k+2u_D+u_s+2d+S+\ell_A+\eta_{A,s_a}-\delta_{ij}=0.
\]
Compare the two choices of \(s_a\). The two singleton \(\eta\)'s agree and must both be zero by the at-most-one rule. Compare roles: \(\ell_A=\ell\) is common. Substituting \(u_k=-2u_D-u_s-2d-S-\ell+\delta_{ij}\) back in the first equation gives \(-4u_s-2\ell=0\). Finally take \(I\) the double plus a singleton; \(J\) is the triple plus the other singleton. All four evaluations have valuation \(r\) because the double penalty cancels; the other two frames yield penalty \(2S+2\ell\). Hence \(\sum_{k\in T}u_k+u_s+2S+2\ell=0\). Substitution gives \(-8u_s-\ell=0\). Thus \(u_s=\ell=0,\ u_D=-d,\ u_k=-S+\delta_{ij}\) (for \(ij=T\setminus k\)). These are precisely the scaled Lagrange valuations within each nonreduced cluster, and the scaled triple's second Newton difference is regular and primitive.

## 3. Shared local orders with two nontrivial clusters

As in C1095 §1, the scaled full frame projects onto its regular triple evaluation order \(R_A\) in each role: all divided differences are regular, and the three corresponding Newton columns have independent reductions. We now cannot simply subtract the double contribution, whose decoder is not yet known integral. Instead choose in the remaining role \(C\) the low row \(t_C-t^C_{d_0}\) with \(d_0\) a member of the double. This row vanishes at \(d_0\) and has gap valuation \(d\) at its partner; the double contribution to the contracted pairing of arbitrary regular \(A,B\) rows is therefore integral. The singletons' weights are units. On the triple this low row \(g_C\) is a unit of \(R_C\), since its residue there is nonzero. We obtain a perfect pairing on \(R_A,R_B\) with diagonal weights \(\mu_i(g_C)_i\): integrality follows by subtraction and determinant valuation is zero exactly as in C1095 (the new factors are units at each coordinate). Define \(\#\) with the original diagonal \(\mu\) on the triple over the fraction field. This says \(R_A^\#=g_C R_B\). Interchanging \(B,C\) gives \(R_A^\#=g_B R_C\). The stabilizer algebra \(\{h\in L^3:hU\subset U\}\) of a unital order \(U\) equals \(U\), as is seen by testing \(1\), and is unchanged when \(U\) is multiplied by an invertible diagonal vector. Thus \(g_C R_B=g_B R_C\) implies \(R_B=R_C\), and cyclic comparison gives a single order \(R\). Since \(g_C\) is now a unit of this common order, its pairing for the original \(\mu\) is integral and perfect.

With triple and singleton contributions known integral, contract with constant low row 1 and subtract them. On the double the encoder row spans surject onto its canonical rank-two order (the value and first difference have independent low coordinates); thus its original pairing is also integral perfect, determinant valuation zero. All three scaled encoders now lie in the same rank-seven order \(R\times R_D\times O^2\) with integral perfect decoder. The four-level alignment and alternating contradiction from §1 give exclusion.

Neither proof assumes regularity of the scaled all-high block before deriving integral decoders; all isolation steps use a low contraction and hence access at most two high variables.
