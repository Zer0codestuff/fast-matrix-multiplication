# An exact sixteen-general-product Gram tape over Q(i)

A four-by-four block Gram scheme with **16 general products and 40 Gram products** exists over Q(i) for ordinary transpose, and over Q for a real split metric. This gives an exact construction in the complex 16-term case left numerical in [Yang--Jang, Appendix B.4, December 18, 2026](https://arxiv.org/html/2612.24224v2). The bound is on the number of general products when the square budget is unrestricted. In particular **40 is not an optimized square budget**, and this tape does not improve the best known recurrence ratio. It does not improve positive real Gram, prove that 16 is minimal over C, or give a faster ordinary square multiplication.

## 1. Four character packets

Index rows by the group G=(Z/2)^2, in the order 0,1,2,3 where addition is bitwise XOR. In each row split the four physical blocks as two vectors X_i=(X_i0,X_i1), Y_i=(Y_i0,Y_i1). Let J=((0,1),(-1,0)); the column metric has block form H=((0,J),(J^T,0)), a rational symmetric form of real signature (2,2). Write B_ij=sum_(p,q) J_pq X_ip Y_jq^T, so the target is F_ij=B_ij+B_ji^T.

Use four two-component vectors v_s=(1,0),(0,1),(1,1),(1,-1) and weights kappa_s=(-2,-2,1,1). Then sum_s kappa_s v_s v_s^T=0. For d=1,2,3 let E_d=sum_(s in {0,d}) kappa_s v_s v_s^T, and set A_0=I, A_d=-J E_d. For a fixed s put R_d(s)=2 if s is 0 or d, and R_d(s)=1 otherwise. Put d_0(s)=1 and d_i(s)=1/(R_u(s)R_v(s)) for the two nonzero labels u,v other than i. In this paragraph d_i(s) is a scalar weight, not a row label. Define b_is=d_i(s) A_i v_s. For each of the 16 pairs (s,g), compute one general product
~~~
P(s,g)= L_X(s,g) L_Y(s,g)^T,
L_X(s,g)=sum_i (-1)^(i dot g) b_is^T X_i,
L_Y(s,g)=sum_i (-1)^(i dot g) b_is^T Y_i.
~~~
Here the dot product is binary on the two-bit labels.

For an edge i<j let k<l be the complementary edge. Averaging the products P(s,g) against the character indexed by i+j retains exactly the ordered pairs (i,j),(j,i),(k,l),(l,k); this follows by summing the four Walsh signs. Weight the four s terms by kappa_s/(d_k(s)d_l(s)). Their 2-by-2 coefficient on edge (k,l) vanishes by the relation on the v_s. The matrix on edge (i,j) is
~~~
A_i [sum_s kappa_s (d_i(s)d_j(s)/(d_k(s)d_l(s))) v_s v_s^T] A_j^T = mu_ij J.
~~~
The six values mu_01,mu_02,mu_03,mu_12,mu_13,mu_23 are (12,6,6,-3,3,3), by direct multiplication with the displayed 2-by-2 matrices. The reverse-order matrix is its transpose, -mu_ij J. Thus after division by mu_ij the weighted character packet yields W_ij=B_ij-B_ji. The difference W_ij-W_ij^T is F_ij-F_ji. This is an identity of ordered block products; no commuting-variables substitution is used.

## 2. Square completion and complex descent

For a row combination v let C(v)=sum_(i,j) v_i v_j F_ij. For v in the list of the four e_i and six e_i+e_j, compute C(v) using four Gram products: plus and minus on the combinations X_0(v)±Y_1(v), and plus and minus on X_1(v)±Y_0(v). Take the plus-minus difference for each pair, subtract the second pair's difference from the first, and divide by two. This yields exactly C(v), by termwise expansion in both orders. The diagonal block is C(e_i), and for i<j the output is
~~~
F_ij = [W_ij-W_ij^T + C(e_i+e_j)-C(e_i)-C(e_j)]/2.
~~~
Compute F_ji by transpose. The total is 16 general and 40 Gram products. Blocks may be rectangular.

For ordinary complex A A^T, for each physical row with new independent ordinary blocks U0,U1,U2,U3 substitute
~~~
X_i0 = U0+i U1,        Y_i1 = (U0-i U1)/2,
X_i1 = U2+i U3,        Y_i0 = (-U2+i U3)/2.
~~~
Both cross terms become ordinary transpose Gram under this invertible Gaussian-rational chart. The target becomes sum_p Ui_p Uj_p^T in every ordered output cell. This uses transpose, not the conjugate transpose: it has no positive-real interpretation.

The exact replay uses only standard-library rationals and Gaussian pairs. It verifies all six small matrices and all 4,096 ordered coefficients per metric, including the zero coefficients. It checks the complete tape, not just its antisymmetric part.

Run `bash replay.sh`.

## Scope and comparison

[Yang--Jang, arXiv:2612.24224v2](https://arxiv.org/html/2612.24224v2) Appendix B.4 states that complex numerical optimization finds 16 terms for block size four but does not give an exact scheme. The same paper proves g≥17 for the positive real metric, whereas the real split metric H above allows g≤16. Thus the general-product count can differ by metric signature over the same field. December 22 searches across arXiv, GitHub, and 2025--26 preprints found no later exact 16-palette. In particular, [Khoruzhii--Gelß--Pokutta](https://arxiv.org/abs/2511.10786) treats structured flip-graph schemes, whereas [Dumas--Pernet--Sedoglavic's rank-48 work](https://arxiv.org/abs/2506.13242) concerns ordinary matrix multiplication. The improvement here is an exact typed upper for the number of general products over a complex (or rational split) form with unrestricted square allowance. It is not a timing or recursion-ratio improvement. The next open target is a square bank small enough to improve the recurrence.
