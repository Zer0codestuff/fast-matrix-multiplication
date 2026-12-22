# F880. A common length-m response jet separates kernels below the triple-pole line

Private necessary theorem, not an unrestricted rank bound. Let a length-(3t) full (\langle2,2,t\rangle) arc approximate the native tensor to order (m>0). Normalize primitive short pivots to one. Let (Z) be a set of labels on which moving quadratic evaluation is onto integrally; assume some integral quadratic (E) vanishes exactly on those moving heads and has a **unit** value at every other head. The last assumption is assured, for example, by choosing nine-wise independent residue evaluations and taking any eight of them: lift the vanishing direction from the residue through the surjective eight-column evaluation. Write (S=Z^c) and let (P_S\) be the largest original scalar pole among S.

Then either (P_S\ge 3m), or `2m≤P_S<3m` and **(|S|\ge 2t)**. In particular a length-(3t) arc with (P<3m) cannot have a repair set of this type of size (>t). No requirement is placed on the minimum poles of S. At (P=2m), F876 is stronger in replacing the full remaining set by the actual maximal-pole labels.

## 1. Analytic common jet, not merely common special value

For any integral short change (G\equiv I\pmod{\epsilon^m}), let (F_G) be the changed cross matrix, and let (\mathcal B,\mathcal C\) be the complementary arrays of F875 in the fixed physical pivot. The short change leaves these arrays unchanged. Then
[
  R_G:=\epsilon^{-m}\mathcal B F_G^{-1}\mathcal C
    \equiv R_I\pmod{\epsilon^m}.                                  \tag{1}
]
Indeed (F_G-F_I) through order (2m-1) is the action of (G-I) on the *native* tensor; the action on the original error starts at (2m). Its cross matrix has width blocks scalar times the identity with coefficients of order≥m. Sandwiching between the unchanged long arrays gives order≥(2m) by F875's unweighted overlap bound for all physical entries and all label pairs. Multiplying on both sides by the two inverses (I+O(\epsilon^m)) changes this estimate only by an error of order≥(2m); use the exact inverse-difference identity. Division by the single (\epsilon^m) gives (1).

Over the complete DVR and in every characteristic, every integral quadratic (q) can be used to achieve
[
             \det(G_q A)=\det(A)-\epsilon^m q(A)
]
**exactly** with (G_q\equiv I\bmod\epsilon^m). Lift one order at a time with the surjective derivative for the smooth determinant quadratic (C1072/F870: (a^T J E a) spans all quadratics because J is invertible). This is a linear change on the raw short vector space, not necessarily a target stabilizer. It nevertheless preserves the same error order m. The fitted pivot denominators are all 1 mod (\epsilon^m).

## 2. Two genuinely disjoint Laurent kernels after repairs

Pick (q_0) whose values on Z equal the integral numbers (\det(A_i)/\epsilon^m) (possible by the stated interpolation). Apply the two changes with (q_0) and (q_1=q_0+E). Their short rank-one completion errors are **exactly zero on Z**, so only terms in S remain in the cross correction. If (P_S<2m), both that correction and the rearranged unit give invertibility of the completed tensor by F875's same Sylvester calculation (with only S and its maximum pole). This is impossible; hence (P_S\ge2m).

Let (d=P_S-2mge0), (s_i=P_S-P_i\ge0) for i in S, and define two exact (S\times S) Laurent-kernel matrices
[
       B_j=\epsilon^d I-\Lambda_j (R_{G_{q_j}})_{SS},\qquad j=0,1.
]
Here (\Lambda_j\) is the diagonal with i-th entry
[
 \epsilon^{s_i} u_i\,
      \frac{\det(A_i)/\epsilon^m-q_j(A_i)}{(G_{q_j}A_i)_{11}},
      \qquad u_i=\epsilon^{P_i}s_i^{\rm scalar}\in R^\times ,
]
where (s_i^{\rm scalar}) denotes its original Laurent scalar, not the nonnegative integer (s_i). By F875 cross replacement and the (I-AB/I-BA) kernel isomorphism as in F876, each exact kernel over the fraction field has dimension at least t. Matrix (1) and the unit pivot denominators show, modulo (\epsilon^m), that (B_j\) may be computed with the same R and with denominator one. The difference of their diagonal entries is thus (\pm\epsilon^{s_i}u_i E(A_i)) modulo (\epsilon^m), with the last factors units on S.

If (x) belonged to both kernels, scale to make it primitive. Comparing equations gives `ε^(s_i) (R x)_i ≡ 0 mod ε^m` for every i, because (E(A_i),u_i) are units. Since each row of (\Lambda_j) also has its factor `ε^(s_i)`, it follows that `ε^d x≡0 mod ε^m`. Note the same `ε^(s_i)` is retained: even a very low pole causes no loss here. For (d<m) this contradicts primitive x. This proves kernel disjointness and `|S|≥2t`. All matrices collapsing the completed tensor were exact over the fraction field; the common jet was used only to compare their true kernels, never to identify a matrix rank over an Artinian quotient with field rank.

## 3. Quantitative transversality at equality

When `|S|=2t` and (d<m), the two true kernels are complementary, each of dimension t. Their integral saturated kernel frames together have largest Smith exponent at most d in the fixed label lattice. Indeed suppose (x_0,x_1) are integral kernel vectors, at least one primitive, with (z=x_0+x_1) divisible by (\epsilon^{d+1}) (so both are primitive). Replace (B_0 x_1) by (B_0 z), divisible by (\epsilon^{d+1}) since (B_0) is integral. Comparing with (B_1 x_1=0) now gives `ε^(s_i)(R x_1)_i≡0 mod ε^(d+1)`, since (1) holds mod (\epsilon^m) and (d+1\le m). The previous argument yields `ε^d x_1≡0 mod ε^(d+1)`, again impossible. In integral bases of the two saturated kernels a primitive coefficient vector gives a primitive member of at least one kernel, so this is precisely the Smith assertion. The two projection operators onto these complementary Laurent spaces consequently have poles at most d.

At (d=0) this recovers primitive complementarity (F876 then additionally uses the finer actual maximal label set and the special field pencil). At (d>0\), complementarity may lose up to d orders and does not by itself establish the GRS classification or force a curve. This is an explicit bridge for carrying those identities through a middle-jet analysis, not a notification of full width-eight progress.
