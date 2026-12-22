# F881. At near-threshold equality, one saturated image controls every repaired kernel

Private analytic strengthening of F880; still not a full width-eight exclusion. Remain in the (\langle 2,2,t\rangle) situation, with a repair set (Z\) as in F880, (S=Z^c), `|S|=2t`, and (P_S=2m+d<3m). Allow unequal individual poles on S. Fix one affine family of repair quadratics (q_\lambda=q_0+\lambda E) as in F880. Thus (E(A_i)) is a unit on S and zero on Z. Discard the finitely many residue scalars `λ` for which some (d_{\lambda,i}:=\det(A_i)/\epsilon^m-q_\lambda(A_i)) is not a unit. Below the actual determinant pencil matrices (B_\lambda) and their saturated rank-t kernel lattices (K_\lambda) are the EXACT Laurent objects of F880.

There is one saturated rank-t lattice (L\subseteq R^S) such that, for every admissible λ, as literal embedded direct summands over (R/\epsilon^{m-d}),
[
               K_\lambda\equiv\operatorname{diag}(d_\lambda)L
                                      \pmod{\epsilon^{m-d}} .       \tag{1}
]
In particular every residue basis of L has zero entries at labels (i) with (P_i<2m). If (R_0\) denotes the common integral response matrix before reduction, (R_0=(R_I)_{SS}), (w_i=\epsilon^{P_S-P_i}[\epsilon^{P_i}s_i^{\rm scalar}]) (use the full integral scalar unit, not just its residue), and (d<m/2), then additionally
[
 \begin{split}
 \operatorname{diag}(w)R_0\operatorname{diag}(d_\lambda)L
                       &\equiv\epsilon^d L
                                    \pmod{\epsilon^{m-d}},\\
 \operatorname{diag}(w)R_0\operatorname{diag}(E(A_i))L
                       &\equiv0\pmod{\epsilon^{m-d}} .
 \end{split}                                                       \tag{2}
]
The first congruence in (2) means equality of the two operators on L, if the right is read as ε^d times its inclusion; both congruences hold also if (d\ge m/2), but then the indicated ε^d term vanishes in this precision. These conclusions restrict actual high-pole kernels, not correspondences between hypothetical field approximants.

## Proof

Fix an admissible reference parameter μ and let (I_\mu\subset R^S) be the saturated image lattice of (B_\mu). Because the exact fraction-field kernel dimensions are t and the size is (2t), this image has rank t and is a direct summand as an integral lattice. This statement concerns the SATURATED image, not the actual image of the integral matrix.

For any other admissible λ and any (x\in K_\lambda), F880 §1 and the pivot denominators (1\bmod\epsilon^m) give
[
 \begin{split}
    B_\mu x
       &\equiv \operatorname{diag}(w_i(d_{\lambda,i}-d_{\mu,i}))R_0 x
               \pmod{\epsilon^m} \\
       &\equiv \epsilon^d
            \operatorname{diag}((d_{\lambda,i}-d_{\mu,i})/d_{\lambda,i}) x
               \pmod{\epsilon^m}.
 \end{split}
]
The second equality uses the exact (B_\lambda x=0), with unit (d_{\lambda,i}); it does NOT divide by the weighted powers (w_i). The displayed diagonal equals a nonzero constant scalar times `diag(E(A_i)/d_{λ,i})`, which is invertible. Therefore `ε^(−d) B_μ` maps (K_\lambda) into (I_\mu) integrally and has injective residue map into the ambient (k^S): (K_\lambda) itself is saturated, and the residue formula acts by a diagonal unit. Since the image rank is t as well, it maps onto (I_\mu) by Nakayama over the DVR. The same formula through order (m-d-1) shows
[
 K_\lambda\equiv\operatorname{diag}(d_\lambda/E(A_i)) I_\mu
                                          \pmod{\epsilon^{m-d}} .
]
This gives (1) with (L\) the integral diagonal reparametrization of (I_\mu) for all λ≠μ. To also include μ, use a second reference and compare at any third admissible parameter; their transported lattices agree modulo the precision by the unit diagonal equality. There are arbitrarily many such parameters over the algebraic closure.

Now if (P_i<2m), then (P_S-P_i>d). Its exact kernel equation (\epsilon^d x_i=\epsilon^{P_S-P_i}\times(\text{integral})) forces (x_i\in\epsilon R). Unit diagonal in (1) gives the same on L. For (2), given (y\in L), take a kernel representative (x\equiv\operatorname{diag}(d_\lambda)y\pmod{\epsilon^{m-d}}). Apply its exact kernel equation, use (1) of F880 to replace the response and pivot denominator, then cancel the common unit `diag(d_λ)`. The first equation follows through this precision, and subtraction at two distinct scalars proves the second. Its sign is immaterial.

## Remaining issue

At (d=0) the construction is compatible with the constant pencil method of F876–F878. At (d>0) it does not force the two transported lattice reductions to be complementary (they may have elementary divisors as large as d). Nor are the transported lattices over different repair sets Z known to have one common global extension. Those two missing comparisons prevent copying the threshold ( (1,3)/(3,1)) classification. The new statement is actual integral control through order (m-d), and can be used without assuming primitive first-order span or equal poles.

## 4. Pole-budget corollary (all retained labels)

In fact the exact row equation gives `x_i divisible by ε^max(0,2m−P_i)` for every integral vector in either saturated kernel, not just its reduction. Their sum has largest Smith exponent at most d by F880 §3, and hence contains `ε^d R^S`. It follows, by testing each coordinate axis, that
[
           P_i\ge2m-d=4m-P_S \quad(i\in S).
]
Its determinant valuation is at most (t d): a saturated rank-t kernel already inside the sum gives at least t zero Smith exponents, and no exponent exceeds d. The same row divisibilities give the lower bound on that determinant. Thus
[
                \sum_{i\in S}\max(0,2m-P_i)\le t d .
]
For uniform width-eight heads one can choose any eight labels as Z, with their integral repair and unit complementary direction. If (P<3m), retaining any chosen label in such a chart shows its pole is at least (4m-P). The sum of the 16 largest deficits is at most (8(P-2m)). These conclusions use exact Smith isolation and do not classify the residual directions of the kernels.
