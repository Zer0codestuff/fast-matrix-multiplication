# F892. The uniform near-double-pole chart cannot hide all response below its excess order

Private structural continuation of F880/F890. Use full width eight, 24 terms, any-nine-independent quadratic residue heads, and \(P=2m+d<3m\) with \(d\ge0\). In each common unit-pivot chart, put \(R(\epsilon)=\epsilon^{-m}\mathcal B F^{-1}\mathcal C\), with the original integral scalar units absorbed as row factors. Then **\(R\) cannot be divisible by \(\epsilon^d\)**. At \(d=0\) this recovers precisely the already excluded F890 chart. At \(d=1\), if all poles are equal to \(P=2m+1\), its nonzero early response \(R_0=R\bmod\epsilon\) necessarily satisfies
\[
    R_0\operatorname{diag}(q)R_0=0\quad(q\in C_2),\qquad
    R_0\operatorname{diag}(\kappa)R_0=0 .
\]
Here \(C_2\) and \(\kappa\) are the same residue evaluations and unit-pivot determinant normal values as F876. This is not a full exclusion of the one-layer-higher pole case, nor any unconditional width-eight bound.

## 1. Divisibility would recreate the forbidden field pencil exactly

If \(R\in\epsilon^d\operatorname{Mat}(R_{\rm DVR})\), then the corresponding \(R_G/\epsilon^d\) has **the same residue for every common quadratic repair**, since \(R_G-R\in\epsilon^m\) by F880 and \(d<m\). In the exact corrected Sylvester kernel matrix of F880, divide by the global \(\epsilon^d\). This is an integral matrix for every repair. Its residue is exactly the common field family \(I-\operatorname{diag}(\kappa-q)\overline{R/\epsilon^d}\) on the maximal-pole label block, since the nonmaximal scalar weights retain their positive relative powers and become identity rows. It has nullity at least eight for every q because its actual generic kernel does. Thus F876/F877 reproduce all24 maximal and the residue quartic \(C\), with the same mismatch lower eight. The rank-drop and spectral arguments F883/F884/F885/F890 need only that exact field pencil and the intrinsic first-normal error order m, not that d actually vanish. They again give at most four mismatches. Thus assuming the stated divisibility is impossible. No higher common jet or flat lift of the quartic is needed for this implication.

## 2. First excess level with equal poles: compress the common leading matrix

Now take \(d=1<m\) and all \(P_i=P\). Fix any eight labels Z, interpolate a full quadratic repair \(q_0\) on Z, and lift a vanishing direction e on Z unit on its complement \(S\), of size 16, exactly as F880. Let \(D_\lambda(\epsilon)\) be the diagonal \(\det(A_i)/\epsilon^m-q_0(A_i)-\lambda e(A_i)\) on S. For all but finitely many residue \(\lambda\), this diagonal is a unit. The exact kernel matrices over the DVR have nullity at least eight and, after multiplying on the left by the inverse diagonal, agree with
\[
              \epsilon D_\lambda^{-1} - R_{SS}(\epsilon)
\]
through order \(\epsilon^1\) (errors in \(\epsilon^m\), \(m\ge2\)). Scalar units were absorbed in R and re-normalization of pivots changes nothing through this order.

Set \(J=R_0|_{S,S}\) of rank k, \(\mathcal K=\ker J\), \(\mathcal W=\operatorname{im}J\). Eliminate a unit rank-k pivot over the DVR, then divide its residual Schur block by \(\epsilon\). On residues this is the linear map
\[
    \mathcal K \longrightarrow k^{16}/\mathcal W,\qquad
    x\longmapsto D_\lambda(0)^{-1}x-R_1^{\rm eff}x\pmod{\mathcal W}
\]
where the second term is a fixed first-order contribution, independent of \(\lambda\). This may be seen by taking constant bases of \(\ker J\), its complement, \(\operatorname{im}J\), its complement; the correction through the invertible block is quadratic in the off-diagonal terms of positive order. The map has a kernel of dimension at least eight. In particular \(k\le8\).

For two distinct admissible \(\lambda,\mu\), the common kernel has dimension at least \(8+8-(16-k)=k\). Subtracting their equations places that intersection inside
\[
   \left(D_\lambda(0)^{-1}-D_\mu(0)^{-1}\right)^{-1}\mathcal W,
\]
which has dimension exactly k, because the diagonal difference is a unit (e is a unit at every coordinate in S). Hence the displayed space is wholly contained in \(\ker J\). Equivalently
\[
          J D_\lambda(0) D_\mu(0)\operatorname{diag}(e)^{-1}J=0
\]
(the irrelevant scalar \(\lambda-\mu\) was removed). Expand over the dense set of admissible \(\lambda,\mu\). The bilinear coefficient gives \(J\operatorname{diag}(e)J=0\); the linear coefficient gives \(J\operatorname{diag}(\kappa-q_0)J=0\) in the residue. Here the exact first-order comparison is required only modulo \(\epsilon^2\); no Hensel choice after the unit pivot changes the common Schur term.

Finally for any pair \(i,j\) of labels choose a nine-set avoiding them and use the eightfold vanishing directions on it, just as in F877. Each direction is zero on its eight deleted coordinates, and they span \(C_2\); hence \(R_0\operatorname{diag}(C_2)R_0=0\) as global 24×24 identities. The term \(\kappa-q_0\) is likewise zero on its repaired indices, so the second local identity patches to \(R_0\operatorname{diag}(\kappa)R_0=0\). Section 1 shows \(R_0\ne0\) in this \(d=1\) situation. This is a nontrivial isotropic early layer that the exact \(P=2m\) specialization did not have.
