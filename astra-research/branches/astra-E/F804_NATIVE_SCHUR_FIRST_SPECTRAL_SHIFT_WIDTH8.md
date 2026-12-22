# F804. The native Schur shift and two identical major eigenvalues at first order

Private structural checkpoint, not a width-eight border-rank bound. This connects the local orthogonal lattices to the genuine matrix multiplication Koszul map before discarding full high widths. Under the uniform graph hypothesis of F802, the two opposite major widths necessarily have the same first-order spectral displacement on the entire rank-one quadric. Nonuniform graphs such as C1021's final local model remain out of scope, and higher orders are not controlled.

## 1. Keep the whole width space in the native pivot

At the rank-one quadric D, the full projected Koszul matrix has 5 unit coordinates and a single local equation z per width. The same 5t native unit pivot is invertible in any actual DVR approximant near that locus. Perform block elimination on the physical source and target; the remaining native Schur map is \(D_{\mathrm{nat}}(z,\epsilon)=z I_t\bmod\epsilon\) in the local width coordinates. Here local normal parameter z is zero on D, after absorbing a native unit common to widths. Since the flat term-image sheaves H and H' contain both native maps, the eliminated unit block splits off as a paired free block. No full-width label with special native z but unit sheaf pairing is discarded in this step.

On the surviving t-dimensional pair, use **all** t native columns and native functionals as the first pivot, even if they are not minimal generators. They still give nondegenerate pairing over the fraction field, and reduction of the projection of each image is injective: in an active left width its coordinate is the actual ideal (z,g_i I_i), in an inactive left width it is (z), with the paired opposite coordinates for H'. Extra generators of the two sheaves complete the lists. Thus the same formal monic pivot and orthogonality proof as C1020 applies in size t. Weierstrass replacement of \(D_{\mathrm{nat}}\) yields \(z I_t-B\), \(B\in\epsilon\operatorname{Mat}_t(k[[x,y,\epsilon]])\). The coefficient lattices M,N are saturated, mutually orthogonal and stable under B, B^T respectively; their reductions include the full (unpunctured high) active coordinates as unrestricted A slots. This version ties B to the *actual* native tensor Schur complement, unlike a freely chosen matrix in a local residual model.

The first coefficient \(B_1=B/\epsilon\bmod\epsilon\) is, up to the common sign of monic convention, the first-order physical Koszul variation \(\ker K_0|_D\to\operatorname{coker}K_0|_D\). Indeed before normalization write \(D_{\mathrm{nat}}=zI+\epsilon E(z)+O(\epsilon^2)\); formal reduction of z on its cokernel gives \(B_1=-E(0)\). Eliminating the invertible block identifies \(E(0)\) with precisely the intrinsic first variation from the special kernel to the special coker (changing the lifts of either changes the derivative by a term killed in kernel or coker). The cokernel line is L in each width and the kernel line is \(L\otimes N_D^{-1}\) by Tor. Thus \(B_1\) is a global section of \(N_D\otimes\operatorname{End}(k^t)=O_D(2,2)\otimes\operatorname{End}(k^t)\).

## 2. First-order constraints from the actual ideal reductions

Because \(S^t/M\) and the paired quotient are S-torsion-free, stabilization by B implies stabilization by \(B/\epsilon\) (each product Bm lies in εS^t, so divide and use saturation). After reduction \(B_1\) preserves the actual left ideal coordinates; \(B_1^T\) preserves the paired right coordinates. This is a global sheaf statement on D, as the first variation above is intrinsic and the fixed width labels do not change between normal charts.

In particular the first coefficient has no entry into inactive left labels from active left. Within the left active block, the major row has zero entry from every other active slot: preservation on the punctured locus requires the corresponding section of \(O_D(2,2)\) to vanish along the whole (4,4) divisor Γ, and \(H^0(O_D(-2,-2))=0\). The same holds for the major row of the transposed right active block. Write λ_L,λ_R for the two major diagonal entries, sections of O_D(2,2). Also, if a high slot has curvilinear ideal (x⁴,y), a first-order entry into it from an unmodified high must vanish on the entire y=0 ruling: its restriction has degree at most two and vanishes on its length-four jet. These are constraints on actual derivatives, not a ban on higher-order effects.

## 3. Comparison under the uniform graph assumption

Order width coordinates left-active then right-active. Project M onto its first half and write its rational graph matrix \(C=\epsilon^k\Delta/f\), where f generates the determinant of its projected lattice, f0=g=x⁴y⁴ up to a unit, and \(k\ge1\). This is the denominator bound of F801 followed by removing the common ε-adic valuation. Assume the uniform F802 hypothesis: mod g, \(\Delta_0\) is in the single (right major,left major) coordinate and equals ℓ there, with ℓ coprime to g. The single coordinate shape follows from the same ideal test as in F802: all other rows and columns come from full or finite-colength ideals after reduction, so their coefficients in A/g are killed by a finite-colength ideal and vanish in this pure curve ring.

The actual relation that B preserves the graph is
\[
  B_{21}+B_{22}C=C B_{11}+C B_{12} C.
\]
Every block of B is divisible by ε. Its 21 block is therefore divisible by ε^(k+1); this is first seen in the fraction field with the ε-adic valuation, then follows in S. Multiply the first possibly nonzero order of the displayed relation by f and reduce mod ε and g. The quadratic graph term has order at least 2k+1>k+1. The surviving equation is
\[
 B_{22,1}\Delta_0-\Delta_0 B_{11,1}=0\quad\bmod g .
\]
By the major row/column vanishing from §2 this reads \(\ell(\lambda_R-\lambda_L)=0\bmod g\). Coprimality yields that the difference vanishes along the (4,4) divisor scheme at p0, i.e. to multiplicity at least four on BOTH Borel ruling components; its being a global O_D(2,2) section then forces \(\lambda_R=\lambda_L\) everywhere on D. Scheme-theoretic multiplicity follows by localization at each height-one local branch and globalization on that irreducible ruling.

A scalar common displacement may be removed at this first order by moving the quadric slice; this is not used. Later normal coefficients need not be global sections of the same low degree after removing successive spectral interactions. In nonuniform cases ℓ may share components with g and only a weaker branchwise divisibility follows. No closure of the final curvilinear charts is claimed.
