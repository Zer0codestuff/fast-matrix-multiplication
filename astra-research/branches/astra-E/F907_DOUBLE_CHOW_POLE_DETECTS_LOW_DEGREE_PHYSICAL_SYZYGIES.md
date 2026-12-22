# F907. Double-pole boundary requires a low-degree physical evaluation syzygy

Private strengthening of F905/F906. Works in every characteristic for the full saturated \(\langle a,b,t\rangle\) arc. The two primitive physical long-evaluation pencils are not merely required to be deficient on one side at \(P=2m\); at least one must have a specific low-degree **normal syzygy**. In the 22 case that is exactly a nonzero homogeneous quadratic row relation on one of the two width evaluation pencils. An evaluation-deficient pencil whose first left Kronecker minimal index is three does NOT by itself evade the double-pole argument.

Let \(C_0\subset W\), \(B_0\subset W^*\) be the complete primitive width spans. Define a finite linear map
\[
 \Phi_C:\bigl(\operatorname{End}(U)/kI\bigr)\otimes C_0^*
   \longrightarrow \bigoplus_i
       \bigl(\operatorname{Sym}^3 U^*\otimes\Lambda^2 U\bigr),
 \qquad
 \sum F_j\otimes \ell_j \longmapsto
 \left[u\mapsto \sum_j(F_j u\wedge u)\,\ell_j(C_i^0(u))\right]_i .
\]
Similarly define \(\Phi_B\) on \(\operatorname{End}(V^*)/kI\) using \(\nu B_i^0\in B_0\) and its dual. These are computed from the actual primitive residue factors, not from assumed generic spans. Then:

* If both \(\Phi_C,\Phi_B\) are injective, \(P>2m\).
* If both injective and both primitive long arrays stay in their constant width spans through order \(k\), \(1\le k\le m\), the same quantitative conclusions as F906 hold: \(P\ge2m+k/2\), or \(P\ge2m+k\) when the two width spans are complementary.
* In the \(2,2\) case, \(F_j u\wedge u\) identifies \(\operatorname{End}(U)/kI\) with all binary quadratic forms (the map in F805, valid also in characteristic two). Thus failure of injectivity is literally a quadratic row syzygy \(r(u)C(u)=0\), with row coordinates in \(C_0^*\), and analogously for B. A constant row syzygy cannot occur because \(C_0\) is the COMPLETE primitive span and not an unnecessarily larger ambient space.

## Proof of the physical test

Modulo the two long-basis tangent directions the fast width error block \(C_0\to W/B_0^\perp\) has class in the tensor product of the two domains of \(\Phi_C,\Phi_B\): this is the elementary tangent-to-Segre identification in F905 §2 with the two width-dual slots. For a fixed \((u,\nu)\), testing whether a short output lies in \(T_{u\otimes\nu}\) is equivalent to wedging its two physical slots against \(u,\nu\), respectively. Indeed the kernel of \(v\otimes w\mapsto(v\wedge u)\otimes(w\wedge \nu)\) is exactly \(U\otimes k\nu+ku\otimes V^*\) (quotient out the two lines; each residual factor map is injective).

The first-order double native Chow-pole equations of F905, varying all safe incident projected kernels through \(u\otimes\nu\), say precisely that this normal class is killed by \(\Phi_C\otimes\Phi_B\). Each side's physical evaluation enters its own polynomial, so the two maps really tensor: identity on the generic \((u,\nu)\) implies the polynomial identity. If both maps are injective their tensor product is injective, forcing the fast error block to lie entirely in the genuine long-basis tangent directions. Cancel it by the same regular gauge. F905's three-weight argument and Sylvester now exclude \(P=2m\).

With thick order-k width jets, use the truncated order-\((m+k)\) double-pole computation of F906. Project the moving factors into their constant width spans, allowed through that order because the error begins in order m. The resulting two maps are the same linear maps with moving projected coefficients; they are injective with split image through the truncated DVR if their residues are injective (some maximal minors are units). Thus the tensor product normal test remains injective through the stated precision, not just at the first coefficient. Remove those tangent coefficients and apply F906's width weights. No new claim on the rank-one completion or the error block beyond order \(m+k\) is needed.

This test is strictly about polynomial evaluations: for 22 one may find the degree-two syzygies by a four-coefficient binary-cubic linear system. It can be more selective than asking if the pencil has generic full rank, since a kernel first appearing in degree three leaves \(\Phi\) injective. For larger short sides the wedge target replaces the scalar conic test; the formula above is the actual criterion rather than an informal Kronecker identification.
