# C1044. Remaining balanced masked-five: Borel multiple-line classification, new partial formal exclusion

Use C1043's width-split balanced survivors, where \(a_L=a_R=0,\ b_R=4,\ \delta=1\), and the latent curve \(C\) has degree \(d_C=z+1=4\) or 5 supported on a union of parallel rulings of D. The curve includes the original spectator ruling \(\ell\). The left class is \((a_L,b_L)=(0,5-d_C)\) and left positivity gives \(\chi(O_C)\le 1-3(5-d_C)\). The results below explicitly distinguish possible embedded points of C. No total rank claim.

## 1. Reduce to monomial partition at one ruling, with actual Hilbert polynomial preserved

The width-split pair admits further action of the short output GL₂ and of the input Borel stabilizing the missing physical direction. They commute with the width torus and preserve the mask. Take a simultaneous Borel-fixed limit in the saturated Quot closure. The old active rank and bidegree on D stay fixed: the old quotient blocks are already separate, and are families on the same reduced D from the native old image. The spectator actual quotient is likewise now a separate flat family on X; its curve Euler characteristic and degree are read from its K/Hilbert class \(S/J\), so are preserved. Properness and a new genuine DVR lift have the same scope as C1043. The Borel in the factor parameterizing these parallel lines has a unique fixed point (the spectator \(\ell\)), hence the one-dimensional support of the fixed C is entirely that line, possibly with zero-dimensional parts.

Use the open complement of the opposite parallel line in \(P^3\), projected onto \(\ell\simeq P^1_u\). In the finite chart (longitudinal first coordinate 1), write the short matrix with first column \((1,u)\), second \((v,uv+r)\). D has equation \(r=0\). A Borel unipotent translates u and leaves (v,r) unchanged, so the ideal in this chart is extended from k[v,r] (translate in the algebraic group over the algebraic closure, not just finite-field points). The two independent torus weights then make that ideal monomial in v,r. There are no punctual embedded modifications in this finite chart. Remove any punctual parts of C to get its pure, unique saturated extension in the other base chart (the other parts only increase chi by their lengths). Thus the pure curve is described by a partition of \(d_C\), with standard monomials \((a,b)\) for \(0\le a<\lambda_b\). At the other chart \(t=1/u\), one has \(v'=v+t r,\ r'=-t^2r\). The pure structure on that chart is exactly the image lattice of its normal polynomial ring in the generic normal algebra, since purity means torsion-free over the base DVR.

For each total degree \(n\), rows are the standard monomials \(v^{n-b}r^b\), columns are all \((v')^{n-j}(r')^j\). The coefficient matrix has entries \((-1)^j\binom{n-j}{b-j} t^{b+j}\) for \(b\ge j\), zero otherwise. The determinant lattice index is the minimum \(\sum b+\sum j\) over nonzero square maximal minors of the numerical binomial submatrix; this accounts for binomial cancellation in small characteristic. Since the pure curve is finite and torsion-free over \(\ell\), it is a vector bundle there and its \(\chi\) equals degree plus rank, hence \(d_C\) minus the sum of these minima. The exact enumeration in fmm_C1044_masked5_borel_monomial_curves.py and C-FMM-1044-monomial-curves.json considered all partitions of 4 and 5, and all integer minors are 0, ±1, ±2. Therefore testing characteristic 0 and 2 covers every field for this genus calculation.

## 2. Degree four forces a planar quadruple line; degree-five pure possibilities restricted

For degree 4, chi ≤−2. The unique pure shape with chi ≤−2 is \(\lambda=(1,1,1,1)\), chi exactly −2, no punctual parts allowed. It is the planar quadruple line: on the finite chart its ideal is \((v,r^4)\), hence the pure global extension is the plane \(v=0\) (short coordinate linear equation) with a fourth power of the transverse linear coordinate within that plane. This is a geometric reduction of the degree-3 defect, not an exclusion: the old left \((0,1)\) major slot can still obstruct F756.

For degree 5, chi ≤1. Pure shapes allowed in all characteristics are
\[
 (1,1,1,1,1):-5,\quad (2,1,1,1):-2,\quad (2,2,1):-1,\quad
 (3,1,1):0,\quad (3,2):1.
\]
Punctual parts can add at most \(1-\chi_{\rm pure}\), and these possibilities have not all been excluded. For \((3,2)\) no punctual part can occur.

## 3. Exact spectator Ext vanishing test for pure schemes

For a pure scheme, \(N=I_C|_D(0,3)\) has no base \(t\)-torsion at infinity: if \(t f=r'g\) for \(f,g\) in the pure local ideal, then \(t\mid g\) in the ambient regular chart, and purity ensures \(g/t\) is still in the ideal, so \(f\) was already zero in \(I_C/r'I_C\). The two torus gradings let us calculate global sections explicitly; trivialize the \(O(0,3)\) factor by the same nonvanishing homogeneous v-coordinate near \(\ell\) on both u-charts. At finite u, a monomial \(u^j v^a r^b\), \(j,b\ge0\), has combined base torus weight \(j+b\). At infinity the ambient variables \(t,r'\) have opposite weights and \(v'\) weight zero. Any section in the homogeneous quotient admits a homogeneous lift locally (affine patches, Gm grading). The weights can agree only at zero, with \(j=b=0\) in the finite chart, and no t or r′ in the infinite chart. A surviving section hence restricts away from \(\ell\) to \(v^n\) with \(0\le n\le3\), and on the two charts the only lifts of this weight are \(v^n\), respectively \((v')^n\). This is compatible in \(I_C/(rI_C)\) iff \(n\ge\lambda_0\) and
\[
 \binom{n}{b}=0\text{ in the field for every }1\le b\le n
   \text{ with }v^{n-b}r^{b-1}\text{ standard.}
\]
Indeed expansion gives \(\sum_{b\ge1}\binom nb t^b v^{n-b} r^b\), and a term lies in rI iff the preceding monomial belongs to I. Pure normal-chart lattices justify this test whether or not C is planar. There are no additional torsion sections: a section with zero finite-chart value would be base torsion at infinity, just excluded.

The test gives vanishing for the planar quadruple and every allowed pure degree-five shape except \((3,2)\) in characteristic 3. The latter exception is real: \(v'^3-v^3=t^3 r^3\in rI\) since \(r^2\in I\). In the presence of true embedded points the Tor of their punctual quotient under restriction can give new sections; we do not extend pure vanishing to such schemes.

## 4. A scoped new exclusion of pure degree-five fixed shapes except the characteristic-3 shape

In this degree-five branch \(b_L=0\), so the width-split old side has two full ordinary high widths and two native Q² low widths, **no major low width**. The only other low target is the spectator preimage \(H_{\rm spec}\), with \(0\to Q\to H_{\rm spec}\to J=I_C(1)\to0\). Here \(\operatorname{Hom}(Q,J)=0\) for any \(C\) of degree≥2 supported on the line: \(h^0(J)\le1\) (otherwise C contained in a linear line as a scheme, degree at most 1), and an Euler syzygy among four coordinate functions with four entries all scalar multiples of the same plane equation is zero. Hence the only Hom(Q,\(H_{\rm spec}\)) is its one native Q source. Also \(\operatorname{Hom}(U,J)=H^0(Q\otimes I_C)=0\), since a nonzero constant section of Q has a single-point zero scheme, not a curve. This implies \(\operatorname{Hom}(U,H_{\rm spec})=0\).

For each ordinary high block, the Cartier test yields
\[
 \operatorname{Ext}^1(i_*O_D(3,0),H_{\rm spec})
 = H^0(H_{\rm spec}|D(-1,2)).
\]
The restricted sequence \(0\to Q_D(-1,2)\to H_{\rm spec}|D(-1,2)\to I_C|D(0,3)\to0\) is exact since J is torsion-free on X. When §3 gives vanishing its H⁰ is the native dimension 2; \(\operatorname{Hom}(Q^2,H_{\rm spec})\) injects into it (Hom(U,Hspec)=0), hence is all of it. This is exactly the required old-wedge Ext pullback injection for the exceptional low target, and the other native targets have Ext¹(U,−)=0. The left has generic true full term image direct sum; F756's formal induction now contradicts Hom(U,term sum)=0. This rules out the **pure width- and Borel-fixed degree-five cases with §3 vanishing**. An arbitrary pure arc might acquire embedded points in the Borel closure, so do not claim a pure-arc exclusion merely from this fixed-case result. Remaining balanced cases: planar quadruple with the old major width, possible embedded points on permitted degree-five pure supports, and the pure (3,2) exception in characteristic3. Generic-left-rank27 and unbalanced degrees are unaffected.
