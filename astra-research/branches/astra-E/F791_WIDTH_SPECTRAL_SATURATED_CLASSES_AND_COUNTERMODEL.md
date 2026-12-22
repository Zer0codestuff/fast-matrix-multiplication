# F791. The spectral two-Quot class test is compatible with every even width

Private exact negative control to F790. The simultaneous commutator factorization, even with both global spectral subbundles and their exact K-classes, is strictly weaker than a genuine diagonal term factorization. The issue is not repaired simply by proving the limiting bundles saturated.

## 1. What simultaneous saturated limits would force

Use the F790 spectral quadric Y={T²−zT−xy=0}, finite degree two over P². The physical eigenvalue module on Y associated to \(k^2\otimes k^t\) is \(L^{\oplus t}\) with \(L=\mathcal O_Y(1,0)\) after choosing ruler names: the eigenvalue cokernel of \(TI-W\) is the tautological quotient of the physical 2-space by its image line. Involution σ:T↦z−T swaps the two rulers (adjugate of the 2×2 rank-one matrix). The relation [W,Z]W=(zI−W)[W,Z] and the identity \(M_W=[W,Z]\ker G_W\) pair the normalized spectral subspaces as \(S\) and σ*S. To make this comparison globally, take saturated subsheaves in \(L^t\), which are determined by their generic vector subspace (intersect it with the fixed ambient sheaf, since the quotient is torsion-free). At the generic point, [W,Z] acts between the two distinct eigenline components by scalar times the identity in the width coordinates; hence their two normalized subsheaves differ exactly by σ. Here the two eigenvalues are generically separable, also in characteristic two (the derivative is z).

Hypothetically assume both special subobjects are saturated, so their exact fixed K-classes from Quot still describe π*(L⊗S) and π*(L⊗σ*S). Write \(r=t/2\), \(c_1(S)=(-a,-b)\), and \(\mathrm{ch}_2(S)=c\). Left subobject generic class \(t[\mathcal O(-1)]\) has Hilbert polynomial \(r(n^2+n)\). The right kernel generic class \(2t[\mathcal O]-t[\mathcal O(1)]\) has polynomial \(r(n^2+n-2)\). On Y the left polynomial is
\[
  r(n+2)(n+1)-a(n+1)-b(n+2)+c
\]
and the right swaps a,b. Thus a+b=2r, c=b, and c=a−2r=−b. Numerically necessarily \(b=0,a=2r,c=0\). This is consistent: take \(S=\mathcal O(-2,0)^r\subset\mathcal O^{2r}\) by the direct sum of r maps with basepoint-free pair of degree-two sections. This calculation is conditional on both saturations, and does not prove that the Quot limits of a genuine arc have them.

## 2. Concrete linear commutator model with precisely these ranks and classes

In every field take the Pauli matrix units \(U=E_{12},V=E_{21},Z_0=E_{11}\) on \(k^2\) and \(J=[U,V]=\operatorname{diag}(1,-1)\). Start with width t=2 and normalized physical slices \(X=\operatorname{diag}(U,U), Y=\operatorname{diag}(V,V), Z=\operatorname{diag}(Z_0,Z_0)\), in two width blocks of size2. Let the defect space have dimension2 and set
\[
 F_X=\binom I0,\quad F_Y=\binom 0I,\quad F_Z=\binom{-V}{U},\qquad
 G_X=(0,J),\quad G_Y=(-J,0),\quad G_Z=(-UJ,-VJ).
\]
The three identities \([M,N]=F_N G_M-F_M G_N\) are exact over the integers: for X,Y the result is diag(J,J), for X,Z it is diag(UJ,UJ)=−X, and for Y,Z it is diag(VJ,VJ)=Y. They imply the same for all combinations by bilinearity. The linear pencils \(F_W=xF_X+yF_Y+zF_Z\) and \(G_W=xG_X+yG_Y+zG_Z\) have constant ranks two on P². If x or y is nonzero a corresponding 2×2 block is invertible, because adding a nilpotent to a scalar identity preserves this determinant. If only z is nonzero, the two nonzero complementary matrix units have no common kernel for F and their images span for G. The bundle images and kernels are consequently actual saturated subbundles with exactly the F790 generic classes, and the previous invariant/paired relations hold everywhere they are defined. Repeat r times to get the same countermodel for width 2r.

To see the missing condition concretely, try lifting X,Y to commuting block matrices using these exact F,G and unknown bottom-right \(X_d,Y_d\). The top-right commutation equation forces \(X_d=U,Y_d=V\) by its two separate physical blocks. The bottom-left defect is then \((2U,-2V)\) and the bottom-right defect is \(3J\). They cannot both vanish in any characteristic. Thus this witness is NOT a commuting completion or an approximate MM algorithm. It shows the upper-left commutator identities, all-W injectivity/surjectivity and codimension-one pairing alone cannot prove even-width nonsaturation. Nothing here rules out other models satisfying the full commuting conditions, nor does failure of exact completion imply failure of a divergent completion arc.
