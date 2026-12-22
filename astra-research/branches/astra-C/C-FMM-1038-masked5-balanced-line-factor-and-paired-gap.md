# C1038. Balanced masked-five branch: recover exact paired row sheaf without the latent line

Assume a border-14 arc, the left generic term image has rank 28, and the active special left and right ranks in C1037 are both 2 (right \(e=0\)). This is a scoped consequence, not yet an exclusion of this branch. Other rank allocations are open.

Let \(G=9Q\), \(F=10\Lambda\) over the total \(X_{\rm DVR}\), \(H\subset F\) the flat left term-image closure and \(H'\subset G^*(1)\) the flat right row-image closure. H is reflexive, by the flat Quot depth computation and the generic injected direct sum. H′ is torsion-free and locally free at special total-codimension-two points by flatness of its quotient. We do not require global reflexivity of H′. Write \(N=\operatorname{im}(H^*(1)\to H')\), where factorization through \(H'\) follows from flatness and agreement on the generic fiber. The kernel \(L_{\rm tot}\) is rank-one reflexive (kernel into a torsion-free ambient), hence a line, with generic degree \(e\).

### 1. Codimension-two factor defect

At the generic point of special \(D\) the total local ring is regular of dimension two with vertical variable \(\varepsilon\) and primary equation \(z\) for \(D\) in the special fiber. H is free. Even without general reflexivity of \(H'\), \(H'\) is free here: the quotient \(G^*(1)/H'\) is DVR-flat, yielding depth \(\ge1\) there. The \(27\times28\) map \(H^*(1)\to H'\) is surjective at every height-one point of this local ring. Horizontally this is definition because left generic image identifies with the full term direct sum; vertically it follows from a unit maximal minor of the native tensor of generic rank 27 on special \(X\). Its signed cofactor vector generates its kernel up to a unit (no common height-one divisor). Reducing this vector modulo \(\varepsilon\), its exact common \(z\)-valuation is
\[
 m_D = 4-r_L-r_R .
\]
Indeed the torsion of \(\operatorname{coker}(G_0\to H_0)\), a subsheaf of the native \(S\oplus L_D^4\), has length \(4-r_L\) at this DVR. This is the maximal-minor valuation of \(H_0^*(1)\to G_0^*(1)\). Factoring through \(H'_0\) subtracts right torsion-divisor length \(r_R\). Off \(D\) there is no such factor defect because \(K_0\) has full column rank off \(D\) (the exceptional line \(\ell\) lies in \(D\)). Thus, when \(r_L=r_R=2\), the map onto \(H'\) is surjective in codimension ≤2.

### 2. Eliminate higher-codimension defect without assuming right reflexivity

\(N\) is torsion-free, and in special codimension two it is equal to \(H'\), which is locally free at *special* codimension two by flatness of its quotient. At generic-fiber points, \(N\) is the image of the term row bundle, and need not be reflexive at its own codimension-two points. This does not obstruct the following local argument at special points: the cokernel \(H'/N\) is vertical, vanishes in special codimension ≤2, and is zero by depth at any minimal point of its support. Indeed in a regular total local ring of dimension \(d\ge3\), \(0\to L_{\rm tot}\to H^*(1)\to N\to0\) gives depth \(N\ge2\) by the depth lemma (H is reflexive, being the flat closure of the generic injected direct sum). Any \(H'\) is torsion-free, so \(0\to N\to H'\to H'/N\to0\) at a minimal support point, where the difference has finite length, contradicts \(H^1_{\mathfrak m}(N)=0\). We do not need to claim global reflexivity of the generic right image. Therefore
\[
 0\longrightarrow L_{\rm tot}\longrightarrow H^*(1)\longrightarrow H'\longrightarrow0
\]
is exact.

### 3. Recover the old dual base-change gap modulo the single line

Let \(M_0=\operatorname{coker}(G_0\to H_0)\) and \(J\) its torsion-free quotient, the actual rank-one subsheaf of \(S\) from C1037. Its degree is 1, hence \(J^{**}\cong O(1)\). The kernel of \(H_0^*(1)\to G_0^*(1)\) is \(J^*(1)\cong O\). Universal coefficients inject \(H^*(1)/\varepsilon \to H_0^*(1)\), with cokernel \(\operatorname{Ext}^1(H,O(1))[\varepsilon]\). Its internal kernel in the composite to \(G_0^*(1)\) is \(L_{\rm tot}/\varepsilon\), since the paired sequence of §2 stays exact by DVR-flatness of \(H'\), and \(H'_0\to G_0^*(1)\) remains injective by flatness of the right Quot. Both \(L_{\rm tot}/\varepsilon\) and \(J^*(1)\) are \(O\); the inclusion is nonzero and hence equality. Thus **globally**
\[
 \operatorname{im}\bigl(H_0^*(1)\to G_0^*(1)\bigr)/H'_0
       \cong \operatorname{Ext}^1(H,O(1))[\varepsilon].
\]
This is the same paired torsion-gap interface as the square case F747, now with the single latent line removed, not an independence assumption on its specialization.

At the generic point of \(\ell\), where the local special ring has dimension two, \(J\) is contained in the unique saturated \(I_\ell(1)\) on its constant line, and \(S\) has local form \(R_0^2\oplus\mathfrak m\) with that saturated line the \(\mathfrak m\) summand up to trivialization. The native scalar residue \(k\) injects into \(\operatorname{Ext}^1(J,R_0)\) since \(J\subset\mathfrak m\) has finite-colength difference, and then into \(\operatorname{Ext}^1(M_0,R_0)\) since the kernel in \(0\to T\to M_0\to J\to0\) is torsion (so \(\operatorname{Hom}(T,R_0)=0\)). By naturality it survives in the canonical right quotient and hence in the actual one. **This does not yet show it survives modulo the right actual active image**; that needs a compatible graph splitting or an argument separating the active image at \(\ell\). Also \(J\) need not be saturated in \(S\) in codimension two. Thus the original exact-K positivity contradiction is not claimed.

Editorial scope: the generic right row image need not be reflexive in codimension two. Only its local freeness at special points of total codimension two and its torsion-freeness are used above; no global right reflexivity is required. Likewise all degree statements concern generic and special \(P^3\), not arbitrary base restrictions.
