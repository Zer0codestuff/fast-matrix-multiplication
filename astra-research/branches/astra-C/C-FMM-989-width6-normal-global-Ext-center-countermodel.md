# C989 — normal global center/Ext data are still consistent with width-six equality

Internal negative control for the F747 extension; **not** a rank-18 algorithm, a full paired Quot smoothing, nor an actual family of term-image sheaves. The purpose is to falsify the proposed inference from the Ext/center geometry alone to the Cartier property of the special horizontal center scheme.

Work over an algebraically closed characteristic-zero coefficient field, over the formal DVR with parameter ε. On constant \(D=\mathbb P^1\times\mathbb P^1\), put \(x=X_1/X_0,\ y=Y_1/Y_0\) around the Borel corner. Let B be the relative bicubic divisor with equation
\[
  F=(x^3+\varepsilon)(y^3+\varepsilon)+\varepsilon^3,
\qquad
  g=x^3+\varepsilon+\varepsilon^2y^3 ,
\]
where both expressions are homogenized to bidegree (3,3). Thus \(B_0=\Gamma=(x^3 y^3=0)\), the two tripled boundary rulings. This is globally the allowed degree: on the quadric these forms lift to cubics in P³ using \(X_i Y_j\). Define the coherent sheaf
\[
 M=\operatorname{coker}\big(\mathcal O_B(-1,2)\xrightarrow{\varepsilon g}\mathcal O_B(2,5)\big).
\]

1. B is flat and normal. The special equation is nonzero, so ε is a nonzerodivisor; as a hypersurface B is S2. At the generic points of both special rulings \(\partial_\varepsilon F=x^3+y^3\) is nonzero, giving R1 vertically. The generic curve is smooth in the affine chart: the two spatial derivatives are \(3x^2(y^3+\varepsilon)\) and \(3y^2(x^3+\varepsilon)\); their simultaneous vanishing forces F nonzero by the displayed equation. At x=∞ (resp. y=∞) the equation reads \(y^3+\varepsilon=0\) (resp. \(x^3+\varepsilon=0\)) and the other derivative is nonzero; the double infinity is not on the curve. This covers the horizontal codimension-one points.
2. On the generic curve g is a nonzerodivisor, since its intersection is finite (see below); there are no vertical associated components because ε regular and B CM. Hence g is a nonzerodivisor globally. It follows directly that
\[
 M/\varepsilon M=\mathcal O_\Gamma(2,5),\qquad
 M[\varepsilon]=g\mathcal O_B(-1,2)/\varepsilon g\mathcal O_B(-1,2)
             \simeq \mathcal O_\Gamma(-1,2).
\]
These are exactly the left and right width-six Borel equality Ext interfaces (C983 and corresponding E update), including line twists and not merely numerical classes.
3. No generic common zeros lie at infinity: at x=∞, g forces y=∞; likewise at y=∞ it forces x=∞. The double infinity is excluded by F. Substitution of g into F on the finite chart gives \(\varepsilon^2(-y^6-\varepsilon y^3+\varepsilon)\). The horizontal saturation is the finite flat monic scheme
\[
   x^3+\varepsilon+\varepsilon^2y^3=0,\qquad
   y^6+\varepsilon y^3-\varepsilon=0 .
\]
It has free rank 18 over the DVR. Generic geometric points are all distinct: the quadratic in \(z=y^3\) has distinct nonzero roots, and their corresponding \(x^3=-\varepsilon-\varepsilon^2z\) are nonzero. The special scheme is at the unique Borel corner, with monomial ideal \((x^3,y^6)\) in \(k[[x,y]]/(x^3y^3)\).
4. This ideal is torus fixed and has colength 18 but is not Cartier on Γ. Its two monomials remain independent minimal generators (no nontrivial constant linear combination lies in \((x,y)(x^3,y^6)\)). So normality of total B, even with correct global bicubic degrees, flatness, the exact twisted quotients, and the geometric center specialization of the required length, does not repair the Cartier inference. A UFD condition at the singular point would be stronger than normality and is not supplied by the known term geometry.

E independently found a related normal **local** counterexample F752 using \(F=x^3y^3+\varepsilon(x^3+y^3)+2\varepsilon^2,\ g=\varepsilon+x^6\). The present construction makes both equations global ambient cubic restrictions and exactly realizes both line twists. Neither model encodes the inclusion of each of the 18 term-image modules, their dual coupling, or the prescribed special Koszul map, so those additional tensor-specific structures remain possible sources of an obstruction.

## All-characteristic perturbation

The same countermodel is available over any algebraically closed coefficient field if smooth generic data are obtained by high-order perturbation instead of the displayed derivatives. Add \(\varepsilon^K F_1,\varepsilon^K G_1\) to F,g with K≥4 and independent generic bicubics \(F_1,G_1\). Their coefficients can be chosen in the coefficient field: after substitution an open nonvanishing condition over k((ε)) gives a nonzero coefficient polynomial over infinite k. Thus the generic pair can be chosen a smooth curve and transverse 18-point intersection by the very ample bicubic system. The first derivative along the two special generic rulings is unchanged, so normality still follows. In the corner chart, subtract \((y^3+\varepsilon)g\) from F and divide by \(\varepsilon^2\); the result reduces to \(-y^6\), while g reduces to \(x^3\). These two reductions form a local regular sequence. Their lift is finite flat of length 18 on this chart near the corner (complete local intersection with ε regular, finite over the complete DVR since the special fiber is Artin, free length 18). Thus all 18 generic intersections specialize there and the same torus-fixed monomial limit obtains. The base-change Ext modules are unaffected since only the initial Γ and nonzerodivisor property of g are used.
