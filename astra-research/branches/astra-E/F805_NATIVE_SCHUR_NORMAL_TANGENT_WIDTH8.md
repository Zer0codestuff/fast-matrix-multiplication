# F805. Normal tangent coordinates of the native width Schur shift

Private explicit complement to F804, not a rank lower bound. Let T be full \(\langle2,2,t\rangle\) with short space A of dimension four, widths W. The native first variation on its projection rank-one quadric is the surjective linear map
\[
  \Theta:\ (\operatorname{Mat}_2\otimes\operatorname{Mat}_2)\otimes\operatorname{End} W
       \longrightarrow H^0(D,O(2,2))\otimes\operatorname{End}W.
\]
It is the complete normal tangent datum modulo long-leg left/right changes of basis. This makes low-degree physical restrictions on \(B_1\) exact, but a dimension count at just one fixed Quot point cannot prove nonsaturation.

## 1. Explicit variation

Use coordinates where the rank-one center is \(\alpha=u\otimes v\), and first check \(u=v=e_0\). The special projected map at \(\alpha=E_{11}\) has kernel in its first physical input channel, with projected wedge direction \(e_1\otimes e_0\); the coker is the first physical output channel with wedge of \(e_1\otimes e_0\) and \(e_1\otimes e_1\). Thus the first variation pairs the arbitrary tensor perturbation in those input/output channel contractions with its first-factor component in \(e_1\otimes e_1\). In arbitrary coordinates this is contraction on the two physical matrix-dual legs with \(u\otimes u^\perp\) and \(v\otimes v^\perp\) respectively, up to the fixed determinant signs. The angle covectors \(u^\perp,v^\perp\) depend linearly on u,v. Each is the usual map
\[
  E\in\operatorname{Mat}_2 \longmapsto
      \det(u,Eu)=E_{10}u_0^2+(E_{11}-E_{00})u_0u_1-E_{01}u_1^2 .
\]
This linear map onto binary quadratics has kernel precisely the scalar line, including in characteristic two. Tensor the two maps independently and keep the width channels. This proves surjectivity of \(\Theta\) and identifies its kernel as \((\operatorname{Mat}_2\otimes k I+k I\otimes\operatorname{Mat}_2)\otimes\operatorname{End}W\), dimension \(7t^2\).

Changing only the basis of either physical long leg contributes one of the two indicated terms: its arbitrary infinitesimal endomorphism is in \(\operatorname{Mat}_2\otimes\operatorname{End}W\). Their intersection is the common width-basis endomorphism. Hence no additional tangent-kernel directions are hidden. The computation agrees with F804's line-bundle interpretation as the first variation from \(L\otimes N_D^{-1}\) to L on D. It is not a description of higher jet coefficients.

## 2. Scope warning for a putative tangent cone argument

At the fixed pure width-eight chart after F801, there are four left-active widths, four right-active, two full high widths on each side, one major and one punctured high on each side. F804's first-derivative constraints on this particular fixed chart give at least \(16\cdot9\) scalars killed by the zero cross block, \(6\cdot9\) by major-row restrictions on the two orientations, and \(4\cdot3\) by two full-high inputs into the punctured high on each side restricting to the respective ruling. Thus the normal first variations in this fixed chart have dimension at most \(576-210=366\), before the optional uniform-graph major-shift equality. The arithmetic is characteristic independent.

This is *not* an upper bound on the tangent cone to the secant variety at the tensor. An arbitrary arc may have a moving unsplit paired special Quot point. Torus fixation of the Quot data can change the leading physical direction; one cannot keep the same \(B_1\) while applying it. Even among split charts the associated four-space and its two labelled covectors move under the width stabilizer. Counting only the linear subspace above, ignoring the Quot variation, loses the dimension of that union. A useful next test would compare moduli dimension of actual paired Quot profiles against the dimension of their coordinate-free preserving Higgs fields, not just against the fixed-chart estimate.
