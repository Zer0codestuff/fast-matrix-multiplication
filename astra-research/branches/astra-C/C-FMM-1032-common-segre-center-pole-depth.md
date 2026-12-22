# C1032. A Borel common-center width-eight arc needs more than the first triple jet

Private necessary condition for border arcs, all characteristics. Let a length-r Laurent rank-one family tend to full \(\langle2,2,t\rangle\). Suppose the projective head lists in each of the three legs each specialize to a single common ray \(a_0,b_0,c_0\), with \(a_0\) a rank-one 2×2 short factor. Normalize the three primitive factors of each term to have fixed base-coordinate 1, and put the scalar poles in a separate coefficient. Let \(h_A,h_B,h_C\ge1\) be the respective minimum orders of the images of these factors in the quotients by the three common rays. If all scalar pole orders are \(\le h_A+h_B+h_C\), then
\[
                            r\ge 4t-4 .
\]
Thus a width-eight common-center arc of length 24 or 25 must have maximum pole order **strictly greater** than the sum of the three common first-jet orders (in particular at least 4). The strict form is invariant under reparametrization. It is not a full border-rank bound: deeper poles are allowed.

## 1. Orthogonality of the only usable first derivatives

Let \(p=h_A+h_B+h_C\), and let I be the indexed terms of scalar pole order exactly p; choose their nonzero leading scalar weights \(\mu_i\). All others have zero contribution to the simultaneous triple quotient of the limiting tensor. For \(i\in I\), let \(a_i',b_i',c_i'\) be the three quotient coefficients at respective orders \(h_A,h_B,h_C\), permitted to be zero. The triple quotient is exactly
\[
                 \overline T=\sum_{i\in I}\mu_i\,a_i'\otimes b_i'\otimes c_i'.
\]
Now leave the short leg evaluated at the base functional (on which every normalized short factor is identically 1), and quotient the two long legs only. The coefficient of \(\epsilon^{-h_A}\) must vanish by regularity of the limiting tensor. Precisely I can contribute at this order, and its coefficient is
\[
               \sum_{i\in I}\mu_i\, b_i'\otimes c_i'=0.
\]
Thus the row spaces of the two first-jet coefficient arrays on I are orthogonal for the nondegenerate diagonal form with weights \(\mu_i\). Their dimensions sum to at most \(|I|\). They respectively bound the B and C flattening ranks of the actual triple quotient from above, so
\[
                    \operatorname{rank}_B(\overline T)+
                    \operatorname{rank}_C(\overline T)\le |I|\le r .
\]
No assumptions about individual higher jets, term signs, separability of center directions, or lack of cancellation are used.

## 2. The physical triple quotient still has two large ranks

Normalize the rank-one short ray to delete the \(a_{11}\) coordinate, so dual short matrices A are restricted to \(A_{11}=0\). Before restricting the dual B leg, consider which matrices B have \(AB\) lying in the prescribed output line \(kc_0\) for every such A. If \(\operatorname{rank} B=2\), the map \(A\mapsto AB\) is injective, so these images span dimension three. If B has rank one, write \(B=v\varphi\). The image of v under the 3-dimensional space of allowed A has dimension two except for \(v\) in the single line \(ke_1\) (where the image is \(ke_2\)). To have \(AB\) all in \(kc_0\) in the exceptional case requires \(e_2\varphi\in kc_0\); these B form a space of dimension at most one. After restricting B to the annihilator of its removed ray, of dimension \(2t-1\), this remains a kernel of dimension at most one. The B flattening therefore has rank at least \(2t-2\). The C side is the same transpose argument using the other long ray. Their sum proves the lower.

Why the hypothesis matters: in a compactification that includes the full finite scheme of projective Segre term centers, a Borel-fixed special center scheme has support in the unique fixed point of the left/right/width Borels on this Segre product. Thus this condition is available for that choice of arc, but it does not fix a relative pole bound. In particular it says nothing against the curvilinear formal countermodel C1021, whose local ideal data do not determine the individual term coefficient poles.
