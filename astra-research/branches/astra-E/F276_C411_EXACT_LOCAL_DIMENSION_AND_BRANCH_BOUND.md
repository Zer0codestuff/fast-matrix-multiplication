# Exact local dimension 286 for the c411 decomposition germ

This concerns the **ordered** 63-term exact decomposition scheme of the characteristic-zero matrix multiplication tensor ⟨3,3,9⟩, at the pinned c411 ZT witness. It is not a rank-62 algorithm or a general rank lower bound.

## Joint rational chart and smooth paired locus

The affine space of full ordered factor triples has dimension3969. Its tensor-equation derivative at c411 has rank3682 over Q (F193 exact lifted tangent), so the equation scheme tangent space T has dimension287. The c411 first-factor columns form 27 projective pairs and nine singletons. Write each original first factor as a fixed nonzero scale times its group representative. Requiring these original 27 first-factor pairs to stay proportional gives a local scheme that is the normalized grouped scheme times \((\mathbb G_m)^{27}\): take the usual nonzero pivot of each pair representative, recover the relative scaling in the other factor, then absorb it in the second factor. This is a regular coordinate identification where the pivots are nonzero.

F241 verifies that the **full first differential** of the 27 proportionality constraints has rank one on T; its single direction is λ=c263−c265 in the F193 tangent coordinates. Therefore the exact tangent dimensions of the paired scheme and normalized paired scheme are respectively286 and259.

F264 reconstructs and proves one joint rational ten-parameter family respecting those pairs. The ten initial derivatives are [63,73,74,91,96,105,127,161,177,182]: the first seven fix the A factors and the last three actually change shared A rays. All scalar denominators are1 at the origin. There are 967 touched tensor rows, all exactly zero after subtracting the target and clearing the applicable denominators over Q. The finite-field Padé/interpolation is only the way the candidate was found. The rational tensor identity does not depend on sampling.

Global physical isotropies, term rescalings and within-pair compensating GL₂ changes are actual transformations of any chart point here. Their joint derivative rank at c411 is276 (249 after normalization). F268 lifts the ten exact first derivatives to full factors and certifies a 286×286 minor nonzero mod65521, value −1, for the combined actual rational map. It also checks equality of all ten derivatives to the pinned source directions over Q. Thus the paired normalized and unnormalized schemes attain their tangent upper bounds 259 and286, respectively, and are smooth at c411.

## Full germ, uniqueness of the top-dimensional component

F239/F241 show that the full reduced tangent cone sits in H∪K, with H={λ=0} of dimension286 and K of dimension258 given by the 29 independent structural companion linear forms. With the smooth 286-dimensional paired locus above, the full reduced germ has local dimension exactly286. The actual pair-splitting rational curve from F253/F255 leaves H to first order, so the full reduced germ is singular.

For a stronger statement, select 3682 full tensor equations with independent differentials. Their vanishing defines a smooth 287-dimensional formal local ambient germ, whose completion R is a characteristic-zero power-series ring. The smooth paired germ is a smooth divisor in R, cut out by a local parameter s with ds proportional to λ. Since every remaining tensor equation vanishes on the paired locus, the full tensor ideal in R is sJ for an ideal J. Its reduced support is therefore the union of the paired divisor and V(J).

Consider an actual F253 split-curve derivative v, normalized so ds(v)=1. Its quadratic obstruction in coker(initial Jacobian) vanishes, because the exact curve supplies a second derivative. For a residual equation s f in the ambient germ, its quadratic part is ds·df; at v this is zero, so df(v)=0. Polarizing the residual quadratic part with v consequently gives the linear form df itself. The usual quotient of the tensor polar map by the image of the initial Jacobian computes exactly these forms: implicit second derivatives used to solve the selected equations differ only by a Jacobian-image vector.

F269 computes a 31×31 minor of this full projected polar map, nonzero mod65521 with value +1, using the exact rational arc derivative and the exact tangent basis. The rank lower is valid over Q because the selected-Jacobian pivot minor survives this prime. It follows that J contains 31 equations with independent linear terms. Hence every component of V(J) has local dimension at most256. The smooth paired divisor is the **unique** 286-dimensional component of the formal reduced germ, and every component that leaves it has dimension at most256. At least one such component exists by the actual split arc. This argument does not assert that all split components have the same dimension, or that the remaining branch is smooth.

## Artifacts

- Exact original tangent and paired linear constraints: F193 c411 and `F241-C411-EXACT-PAIR-SPLITTING-TANGENT-FUNCTION.json`.
- Joint chart: `F264-C411-GROUPED-EXACT-CHART-0123456789.json`, SHA256 `d73721d1ac77743b48568f587aa9254d5b7eda45b26a04ee5492a7342ff7f920`.
- Actual derivative rank: `F268-F264-C411-GROUPED-EXACT-CHART-0123456789-DERIVATIVE-CERTIFICATE.json`; exact base and rational cofactor differentiation followed by one surviving modular minor.
- Explicit nonpaired arcs: F253/F255, see `F255_C411_REDUCED_TANGENT_CONE_SINGULARITY.md`.
- Full quadratic companion lower rank31: `F269-C411-FULL-QUADRIC-COMPANION-RANK.json`.
- Separately F263 certifies that **all three regular rational curves** from F253 keep all three 63-column dyad maps independent at every rational t in their regular domains; selected exact minor degrees are170,219,156, and residual factors after removing original poles have no rational roots. This excludes every one-leg rank reduction on those three curves only.
