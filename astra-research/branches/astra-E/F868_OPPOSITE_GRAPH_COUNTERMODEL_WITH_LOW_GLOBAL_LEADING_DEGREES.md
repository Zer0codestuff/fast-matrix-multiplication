# F868. Opposite local countermodel with leading numerator of bidegree (1,1)

Private exact negative control, stronger than F867 against a possible global-degree shortcut. It meets the F845 projected monomial Hilbert condition, has a determinant divisor f of global bidegree (4,4) on the Segre, and a nonuniform **leading** numerator ℓ=−xy (so its class also has permitted bidegree (4,4)). Still no construction of the global paired term-image sheaves or their actual full-M8 tensor map. Higher-order global transition conditions are not checked.

Over characteristic zero put

    f=x⁴y⁴+ε⁸(x⁴+y⁴),      g=f₀=x⁴y⁴,
    A_L=[[ε(x⁴+ε⁸)y³,−ε⁹],[x⁴,y]],
    A_R=[[ε(x⁴+ε⁸),−ε⁹x³],[x,y⁴]],
    D=adj(A_R)^T · (E21 + ε y² E11) · adj(A_L).

The two matrices have determinant ε f, the exact same primitive syzygies as F867, and the same separated projected special images. The two graph lattices of ε D/f again have projections K_L=im(A_L)+f S e₁ and K_R=im(A_R)+f S e₁: containment by adjugates, equality by height-one determinant and reflexivity, as checked below. Their special points are the opposite length-four jets on distinct high labels. Now D00 reduces to −xy, all other entries vanish modulo ε. Thus the leading coefficient shares BOTH rulings with g but has clean global bidegree. Both f and the leading numerator can literally be homogenized with bidegree (4,4).

Over the horizontal B=(S/f)[1/ε], (x⁴+ε⁸)(y⁴+ε⁸)=ε¹⁶, so both factors are units. Write adj(A_L) as the product of column (1,H_L)^T and row (y,ε⁹), with H_L=(x⁴+ε⁸)y³/ε⁸; adj(A_R)^T factors as column (-x,ε(x⁴+ε⁸))^T and row (H_R,1), H_R=x³(y⁴+ε⁸)/ε⁸. These row and column vectors have unit components. Consequently D modulo f has rank-one coefficient

    F=1+ε y² H_R = 1+ ε^(−7) x³ y²(y⁴+ε⁸).

The vanishing of this scalar is equivalent, on f=0 with ε inverted, to

    x=ε y⁶,       H=y²⁴+ε⁸ y²⁰+ε⁴=0.

Indeed multiply x³ y²(y⁴+ε⁸)+ε⁷=0 by x and substitute the f-relation to obtain the first equation. Then y is a unit on this finite horizontal subset, and f gives H after dividing the nonzero y⁴ and ε⁴. Conversely x=ε y⁶, H=0 gives the original scalar equation directly after multiplying H by ε³; it also gives f=0. Thus F does not vanish identically on any height-one f component. This checks the needed Smith equality of the graph projections: at f height one, D has one local unit after rank-one reduction mod f, so graph has one full elementary pole whose determinant is f (all other minors satisfy the f divisibilities by the adjugate product). Otherwise there is no denominator.

There are exactly 24 simple projected horizontal points (in characteristic zero the derivative of H has no common root with H by ε valuations). The relative center module follows exactly as F867: the horizontal cokernel of fS²+D S² is free on the curve plus B/(F), giving the stated distinct point singularities and paired rank-two local presentation after taking z=ρ scalar in εS. The projected Hilbert closure is the exact ε-torsion-free family

    (x−ε y⁶, y²⁴+ε⁸ y²⁰+ε⁴),

with special monomial ideal (x,y²⁴). With z=ρ∈εS, the full special centers are Borel fixed on the y-ruling. Curiously this center limit does NOT contain the x-axis length-four high defect; requiring containment of both defect subschemes in the center limiting scheme would be false as a purely local inference. This model also evades the uniform F845/F866 estimate, as expected.

The construction does not say that the arbitrary higher-order graph numerators glue with the native tensor's exact residual maps on the full physical quadric. The point is narrower: imposing only the correct pure opposite reductions, actual generic local center types, the stronger projected-Hilb fixation, and the two leading bidegree bounds is still insufficient. A successful exclusion needs actual globally linked coefficients or secant structure.
