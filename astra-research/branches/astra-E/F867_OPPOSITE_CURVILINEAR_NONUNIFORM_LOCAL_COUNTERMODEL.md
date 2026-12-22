# F867. Opposite pure curvilinear jets also survive the proper projected-center data locally

Private exact NEGATIVE control, not a width-eight border upper. Extends C1021's same-axis countermodel to genuinely opposite axes under F845's **monomial projected Hilbert scheme** requirement. The countermodel has the right 24 reduced generic centers and the right local term singularity types, but does NOT construct global direct-term sheaves or their actual full-M8 factor map.

Work in equal characteristic zero S=k[[x,y,ε]]. Set g=x⁴y⁴ and

    f=x⁴y⁴+ε(x⁴+y⁴),       P=y⁶−ε,
    A_L=[[ε(x⁴+ε)y³,−ε²],[x⁴,y]],
    A_R=[[ε(x⁴+ε),−ε²x³],[x,y⁴]].

Both 2×2 determinants are ε f. Define the two projected lattices

    K_L=im(A_L)+f S e₁,       K_R=im(A_R)+f S e₁.

For each there is a literal minimal three-generator presentation with relation (ε,−v,u) up to a common sign, where (u,v) is (x⁴,y) left or (x,y⁴) right: the two columns satisfy v·col₁−u·col₂=ε f e₁. Over the fraction field the relation line is unique; its coefficients generate the unit ideal at every codimension-one prime, hence it generates all relations over the factorial normal S (intersection of DVR tests). The lattices are torsion-free inside S², pd≤1, and free off the closed point since the three relation coefficients there generate a unit. Thus reflexive. Their determinant gcd of 2×2 minors is f (the coefficient gcd of ε,u,v is 1). The projected special inclusion is injective because its relation reduces to the exact syzygy of (u,v), with no relation on g e₁. They reduce exactly to the SEPARATED lattices

    (g) ⊕ (x⁴,y)      and      (g) ⊕ (x,y⁴),

including the true opposite curvilinear defects and no punctual defect on the major.

## 1. Mutually orthogonal saturated graphs have exactly those projections

Let E21=e₂e₁^T. Define the numerator

    D=adj(A_R)^T · (P E21) · adj(A_L)
     = P · (-x, ε(x⁴+ε))^T · (y, ε²).

It has rank one exactly. Set C=ε D/f and let M=graph(C)∩S⁴, N=graph(−C^T)∩S⁴. They are saturated torsion-free reflexive lattices and mutual annihilators (intersection with a fixed fraction-field subspace is the intersection of its restrictions at height one). By adjugate equations the integral domain of C contains K_L, and the integral domain of C^T contains K_R. At every height-one factor of f the (1,1) D entry =−xyP is a unit: f is coprime to ε,x,y,P (for P use the substitution ε=y⁶, yielding y⁴((1+y²)x⁴+y⁶), nonzero). The normal Smith has exactly one nonzero negative exponent, −val(f), there. Thus the respective graph projection determinant is f and the containment is equality at height one, then equality globally by reflexivity. Since f has no ε factor, the opposite graph coordinates of M and N are multiples of ε: the divisibilities defining the integral graph pull back to D/f before multiplication by ε. The reductions thus have the stated pure active positions, with opposite axes. This is genuinely nonuniform: its initial major numerator −xy·y⁶ shares a component with g.

## 2. Exactly 24 horizontal reduced local center singularities

After inverting ε, the graph quotient of S⁴ by M is identified (multiply by f in the rational projected quotient) with f S²+D S². Modulo f in this horizontal ring, ε is a unit and (x⁴+ε)(y⁴+ε)=ε², so the second entry of (-x,ε(x⁴+ε)) is a unit, and the second entry of (y,ε²) is a unit as well. Hence the inclusion has cokernel

    (S/f) ⊕ S/(f,P),

over the horizontal ring. The finite defect is exactly S/(f,P). For ε≠0 the centers solve y⁶=ε and x⁴=−ε/(1+y²), so there are 24 distinct reduced points after scalar extension, with x,y nonzero. Near each center the coefficient-ring quotient is a free line plus the local maximal ideal (f,P) in a regular two-dimensional local ring. Passing to the original local R=S[[z]], choose any z-action z=ρ(x,y,ε) scalar with ρ∈εS, put the actual lattices as inverse images of M,N modulo z−ρ, and take native matrix (z−ρ)I on these remaining slots. Paired equality follows by height-one lattice comparison and reflexivity, since the rank-two subspaces are exact annihilators along z−ρ. At each generic center the original term-sheaf local presentation is free summands plus coker of the single column (z−ρ,f,P)^T (the Koszul presentation of the ideal on the z−ρ surface); hence the singularity is of the exact one-term center type, not just an assigned length.

For the projected Hilbert limit the ε-saturation of (f,P) is the flat length-24 family

    (y⁶−ε, (1+y²)x⁴+y⁶).

Indeed substitute ε=y⁶, factor f=y⁴((1+y²)x⁴+y⁶), and saturate by y. The resulting quotient has ε regular (the displayed finite monic orders 4 and 6 give rank 24), so no further saturation. The special projection ideal is (x⁴,y⁶), torus-fixed monomial as required by F845. The full special scheme has z=0 and this ideal on D; it is Borel fixed at the rank-one corner (the boundary-ruling local action preserves the two coordinate-power ideals on D).

If desired, arbitrarily high ε perturbations of f of the form ε^H xy F, and arbitrary ε^H perturbations of P, preserve both pure ideals (adjust the A_L,A_R coefficients by the memberships in (x⁴,y) and (x,y⁴)) and the same special center ideal. More explicitly P eliminates ε as y⁶ times a unit; dividing the perturbed f by y⁴ gives the same special x⁴ equation and finite flat rank. At the 24 distinct generic points the local Jacobians of (f,P) are invertible. Polynomial interpolation of F and of the perturbation of P at those points gives independent infinitesimal motion in x,y over the fraction field (xy is a unit there). Taking H large clears all denominators, and interpolation of ρ independently varies z. Thus the displayed symmetric points are not an essential general-position defect of this formal architecture; any prescribed finite dense-open requirements on distinct generic centers can be met by such wiggles. None of this supplies the global sum of 24 actual short-center term sheaves with the native tensor's exact factorization.
