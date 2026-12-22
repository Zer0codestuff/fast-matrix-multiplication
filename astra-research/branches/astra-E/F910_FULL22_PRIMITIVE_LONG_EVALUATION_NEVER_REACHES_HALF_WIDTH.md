# F910. A saturated full 22 arc never reaches half-width with primitive long evaluations

Private characteristic-free restriction on **every** saturated full (langle2,2,tangle) arc, of arbitrary pole depth. Write (t=2s), necessarily even by F747, and let (C_i^0:U	o W) and (B_i^0:V^*	o W^*) be its actual primitive residue long linear maps. Then
[
  operatorname{grank}operatorname{span}_i C_i^0(u)le s-1,
 qquad
  operatorname{grank}operatorname{span}_i B_i^0(
u)le s-1.   	ag{1}
]
Here rank is evaluated at the generic physical ruler in each case, not the span across different ruler values. This does not assume the primitive residues are distinct, any bound on scalar poles, or a torus limit preserving the given arc.

## 1. Literal primitive term images on the reduced quadric

Use the genuine left flat Quot in F747. Its normalized kernel (Ssubset O_D^t) has rank s on (D=P(U)	imes P(V^*)). The image of each primitive rank-one summand wedge lies in the flat kernel on the total space, irrespective of its scalar Laurent pole: it lies there on the generic fiber, and the target quotient is free of uniformizer torsion. This remains true after reduction. At a quadric point (uotimes
u), the native coker along that term sends the physical C factor to (C_i^0(u)) times its short exterior functional. As in F875 §2/F889 §1, that functional is nonzero whenever (A_i^0
otin kuotimes V^*): on the 3-dimensional projected short quotient, the output coker functional is the top wedge on the quotient by the projected row (kuotimes V^*). Its multiplication against the short head wedge is nonzero precisely off that row. Thus along any curve whose u-projection is dominant, every (C_i^0(u)) is in the image of the ACTUAL normalized (S) over its generic point (a nonzero (A_i^0) lies in at most one such physical row). No reflexive hull or saturation is substituted in this assertion. The other orientation swaps the two rulers.

## 2. Equality would collapse one determinant degree

If the generic span is s, its saturation on (P(U)) defines a rank-s subbundle (Psubset O_{P(U)}^t) with locally free quotient. The saturation (S^{sat}) in the ambient (O_D^t) is exactly its pullback along the u-ruling: they have the same generic plane, and the pulled back bundle already has torsion-free quotient. By §1, at every nonvertical divisorial DVR the actual image of S has residue rank s, so Nakayama gives (S=S^{sat}) at that DVR. Consequently the entire divisorial quotient (S^{sat}/S) is supported on fibers of the u-ruling; any residual punctual defects do not affect (c_1). Both the determinant of (O_D^t/S^{sat}) and this torsion divisor are pulled back from the same ruler. It follows that one component of (c_1(O_D^t/S)) is zero, contradicting F747 §§4–5 ((a,bge3) for the actual paired quotients). Therefore the generic span is at most (s-1). The swapped copy is identical. In particular knowing just that (S^{sat}) may move is no escape: full primitive evaluation would force it to move along only one ruler, with no horizontal divisor index.

## 3. Quantitative dimension and dispersion at (P=2m)

An elementary bound strengthens F909 (1). For a complete-width subspace (D_0subset k^2otimes W) with generic evaluation defect (d), its annihilator contains (xotimes K_x) with (dim K_x=d) for every generic (x). For any independent (x_0,x_1), (K_{x_0}cap K_{x_1}=0), since a common covector would annihilate every width component. Choose a third generic (x_2) in neither ray. The subspace (x_2otimes K_{x_2}) intersects ((x_0otimes K_{x_0})+(x_1otimes K_{x_1})) trivially: expanding its first factor in the basis requires its second factor in both (K_{x_0}) and (K_{x_1}). Thus
[
                       operatorname{codim}D_0ge3d .
]
Combining (1) with this inequality, for a primitive width support of dimension (b), the complete physical long span has dimension at most
[
                   2b-3max(0,b-s+1).
]
Its maximum is (t-2), achieved only if (b=s-1); at (b=s) it is (t-3), at (bge s+1) at most (t-4).

At the exact double pole use G and j of F908. Its rank requirement (t-jledim D_{B,G},dim D_{C,G}) gives (jge2). If (j=2), both b and c must equal (s-1), and both coalesced physical spans are their entire product spaces. This contradicts F905. Thus **every quadratic repair leaves at least three mismatched maximum-pole labels outside every one projective residue ray**, in all characteristics and all possible widths. The asymmetric 5-by-3 width-eight boundary from F909 is impossible.

If (j=3), both b,c lie in ({s-1,s}) and at least one equals s (otherwise both physical G spans have codimension at most one and thus both give full evaluations, contradicting F905, since their complete width spaces then have dimension (s-1)). Each dimension-s side has generic rank exactly (s-1), complete physical codimension three, and the coalesced G coefficients already span that entire physical subspace. This last profile is not yet excluded.

No numeric border rank beyond F747 is claimed. The unrestricted-pole assertion here is (1); the final three-mismatch restriction is only at (P=2m).
