# F889. Primitive long heads on the width pencils either follow their own ruling or lie in a fixed two-space

Private structural continuation of F888. In the uniform width-eight exact-double-pole chart, for the two orientations let \(P_L(c)\subset W\), \(P_R(c)\subset W^*\) be the respective rank-three image planes along the actual simple residue quartic \(C\). Their moving-pencil parameters, when present, are as in F888. For each orientation:

* If the plane is constant, all primitive long width components in that orientation lie in one fixed three-space.
* For a moving pencil \(H\subset P(c)\subset T\), if any primitive long head has a nonzero component modulo H, the pencil parameter MUST be the appropriate physical ruling projection of C for that long leg (up to projectivity). Otherwise all those width components lie in the fixed two-space H.
* In the matching case, after identifying \(T/H\) with the appropriate two-dimensional physical input space, the induced map of each primitive long coefficient modulo H is a **scalar multiple of the identity**.

Moreover, if both primitive width spans have dimension at least four, both are exactly four-dimensional, are mutual annihilators in the physical width pairing, and their two moving planes follow their own different-degree rulings. This is a restriction on physical long factors, not on artificial independent width vectors for each pivot.

## 1. Literal primitive term images lie in the moving planes

The generic term-image sheaf contains each individual image of a primitive term wedge, regardless of scalar pole. Since the flat Quot is torsion-free in \(\epsilon\), the maps from those individual actual integral wedges into the ambient bundle land in the entire limiting image sheaf after reduction. At a generic rank-one point of D represented by \(u\otimes v\), the native cokernel along the short Koszul projection evaluates the physical long C coefficient at u (width-vector \(C_i^0(u)\)); on the swapped side the physical long B coefficient is evaluated at v. The independent exterior multiplier is nonzero generically on C for every primitive short head: the projection's coker quotient in the short wedge kills that vector only when the given head lies in the same fixed first-ruling vector space, which is avoided at generic u (and analogously at generic v). Therefore
\[
  C_i^0(u(c))\in P_L(c),\qquad v(c)B_i^0\in P_R(c)
\]
for every i at generic c. This statement can also be checked in coordinates \(u=e_0,v=e_0^*\): the one-dimensional coker exterior functional is the top wedge on the projected quotient by the row through the center, as in F875 §2. By density, linear-axis restrictions valid at generic c determine all physical components of the primitive factor.

## 2. Compare the pencil parameter with the physical ruler

Suppose \(H\subset P(c)\subset T\) is nonconstant in one orientation. All components of the primitive long factor belong to T, as its relevant physical ruling takes a dense set of values. Modulo H, the primitive coefficient evaluated on an affine chart is a vector depending linearly on the corresponding ruling coordinate \(g(c)\), and lies in the line \(\theta(c)\subset T/H\). If at least one such vector is not identically zero, its projective line establishes \(\theta\in k(g)\). Indeed that line is the projectivization of a fixed linear map of the two physical coordinates. It cannot be constant since \(\theta\) moves, so that fixed 2×2 map is invertible and \(\theta\) is a projective function of g of the SAME degree. This works also for an inseparable ruling. If no such map is nonzero, every coefficient lies in H.

In the matching case, identify \(T/H\) with the physical two-space using one invertible map. Any other primitive coefficient modulo H then sends every generic line \(g(c)\) to the same line (or zero), since it must lie in the same pencil. Such a linear map is scalar: a non-scalar map on a two-space cannot fix every projective line. This proves the claimed scalar form.

## 3. Compatibility of the two pencils and the maximal primitive span

At generic c the containing saturated rank-four kernels of the paired Quot are annihilators, hence so are their rank-three subplanes mutually orthogonal. If both subplanes move, their fixed two-spaces satisfy \(H_L\perp T_R\) and \(H_R\perp T_L\) by spanning the varying planes. Thus the pairing descends to the two quotient two-spaces. If its rank were one, generic orthogonality of their two variable lines would force one of them constant, since a product of two nonzero rational functions cannot vanish. If its rank is two the two pencil parameters are Möbius-corresponding and have equal degree. If its rank is zero the full width four-spaces are orthogonal.

Now assume both actual primitive width spans have dimension at least four. A constant three-plane is impossible, as is a nonmatching pencil confining the span to a two-space. Both match their own physical rulings, whose degrees on C are one and three. Their pairing must therefore have rank zero. Since each physical span is contained in its own T of dimension four, both spans equal their T, which in the 8-dimensional width pairing are exact mutual annihilators. This last assertion also follows directly from unweighted F875 overlaps after identifying the maximal spaces.

This does not show that both leading spans must be maximal or that the scalar two-dimensional channels cannot occur in a Laurent tape. It supplies explicit structure for trying either route without assuming the generic width-lattice split in the original deformation.
