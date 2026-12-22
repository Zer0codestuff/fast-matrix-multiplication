# C1148. The quaternion-head octonion threshold error is an explicit 32-dimensional quadric section

At the t=4/P=2m boundary, write the corrected order residue of C1146 as (ab, w a+z bar(b)+F(a,b)), a,b,z,w∈H. Modulo the three natural triangular shears of C1146, the real space of bilinear errors F has dimension 32. After complexifying, it is canonically realized as a 2×2 matrix-valued section of O(1,3) on the Segre quadric of rank-one a∈M₂(C). Its zero locus has a direct 17-term exclusion test via the actual six-term cuts. This does not claim that every nonzero section is impossible.

## 1. The error quotient

Complexify H to M₂(C); quaternion bar becomes the linear adjugate. For a=u vᵀ nonzero rank one, the quotient and socle diagonal operators of the residue slice are L_a (left multiplication) and R_a (right multiplication). Their kernel and cokernel respectively are

    K_v = {b : vᵀ b=0} = ker(vᵀ) ⊗ (C²)*,
    Q_v = M₂(C) / {w:vᵀ spans each row of w}
        = C² ⊗ ((C²)*/span(vᵀ)).

Both have dimension two. Define G_F(u,v) as b↦F(u vᵀ,b) from K_v to Q_v. Choose a fixed alternating J in dimension two, and write b=(Jv)wᵀ. The cokernel evaluation is output matrix times Jv. Thus the literal polynomial is

    G_F(u,v) w = F(u vᵀ,(Jv)wᵀ) Jv,

homogeneous of degree 1 in u and 3 in v. This is simply the tensor of the two Hom input coordinates, two output coordinates and four v-monomials times two u-monomials. The map from the original 64 coefficients F to these 32 coefficients is surjective: for each independent (output row, input free row w, u-coordinate), its eight raw coefficients multiply exactly the products of three v-linear factors, with the two J changes invertible. Their span is the four cubics in two variables, independently in each free index. This proves kernel dimension 32. Changes of frame give the usual identification of the K_v and Q_v bundles; on P¹_u×P¹_v one obtains four copies of O(1,3), not a 32-dimensional space of constants.

The two natural shear spaces F(a,b)=φ_B(b)a and F(a,b)=φ_C(ab), each of dimension 16, lie in the kernel: the first has row span vᵀ and the second is zero on K_v. They intersect trivially, even before base change. Indeed if φ_C(ab)=φ_B(b)a for all a,b, setting a=1 and b=1 gives φ_B=φ_C and φ_C(x)=φ_C(1)x; therefore φ_C(1)(ab−ba)=0 for all a,b. The commutator of two standard orthogonal quaternion imaginary units is invertible, so φ_C=φ_B=0. Thus these two shear spaces already give the entire kernel. The other input shear φ_A(a)bar(b) is in this kernel since adj(b) annihilates the image ker(vᵀ) of a nonzero b∈K_v, so also has rows in vᵀ. The same dimension proof holds after ordered-residue-field extension and complexification to its sqrt(−1) extension. In particular G_F=0 exactly describes the removable error from C1146; this is stronger than merely finding one necessary tangent-space condition.

## 2. A rank-pole test on actual index cuts

Consider any four input term labels of a hypothetical exact rank≤17 residue tape whose first-mode restrictions span the four-dimensional radical; choose such a set by conciseness. Their joint annihilator is a graph over the full four-dimensional quaternion quotient. Kill those four terms. Choose any two further survivors and any real two-plane in the resulting joint annihilator (it is at least two-dimensional and still lies in the graph). In quotient coordinates this gives a positive-definite quaternion norm pencil, with two distinct conjugate complex isotropic points a after complexification. Along the graph the extra socle lift in the short input adds z bar(b) to the off-diagonal map. This contributes zero to G_F for the same adjugate reason: bar(b) annihilates ker(vᵀ). Hence at each isotropic point the corrected whole 8×8 slice has rank

    rank L_a + rank R_a + rank G_F(u,v) = 4 + rank G_F(u,v).

Indeed the only extra rank of a block triangular map on top of its two diagonal ranks is the rank of the off-diagonal map from kernel of the first diagonal block to cokernel of the other. If G_F vanished there, the exact real two-pencil with at most eleven surviving products would have a nonreal slice of rank four. But the diagonal representation bound in C1146 gives rank at least 16−11=5 at that nonreal slice. Thus **G_F is nonzero at both complex points of every such actual pair-cut pencil**.

The possible base locus of four sections of O(1,3) need not be nonempty for arbitrary F. Even when it is, the present argument does not force any actual two-term cut to pass through it. This is the precise extra finite constraint available here, not a proof of threshold or border exclusion.
