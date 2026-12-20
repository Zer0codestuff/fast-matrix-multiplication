# The mixed nonscalar kernel-top at h11,p_Z17 is entirely excluded at rank 69

Conditional exact rational ⟨6,2,8⟩ at hypothetical R69. This closes the whole bottom-span≥2 branch whose top is nonscalar on ker θ (F530). Together with F532–F534, the only h11,p_Z17 branch left has scalar kernel-top and bottom span at least three. No unconditional rank70.

In the genuine mixed branch of F530, after its already-excluded 2-plane case, the normalized extended maps have
    F(y) = [ φ(y) I + q(y) vv^T + c(v θ(y)^T+θ(y) v^T) ; θ(y)^T ],
where c≠0 and Θ modulo kv has dimension at least two. Put A=v^⊥ in the five tangent directions, dim4; let D' be the five-dimensional physical diagonal family spanned by the pivot and A. Put M=ker φ⊂Z, dim10, z0=y0 with φ(z0)=1 and θ(z0)=0, and let w∈P_Z lift the quotient vector e_*=(c v,1)∈P_Z/Z. For d∈A,
    F_d(z) = φ(z)(d,0) + θ(z)(d)e_*.
As F530 proves, every actual skew annihilator [B,u] has Bv proportional to v and u proportional to v (modulo kv its symmetry equation forces u to lie on two independent projected θ rays). Thus for all d∈A, W D_d w=0; Ww=0 as well.

For z∈M write each normalized diagonal product in the actual coordinate space as
    D_d z = m_d(z) + a_d(z) z0 + θ_z(d) w,
where m_d(z)∈M, a_d(z) is scalar and θ_z is the restriction of θ(z) to A. These θ_z span at least two directions: φ is independent at y0, and modulo v is exactly restriction to A. Put G(d)=[D_d w]∈K/Z. Comparing D_d D_e z and D_e D_d z modulo Z and then modulo the line of e_* gives
    a_e(z)d − a_d(z)e + θ_z(e)G(d) − θ_z(d)G(e) = 0.
Here the physical tangent d,e enter the embedded top A in W0. Project further off A. Each nonzero θ_z forces the resulting G-map to factor through that scalar row. Two independent θ_z therefore force this further projection of G to vanish. Denote by G_A:A→A its projection once the e_* component is ignored.

For each nonzero θ_z, take d,e in its kernel: the equality gives a_d(z)=0 on that 3-space by independence. Thus a(z)=κ_z θ_z. Taking e with θ_z(e)=1 then gives G_A(d)=−κ_z d on ker θ_z. Two independent θ_z have kernels with nonzero intersection and together spanning A, so their κ coincide and G_A=−κ I. Substituting back gives a(z)=κ θ_z for every z (including zero θ_z). Therefore the shifted lift w'=w+κ z0 has the following two properties:
    D' M ⊂ M + k w',
    [D' w'] ⊂ k e_* in K/Z.
Write D_d w'=m_d+b_d z0+c_d w' with m_d∈M. Commuting D_d and D_e on w' and projecting modulo Z and e_* now gives b_e d−b_d e=0, since the M terms and w' terms have no surviving top part. Thus all b_d=0. The eleven-space
    L_+ = M + k w' ⊂ K
is invariant under all five directions D'. It is canonical in this chart: the 7-or-higher-dimensional physical intersection J∩M has nonsingular product of dimension≥5+7−1=11 with D', so D'(J∩M)=L_+. All choices of the representative w' lead to this same subspace.

Use the block-partition proof of F520/F529, now on L_+ for a generic pivot. The algebra of all coordinate-diagonal stabilizers has a fixed generic partition (finitely many coordinate-projector rank tests on the canonical space), and the raw normalized directions that stabilize it include five left directions. Therefore each multiray block has left span two and all such blocks share one physical two-plane E_left; otherwise two independent raw normal constraints would occur. On every single-ray block the coordinate projection of L_+ still lies in L_+⊂K. Hence for all original projective residue groups outside E_left the entire residue annihilates the physical right space J∩M of dimension≥7. As in F520, one nonzero degree≤2 row then gives a fixed physical right 5-space on which all outside residues vanish (or all outside residues were zero already). Select 18 original output factors independent modulo this retained 6×5 output and quotient. The remaining exact tensor is 6×2×5 with generic active left span≤2, so F402 and F393 give rank≥2·(6−2)·5+15=55. Thus original R≥73, contradiction.

This proof works for arbitrary mixed Θ of span≥2 covered by the formula; it does not require the square ray to be non-isotropic or a special transposed condition. The first 2-plane case of F530 and the span-one cases F532 are separate. The remaining scalar kernel-top requires a different argument.
