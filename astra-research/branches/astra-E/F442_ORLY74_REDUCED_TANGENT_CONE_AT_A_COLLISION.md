# The reduced rank-74 Orly germ has a reducible tangent cone at a regular A-pair collision

Exact characteristic zero, fixed 2×6×8 multiplication tensor. This is a *local structural result*, not a rank-73 scheme. Take the exact regular F417 factor frame `2x6x8_m74_Q_F417-A-collision-1-0.txt.gz`, raw SHA c09115b462acc671561e500b72e31fd1f6c291df9f9ee211abd050968aad01e4. Its two A factors at slots 33,49 are the same nonzero vector. The full exact verifier checks all 9,216 coefficients plus three block checks.

## Exact quadratic normal map

After normalizing one nonzero A and C coordinate per term and rationally eliminating the B factors via an invertible (A,C)-dyad pivot, F426 proves tangent dimension 121 via a modular nonzero minor and exact lifts of all 121 basis vectors (1,115,136 replayed coefficients). The physical GL-orbit tangent has dimension 101. This can be made a formal smooth factor by choosing 101 one-parameter local GL-coordinate directions with independent tangent and an affine transverse slice in the normalized chart: the product action map into the ambient induces a formal coordinate change by the inverse-function theorem. The multiplication identity is invariant under that group. We may therefore study the 20-dimensional normal tangent space of this transverse slice.

F435 finds that its first two coordinates s₀,s₁ span precisely the two exact off-diagonal GL₂ basis flips of the common-A pair. The normalized A difference map of that pair has rank five on the quotient tangent; write independent linear components y₀,…,y₄. F434 solves the pivot correction for all 210 degree-two monomials with enough CRT reconstruction (up to 183 bits) and exactly verifies the selected pivot rows and the entire normal coefficient residual. Fourteen columns have nonzero exact normal residue. F436 checks that the rational rowspace of those residues is precisely the rowspace of the ten products s_i y_j. The exact quadratic ideal is

  (s₀,s₁)·(y₀,y₁,y₂,y₃,y₄).

Hence the algebraic tangent cone of the reduced transverse germ is contained in the union of the two incomparable linear spaces L_main={s=0} (dim18) and L_locked={y=0} (dim15). Their intersection is dim13. Higher initial equations may make either inclusion strict; these are dimensions of the quadratic carrier spaces only.

## Both carriers contain actual tangent vectors off their intersection

1. A nontrivial exact elementary pair flip keeps A33=A49 and changes B33→B33+t B49 and C49→C49−t C33, canceling in the sum of those two products. Its formal transverse tangent is nonzero in one of the s directions (F435 verifies this modulo the physical GL tangent), while y=0. Thus the reduced tangent cone has a point in L_locked\L_main.
2. The exact F411 carrier-1 multi-parameter rational chart contains F417 at a regular point and can genuinely split the A collision: F417 identifies the collision locus as an affine 4-space in its 7-dimensional A carrier (C can stay fixed), and the ratio at the collision is 1. Use its zero-based direction 2, keeping all other parameters at the F417 value. Direct rational evaluation gives rank2 for the matrix with rows (common A vector, derivative of A33−A49), so the normalized projective difference has nonzero first derivative. The regular pivot gives the exact B solution, so this is a genuine rational arc. In the formal transverse slice its tangent has y≠0; the quadratic equations force s=0. Thus the reduced tangent cone meets L_main\L_locked.

Any irreducible subset contained in the union of two closed linear spaces must be contained in one. The two actual tangent vectors prove that the *reduced* tangent cone is reducible; consequently the reduced local scheme is singular at this collision point. This does not identify all components, their dimensions, or the exact formal local ideal, and it does not lower ordinary tensor rank. F440 runs exact cubic lifts separately on both quadratic carriers.
