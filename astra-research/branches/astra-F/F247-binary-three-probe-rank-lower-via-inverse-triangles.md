# F247 — Inverse-triangle obstruction for three binary output probes of matrix multiplication

**Theorem.** Over F2 let E=F8. Consider the three-output bilinear task (E^m×E^m→E) given by (\sum_j x_j y_j), with all operations charged over F2. Equivalently, take the three independent probe matrices of the E-multiplication action inside a 3×m by m×3 product over F2. Then
    (R_m ≥ lceil 63m/11ceil).
The naive weighted projective-slice count gives only (lceil21m/4ceil), so this is a stronger **linear** bound. It pins down (R_m=6m) for m=1,2,3 via the explicit 6-product per-lane upper (schoolbook auxiliary polynomial coefficients using pair products). For m≥4 it does not determine the rank. It applies to the specified three-output probes, not the full matrix multiplication tensor or any cryptographic objective. No priority claim, no publication.

## Input and projective-slice normalization

Use the nondegenerate trace pairing Tr(xy) to choose one input basis dual to the other. The slice at coefficient u∈E then becomes the E-linear action (M_u) of repeatedly multiplying by u on E^m, viewed over F2. Hence (M_1=I_N) for N=3m, and (M_u^{-1}=M_{1/u}) for u≠0. The coefficient functional of each term in any binary rank formula is (u↦\operatorname{Tr}(a u)) for a unique nonzero a∈E. Group the terms by a, with size r_a and total r. The active set S(u) for u≠0 consists of the groups with (operatorname{Tr}(a u)=1). Each rank-one term belongs to exactly four such active sets. It follows already that (sum_{u\ne0} |S(u)|=4r) and each slice has rank N, giving (4r≥7N).

## Defect projectors

Write (M_u=L_u R_u) using only its active terms, scaled by the decoder values 1. The square matrix
    (P_u=R_u M_u^{-1} L_u)
on the active slot space is an idempotent of rank N, since (M_u) is invertible. Therefore (Delta_u=I-P_u) has rank (s_u=|S(u)|-N). For any active group a, take the principal block on its r_a slots:
    (R_a M_u^{-1} L_a=I_{r_a}-(Delta_u)_{aa},quad
      operatorname{rank}((Delta_u)_{aa})≤s_u.)
The compression is valid even with arbitrary dependence among the complete banks and does not assume the decoder groups form their own decompositions.

## Odd inverse relations

Use (E=F2[z]/(z^3+z+1)), represented by bit labels 1,…,7 in basis (1,z,z²). The trace-1 set is ({1,3,5,7}) and its inverse labels are respectively ({1,6,2,4}). In particular the subset (J={3,5,7}) has three elements and
    (sum_{v∈J} v^{-1}=0).
For a fixed decoder a put (J_a=a^{-1}J). Every element is an active u for group a, and the sum of their inverses is still zero. Therefore summing the compressed projector identities over (u∈J_a) gives
    (I_{r_a}=sum_{u∈J_a} (Delta_u)_{aa})
(the factor 3 is the unit 1 in F2 and the sum of the (M_u^{-1}) is zero by linearity). Consequently (r_a≤sum_{u∈J_a}s_u). As a ranges over all seven labels, each u belongs to exactly three triangles J_a: it is equivalent to (a u∈J). Thus
    (r = sum_a r_a ≤ 3sum_u s_u = 3(4r-7N)),
which is (11r≥21N=63m). The direction of each bound uses only rank subadditivity and support, not symmetric/Hermitian assumptions. The argument works if some groups are empty.

## Upper for the three exact small m and interpretation as probes

For multiplication of two polynomials (x_0+x_1z+x_2z^2) and (y_0+y_1z+y_2z^2), use the three diagonal products (p_i=x_i y_i) and the three pair products (p_{ij}=(x_i+x_j)(y_i+y_j)). Their off-diagonal sums are (p_{ij}-p_i-p_j) and the polynomial product is recovered; reduce it mod (z^3+z+1). Applying this independently gives 6m. The lower ceiling equals 6m for m=1,2,3, and becomes 23 vs 24 at m=4. As probes of XY, choose coefficient matrices for three independent E multiplication actions via the same trace-dual basis; their slices are the diagonal repetition of these three matrices, one per inner lane.

Identity evidence: `f247-replay/check_f247.py` enumerates the seven field labels, verifies all seven inverse triangles and their incidence multiplicities, builds the explicit 6m tape, then forms and checks the defect blocks and odd identities on exact sample tapes. General proof is above, not inferred from the samples.
