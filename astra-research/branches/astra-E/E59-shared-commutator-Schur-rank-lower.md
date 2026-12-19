# The universal 36-term odd edge–defect packet has rank at least 35 over Q

E36's eight independent rank-one slices in each of the three modes give 24 simultaneous substitutions. Their corrections all vanish on its specified common projector. The resulting 7×7×7 fixed tensor R is the cyclic sum of the following four triples in (v,V,s,l,L,t,n):
    (l,s,t), (v−L,n,s), (L,−v+V+s,v−V+n), (V−l,v−V+t,−v+V+s).
The local proof below shows R_Q(R)≥11, hence the original packet has 35≤R_Q≤36. This is a restriction on local exact compression, not a rank/exponent claim for unrestricted matrix multiplication.

## Conditional setup for each exact identity slice

Assume a decomposition of R with ≤10 nonzero dyads. Choose an invertible first-mode slice I on which all its first factors are nonzero. After normalizing on the right by its inverse and absorbing I's diagonal weights, write every slice as M_i=A Δ_i B, AB=I_7, with Δ_i diagonal and Δ_I=I_r. Put Q_0=I_r−BA. It is an idempotent of rank s=r−7≤3; factor Q_0=UV of sizes r×s,s×r. Define C_i=A Δ_i U, D_i=V Δ_i B. These are linear in the slice index, vanish at I, and
    [M_i,M_j]=C_j D_i−C_i D_j.
Whenever the commutator has rank 6, its column space equals the sum of the column spaces of C_i,C_j (dimension ≤2s≤6), while its row space equals the analogous sum for D_i,D_j. Thus its normal covectors impose exact linear constraints on every column of the linear map C, and its normal vectors impose analogues on every row of D.

For a fixed I we compute spaces of maps obeying a finite selected subset of these constraints. On the six coordinate slices complementary to I choose rational row/column selectors L,R from the intersection of the evaluated image spaces. In the actual calculation, the maps C_i projected by L span a 1-dimensional repertoire, i.e. L C_i=F_i α where F_i are explicitly known 3×1 vectors and α is a fixed unknown 1×s row. Likewise D_i Rᵀ=β G_i for a fixed unknown s×1 column β and known 1×3 G_i; the rank-one statements are exact linear-algebra checks on superspaces of all admissible linear maps. Put ρ=αβ; projecting both sides of the commutator gives
    L [M_i,M_j] Rᵀ = ρ(F_j G_i−F_i G_j).
A nonzero entry determines ρ, and exact checks give ρ≠0 and this equality on all 15 pairs.

## Schur elimination and a scalar alternating form

From right-projected commutators uniquely recover X_i=C_i β:
    [M_i,M_j] Rᵀ=X_j G_i−X_i G_j.
Existence and uniqueness of the recovered blocks are checked exactly in the certificate. Likewise the left projections recover Y_i=α D_i. Therefore subtracting (X_jY_i−X_iY_j)/ρ leaves
    C_j (I_s−βα/ρ) D_i−C_i (I_s−βα/ρ) D_j.
The middle matrix has rank s−1≤2. Contract any one output vector pair u,v to scalars on all 15 pairs simultaneously; the resulting alternating matrix on the six source slices is a sum of at most two alternating outer products, so has rank at most four. The certificate gives u,v yielding a nonzero 6×6 determinant, a contradiction provided I did not annihilate any unknown first factor.

## Removing the generic unknown assumption

Take 61 explicit matched identity slices on one polynomial curve (−1,a₁+t,…,a₆+t⁶), with recorded distinct integer nodes and common a_j. Every nonzero linear functional restricts to a nonzero polynomial of degree at most six, because the constant first coordinate is nonzero and the higher-degree entries give the independent monomials t,…,t⁶. Each of the at most ten hypothetical first factors vanishes at no more than six nodes; at most 60 nodes are contaminated. All 61 supplied slices are invertible and each has a valid contradiction as above. At least one therefore disproves the hypothesis.

Files: E59_E36_exact_schur_commutator.py generates the exact certificate E59-E36-rank35-exact-finite-slice-certificate.json. Finite-field rank tests select the simple conditions; every used normal, rank-one projected repertoire, linear recovery and determinant is independently checked over Q. audit_E59_exact_lower.py reads the certificate, constructs R independently from the four explicit triples, and replays all 61 determinants with a separate overdetermined rational recovery of X,Y. See E59-certificate-independent-replay.log. The earlier substitution proof and exact factor pullback are in E36-odd-universal-edge-defect-packet.md. No conclusion yet for 35 versus 36 or for the unrestricted full scheme.
