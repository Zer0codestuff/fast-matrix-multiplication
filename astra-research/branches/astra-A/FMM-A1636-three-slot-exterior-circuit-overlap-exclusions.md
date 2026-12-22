# A1636 — Complete three-slot overlap profiles narrow to four types

Scope: an actual rank-14 completion U of A1463's 21-product six-square core. Here assume **all three** exterior circuits I_A,I_B,I_C have size 3. No global exclusion or algorithm.

Write each lifted factor as X_j+α_j s_A, Y_j+β_j s_B, Z_j+γ_j s_C, with X_j,Y_j,Z_j the inner factors of a *minimal* C14 formula. Common support is nonempty because Σ αβγ=1. By A1564 plus the rank-one argument in A1635, a three-slot circuit projects on fixed factor lines in both paired modes modulo the two L lines. After triply projecting, assign each occupied slot to one circuit containing it. Any sub-sum assigned to that circuit is therefore at most one atom. Since the triple quotient has exact rank11, union size is at most 6 and a size-6 union cannot be covered by only two circuits.

## New physical exclusion: two singleton intersections on one size-three circuit

This lemma needs only |I_C|=3, I_C∩I_A=I_C∩I_B={j}, cyclically. The cubic coefficient gives α_jβ_jγ_j=1. The s_B s_C and s_C s_A mixed slices give β_jγ_j X_j=δ_B L_A and γ_jα_j Y_j=δ_C L_B. Thus δ_B,δ_C are nonzero and slot j has its two inner factors on L_A,L_B.

The whole s_C slice of U is
`(s_A+δ_B L_A)(s_B+δ_C L_B)+L_A(a_B−δ_Bδ_C L_B).`
Slot j gives precisely the first product. The two other indices p,q of I_C are not exterior-active in A or B, so their **inner** dyads satisfy
`γ_p X_p Y_p + γ_q X_q Y_q = L_A(a_B−δ_Bδ_C L_B).`
If the right side is zero, the two full inner terms share both paired rays and merge, contradicting minimality of C14. Otherwise it is rank one. The two input dyads must share a paired ray. Sharing A would put both X_p and X_q on L_A, impossible because C/L_A has exact rank13. So they share B. Their inner A factors are independent (otherwise the inner terms merge), and their span contains L_A by this displayed identity. Rebase that two-atom packet with its common B factor using an A-basis containing L_A: the exact same C14 now has an L_A term in the packet, distinct from j, also on L_A. Quotienting gives rank≤12, a contradiction. This is purely physical, works with arbitrary δ, and does not assume the three rank-two exterior slices exist.

Consequences: all pair intersections size one are impossible. If union size 6, writing c for triple-shared slots and d for pair-only gives 2c+d=3 and c≥1. Hence c=1,d=1, and the circuit outside that sole pair has both singleton intersections at the triple-shared slot, impossible. Likewise at union size 5, c=1,d=2 with both pair-only slots on the same pair is excluded.

## Identical three-slot supports are impossible

If I_A=I_B=I_C, a rank-two exterior slice enforces exactly (3,2) ranks on its cyclic adjacent lifted factor sets by A1564. Thus two rank-two slices conflict: the same shared paired set would have to have ranks 2 and 3. At most one slice has rank two; none have rank zero because the s³ coefficient is 1. So at least two have rank one. Each rank-one slice forces its indicated inner a-factor to be aligned to its L ray, in two distinct rotated axes; A1579 excludes any two aligned a. Therefore this support shape is impossible.

## Exact list of surviving support profiles (necessary, not sufficient)

Let (c; d_AB,d_BC,d_CA; private A,B,C) be membership counts, up to rotation/permutation. Union 3 (identical) and union ≥6 are all excluded. The remaining four possibilities are:
- union 4: (1;1,1,1;0,0,0);
- union 4: (2;1,0,0;0,0,1);
- union 5: (1;1,1,0;1,0,1);
- union 5: (2;0,0,0;1,1,1).

The small combinatorial enumeration is independently checked in `fmm_a1636_three_slot_circuit_overlap_profiles.py`. Next: the two union-4 shapes put all exterior activity in only four products; separate that packet from the 10 exterior-free atoms and exploit its mixed exterior coefficients rather than continue generic ratio scans.
