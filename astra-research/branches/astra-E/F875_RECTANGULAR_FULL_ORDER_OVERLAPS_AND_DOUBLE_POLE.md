# F875. Two-sided saturated Koszul inverse forces full-order long overlaps and double poles in every rectangle

Private candidate theorem; no claim to a new unrestricted numeric border rank or a constructive tape. Let (a,b\ge 2), (t\ge1), (q=a+b-1). Over the algebraic closure of any field suppose a length-(qt) explicit Laurent arc tends to the **full** matrix multiplication tensor (M_{a,b,t}) with error (O(\epsilon^m)), (m>0). Write its summands as
[
 s_i A_i\otimes B_i\otimes C_i,qquad P_i=-\nu(s_i),quad P=\max_i P_i,
]
with each of the three factor vectors primitive over the DVR. Identify (A=U\otimes V^*), (B=V\otimes W^*), (C=W\otimes U^*), where ((\dim U,\dim V,\dim W)=(a,b,t)). Write (S_{ij}\in V\otimes U^*) for the termwise contraction of (B_i,C_j) on their paired width spaces, equivalently (S_{ij}=B_i C_j) as linear maps. Then
[
 \boxed{\nu(S_{ij})\ge m\text{ for EVERY }i,j,\quad P_i\ge m\text{ for EVERY }i,
        \quad P\ge 2m.}
]
Here the valuation of a matrix is the minimum over entries. The overlap statement supersedes the earlier rank-two-only restriction F852 for 33, and does not require the stronger F851 rank-one constraint on moving first factors. The last double-pole step uses that separately. F847 remains a valid specialized 22 argument. Even the new necessary condition does not exclude arbitrary high-pole arcs.

## 1. Exact synchronized wedge identity

Let `p=a-1`, take a quotient \(\pi:A\to E\) of dimension q such that the projected native Koszul matrix is invertible, and put (W_i := \pi(A_i)\wedge-:\Lambda^p E\to\Lambda^{p+1}E). Choose the quotient in the dense open on which the primitive residues (\pi(A_i^0)) are all nonzero. Its wedge ranks are then `δ = binom(q−1,p)`. The full Koszul matrix has size (qt\delta) on each side.

Over the fraction field, factor (W_i=j_i p_i) through its rank-δ intermediate space, where (p_i) is onto and (j_i) is injective. For the actual tensor Koszul map (K), it follows that
[
 K=\mathcal U\,\operatorname{diag}(s_i I_\delta)\,\mathcal V,qquad
 \mathcal U_i=C_i\otimes j_i,\quad \mathcal V_i=B_i\otimes p_i.
]
Use the usual natural evaluation interpretation of (B_i) on the constant dual input. Both outside matrices are square (qt\delta) and invertible: (K) has unit determinant in this chart since (K=K_M+O(\epsilon^m)). Multiplying by the inverse gives the literal identities
[
 W_i (B_i K^{-1} C_j) W_j
   =\begin{cases}
           0,&i\ne j,\\
           s_i^{-1}W_i,&i=j.
     \end{cases}                                                    \tag{1}
]
The contraction (B_i K^{-1} C_j:\Lambda^{p+1}E\to\Lambda^p E) has no exterior wedges on it until the displayed compositions. No assumption about bounded inverses of (\mathcal U,\mathcal V) is used. Because the native (K_M) and the perturbation both have unit determinant for every fixed quotient in the open, their inverses agree mod (\epsilon^m). The short factors and long vectors are primitive integral. Thus the same equality holds modulo (\epsilon^m) with (K_M^{-1}) in place of (K^{-1}). In this native contraction only (S_{ij}) appears, because the width factor is the identity.

## 2. Injectivity from the simple Chow pole (not a rank test of an unwedged block)

Fix two nonzero residual short vectors `X,Y` (they may coincide or lie off the rank-one Segre), and fix (S\in V\otimes U^*). Consider the rational function on a local quotient chart
[
 (\pi X\wedge-)\ (S\cdot K_1(\pi)^{-1})\ (\pi Y\wedge-),
]
where (K_1) is the native width-one Koszul map and the middle contraction picks its physical inverse blocks with coefficients (S). Suppose this function is regular at the generic point of the native Chow divisor. Then **(S=0)**. In particular comparison to a constant scalar times (\pi X\wedge-) in the coincident-head case is impossible unless both the scalar and (S) are zero.

Indeed choose a general rank-one point (x=u\otimes\nu) on the Segre, with (X\notin U\otimes k\nu) and (Y\notin ku\otimes V^*). These conditions are dense: a fixed nonzero vector lies in at most one such physical ruling vector space on either side. Choose a general quotient kernel through (x), otherwise disjoint from the Segre and transverse there, as in F701/F851. The native width-one determinant defines the reduced smooth Chow divisor there and the matrix has corank one. Hence its inverse has a simple pole, whose residue is a nonzero scalar times outer product of its right and left null vectors.

Here these two null vectors are explicit. The right null vector uses the deleted input coordinate `ν` (as linear functional of the native-side paired physical input) and the exterior generator of
[
             L=\pi(U\otimes k\nu),\qquad \dim L=a-1=p.
]
It is killed because all projected coefficients in that channel lie in L. The left null vector evaluates the output physical coordinate on `u` and uses the quotient top wedge functional of
[
             E/R,\qquad R=\pi(ku\otimes V^*),\qquad \dim(E/R)=a=p+1.
]
It kills the wedge values in that output channel exactly because every coefficient there lies in R. In bases taking (x=e_{11}), these are simply the first native input channel and first native output linear functional. Since corank is one these nonzero vectors give the entire residue. Thus its contracted physical coefficient is exactly (\nu(Su)), up to a nonzero chart-unit scalar independent of (S).

The outside wedges do not kill this residue. On the left of the sandwich, (\pi X\notin L\) for a generic kernel through (x), since (X\notin U\otimes k\nu); the locus where the kernel projects to include the nonzero class of (X) in (A/(U\otimes k\nu)) is a proper incidence. On the right, (\pi Y\notin R\) by the same argument. In the latter case wedging (\pi Y) with an appropriate p-tuple in (E/R) gives a nonzero value of the top wedge. These two opens coexist with the transversality conditions; the Grassmannian of kernels through (x) is irreducible. The residue is therefore nonzero when (\nu(Su)\ne0). Regularity forces that scalar zero on a dense set of (x), which implies (S=0) by bilinearity. This proof includes (a=2) or (b=2), every characteristic, parallel heads, and all-coalesced first residues.

## 3. Lift the order assertion, including the diagonal

For each pair (i,j), suppose either (S_{ij}) or (if (i=j)) (s_i^{-1}) has order (d<m), with d the smaller of the two orders. The right side in (1) cannot have a negative order on any fixed safe quotient, since its left side is integral and (W_i) has unit entries somewhere. Divide the congruence with (K_M^{-1}) by (\epsilon^d), then reduce. On the entire dense open of safe quotients, the sandwich of §2 with (X=A_i^0,Y=A_j^0) and (S=[\epsilon^{-d} S_{ij}]_0) equals either zero or the regular scalar multiple ([\epsilon^{-d}s_i^{-1}]_0(\pi X\wedge-)). Equality on that open is equality of rational functions, so the simple-pole test applies even though its divisor itself is excluded from the original inverse formula. The pole test forces (S=0), then the scalar is zero since (\pi X\ne0) on the open. This contradicts the choice of d. Consequently all overlaps and all inverse scalars have the full asserted orders. No deformation of the quotient depending on (i,j) or either moving head is required by this step.

## 4. General rectangular double pole by a rectangular correction factorization

F851 supplies that every short matrix is rank-one modulo (\epsilon^m). Choose one common unit pivot (physical short GLs allow this simultaneously for all finitely many primitive heads). Replace the matrices by the exact rank-one completions with the same pivot row and column. The difference is (\epsilon^m N_i), with (N_i\in U_0\otimes V_0^*) integral on the complementary (a-1), (b-1) coordinates.

Use the split rearrangement into a square matrix of size (abt), with rows ((U\text{ from }A)\otimes V\otimes W^*) and columns the dual of the remaining factors (V^*\otimes W\otimes U^*), ordered so that the native matrix is I. The long INPUT channel shares rows with the first short index; it is the opposite physical channel, not the long OUTPUT index. In the rearrangement each rank-one-short replacement is rank one, so the replaced tensor has matrix rank at most (qt<abt).

Write the unreplaced tensor matrix (F=I+O(\epsilon^m)), a unit. The correction matrix is
[
 D=\epsilon^{m-P}\mathcal C\,\Lambda\,\mathcal B .
]
Here \(\mathcal C\) has per-term input the (a-1) complementary U-entries, embedding them in the rows tensored with (B_i); \(\mathcal B\) evaluates (C_i) and projects to the (b-1) complementary V-entries. The block-diagonal, possibly rectangular \(\Lambda\) consists of the (N_i) weighted by the integral scalar \(\epsilon^P s_i\). All three matrices are integral. The individual blocks of \(\mathcal B\mathcal C\) are exactly the relevant physical submatrices of (S_{ji}); hence it vanishes mod (\epsilon^m) by §3. Since (F^{-1}=I+O(\epsilon^m)), \(\mathcal B F^{-1}\mathcal C\) also vanishes mod (\epsilon^m). Sylvester's determinant identity, valid also for these rectangular matrices, gives
[
 \det(F-D)=\det(F)\det(I-\epsilon^{m-P}\Lambda\mathcal B F^{-1}\mathcal C).
]
For (P<2m) the last correction has strictly positive order (2m-P), so (F-D) would be a unit, contradicting the rank cap. This proves (P\ge2m).

## Controls and status

`F875_GENERAL_NATIVE_INVERSE_SANDWICH_SCOUT.py` independently tests the residue prediction by brute finite projected ranks (not needed for the proof). For squares 2,3 all four relative head positions and primes 2,3,5,7,101 give full coefficient rank from 40 projections. The three off-diagonal head-position types and the coincident type include moving factors with proportional residue rays; no genericity of those residues enters the proof. More stringent exact certificates for representative pairs are possible but the Chow-pole argument is uniform.

Prior lines distinguished: F826 used paired-cut/exposure in 22; F852 used linking-block rank in 33 and allowed residual rank-one overlaps. The new input is the actual saturated factorization identity before throwing away its wedges, then the rank-one native Chow residue that detects the entire overlap matrix. The projected Koszul and Chow resultant facts are as in F701 (Landsberg–Ottaviani and GKZ); no universal novelty or rank-record claim is made. The numerical conclusion only restricts valuations of hypothetical arcs at the projected saturation bound, not arcs of greater length.
