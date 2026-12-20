# Uniform tight-Koszul locality for the unweighted crown

Let T_l=Σ_{i≠j}Π(a_i+b_j). Work on its concise space V of dimension 2l−1, embedded in the full 2l coordinates with sum of the A factor coefficients equal to sum of the B coefficients. For all integer l≥9, put

    ρ0=16l+12, r0=ceil(ρ0/6).

Then ordinary tensor rank over C, R or Q is at least r0+1. If 3 divides l, the same lower bound holds for complex (thus real) border rank. In particular real/complex exact ranks at l=9,10,11 are 27,30,33, and complex/real border rank at l=9 is 27. The matching real/complex upper 3l is separate. This does not claim matching rational uppers (3l+1 remains available).

## Uniform q=5 Koszul rank lower 16l+12

Use any W=Q^5 projection, with A_i,B_i projected to W; bars denote sums. In the 2l redundant-coordinate matrix representation and after a volume orientation, identify the p=2 Koszul operator with a symmetric matrix. Projection onto the concise space removes ten zero rows and columns up to basis change, preserving rank. Write L(v) for wedge-by-v bilinear form on Λ²W. The form is a diagonal of l local 20×20 blocks plus a rank-at-most-40 aggregate update. Local block:

    K_i = [[L((l−1)A_i+barB−B_i), −L(A_i+B_i)],
           [−L(A_i+B_i), L((l−1)B_i+barA−A_i)]].

The four 10-dimensional aggregates are f_A=Σv_i^A, g_A=ΣL(A_i)v_i^A, f_B=Σv_i^B, g_B=ΣL(B_i)v_i^B. The added cross pairing is g_A·f_B+f_A·g_B. Its 40-dimensional representation has an invertible symmetric middle matrix D (exchange of the paired aggregates). When A_i,B_i,barA,barB are independent, the local block has rank16: the symbolic 16-minor is 1 in canonical coordinates and a displayed 4-vector polynomial kernel has minor −l³. This is unchanged by congruence via GL5. A fixed seven-name projection, with actual sums of its A/B columns, has aggregate restriction on the direct sum of these local kernels of rank≥26 for every integer l≥9. Exact symbolic 26-minor factors are an l^9 unit, a cubic, and an irreducible degree-8 polynomial; no positive integer root ≥9. Script and exact seed/rows/columns/factorization in audit_E35_crown_koszul_lowrank_uniform.py and B-E35-CROWN-LOWRANK-UPDATE-UNIFORM.json.

For any l≥9 append l−7 pairs (there are at least two), each pair a nonzero common multiple of a fixed pair X,Y independent together with barA,barB; choose the multipliers summing to zero. This preserves bars and the seven-name aggregate minor. The local diagonal has rank16l. In the bordered matrix giving the rank update via Schur complement of −D⁻¹, the residual offdiagonal kernel/aggregate block has rank≥26. Its companion opposite corner is zero on the kernel/kernel block, so rank is at least 52. This gives rank≥16l+52−40=16l+12 and proves the estimate uniformly.

The same lower holds on a nonempty open set after enforcing any two labels i,j to have duplicate A columns and duplicate B columns: take the seven-name base on labels other than i,j, use the required equal small nonzero pair on i,j, and assign any remaining columns sufficiently small generic nonzero pairs. The bar vectors vary continuously/algebraically; the seed minor remains nonzero and the new local blocks are rank16. This also establishes rank on a nonempty open of unrestricted projections.

## Ordinary rank candidate r0 is forced to be symmetric

In a rank-r0 decomposition, each Koszul term has rank at most 6. Let U,V' be concatenated left and right image spaces of the summands in a projection, and ρ the actual rank of the Koszul matrix F. Both spaces contain the corresponding image of F. Factor F through at most 6r0 dimensions and use Sylvester to obtain

    (dim U−ρ)+(dim V'−ρ) ≤ 6r0−ρ ≤ 4

on the generic open with ρ≥ρ0. Symmetry of the target makes the universal wedge maps annihilate its left image and right image. If *some* decomposition term has first and third factors independent, generic projection preserves independence, and its individual left image maps to a 3-dimensional subspace under universal wedge. Thus dim U−ρ≥3. Likewise any independent pair between modes 1 and 2 gives dim V'−ρ≥3. Both cannot occur, even on different terms. Cycling the wedge axis says that the graph of putatively unequal factor-mode pairs has maximum degree one. But in any term two equal proportionalities force the third, so any violation would contribute two incident edges somewhere. Therefore each term is symmetric up to weights.

The row and column spaces of each term now agree. If S is their common joint span, Sylvester strengthens the estimate to dim S−ρ≤2.

## Tightness forces one-label locality

Fix two labels i,j where a proposed symmetric factor has unequal coordinate pairs. Denote the two differences by d_A,d_B, not both zero. Project on the generic open with columns duplicated at this pair. Any vector z=(z_A,z_B) in their common local block kernel yields a left-kernel functional by putting z at i, −z at j, and zero elsewhere: local pieces vanish and its aggregates cancel. Its restriction to the rank-one term image is represented under wedge duality by

    (d_A z_A + d_B z_B) ∧ (P a).

These rows for the four exact local-kernel vectors must have rank at most dim S−ρ≤2. Write X,Y for the common columns and take canonical coordinates X=e0,Y=e1,barA=e2,barB=e3. If P a has a nonzero fifth coordinate, the rows in the wedge columns involving e4 have rank at least 3. This follows directly from the displayed symbolic kernel: if d_A d_B≠0, the first two rows are independent, and the third has an entry −d_A in the column with zero first two entries. If just d_A≠0 or just d_B≠0, after scaling that difference to 1, the corresponding 3-minor on columns (2,4,7) is respectively −l² or +l² (zero-based). Hence P a is in span(X,Y,barA,barB) on the generic duplicate-pair open.

The original independent coefficient columns other than the two duplicate identifications can vary freely. The last containment therefore implies the original coefficient vector is in the span of the four coefficient selectors defining X,Y,barA,barB. Concretely, the A coefficients outside {i,j} are all equal and the B coefficients outside {i,j} are all equal. This applies to every unequal pair. Choose one such pair; all outside labels have the same coordinate pair c. If both selected labels differ from c, pairing one with an outside label leaves the other and a baseline label outside, a contradiction. So at most one label differs. This is the common-name mean-plus-centered subspace.

At each individual name, fully centered contractions and the one-mean mixed contractions of T_l span all three symmetric binary quadratic matrices on the other two legs. The contributions assigned to this name cannot be supplied by other names: using supports {i,j} and {i,k} in two centered legs isolates i. Three independent dyads therefore require at least three terms for each name, even over C. Pure-mean terms do not help. This contradicts r0<3l for l≥9.

## Saturation (l a multiple of 3) and border rank

In this case 6r0=ρ0. For a hypothetical algebraic degeneration with r0 Segre points, choose each projection in the nonempty open with limiting rank≥ρ0. The near tensors then have exact rank ρ0 on each such flattening, and their image is the sum of the constituent images. After proper flat Hilbert limit of the r0 distinct projective Segre points (distinctness follows from the limiting flattening rank), the term-image inclusions specialize as polynomial equations of the Grassmannian image and the scheme points. The universal wedge then imposes Pa∧Pc=0 scheme-theoretically for every such projection. The pullbacks of all the generic projected 2-forms span Λ²V*, so cycling forces this entire finite limit scheme into the diagonal (not merely its reduced support).

At saturation the duplicate-pair restrictions above have rank **zero**. In the same canonical coordinates, the first kernel vector is A-only and equals (X+Y)∧(barB−lY); the second is B-only and equals (X+Y)∧(barA+lY). If the A color differs on i,j, exact wedge vanishing gives P a in the first two-plane, forcing all A entries outside {i,j} to be zero and all B entries outside to be equal. The converse color statement also holds. Consequently the only nonmean cases are: one exceptional nonzero A entry with B constant (total constraint makes A=lB); its color swap; or both colors supported on a common single label, with equal entries. At the first type the third kernel vector has a nonzero X∧Y∧barB coefficient after wedging with P a=lX+barB; the swapped case follows by exchanging colors. At the third type, P a is proportional to X+Y; the sum of the third vector's A and B parts wedges to a nonzero coefficient due to the −barA∧barB term. These explicit evaluations exclude every nonmean support point.

Finally the mean point is **scheme-theoretically reduced** under the same equations. At the mean point P a=barA+barB, the first two local vectors have nonzero wedge against it on the generic duplicate open. Thus the linearized equations force each A and B coordinate difference to vanish, for every pair i,j; in the concise projective space this is zero tangent space. A reduced isolated point cannot contain a flat length-r0 limit. This proves border rank≥r0+1. At l=9,12,15 the corresponding restrictions were also reconstructed independently from exact global quadratic annihilators; l9 and l12 explicit exact data additionally certify derivative rank 16 and 22 at the mean.

The same flat-scheme conclusion is not asserted when the Koszul gap 6r0−ρ0 is positive.
