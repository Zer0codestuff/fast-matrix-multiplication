# F826. Quantitative head orthogonality and pole/error barrier

Private consequence of F825. Works in every characteristic for the hypothetical saturated full ⟨2,2,t⟩ arc at even t, and controls finite valuations, not just head overlap at one choice of bases. Does not preclude high-pole arcs.

## 1. Quantitative statement

Over a complete DVR (allowing finite ramification) write a rank-3t approximant to full T as

    T(eps) = sum_i eta_i a_i ⊗ b_i ⊗ c_i = T + O(eps^m),  m>0,

with each of its three factors primitive (residue nonzero), scalar eta_i Laurent, and fixed physical width convention. Let S_ij be the 2-by-2 matrix obtained by contracting the shared width coordinates of b_i,c_j. Then

    val(S_ij) ≥ m  for every i≠j,

where the matrix valuation is the minimum over entries. In particular this claim is far stronger than saying the reductions of these pair products vanish. It is covariant under every unramified integral width basis change, and normalizations of the individual factor lines by units.

## 2. Smith and a controlled stabilizer gauge

Fix i≠j. Use GL(W,R) and if convenient integral physical GL₂ to make the two-row matrix of b_i have only its one or two Smith columns, whose primitive column directions are independent modulo eps. This is ordinary elementary divisor reduction over the DVR; any physical row operation is compensated on the short leg by the matrix-multiplication stabilizer. All bounded changes leave the approximation order ≥m. Write B_p for the minimum of the two physical valuations of width-column p of this primitive b_i, and C_p likewise for c_j. Disabled columns have valuation +∞. Since the nonzero leading physical directions of the Smith columns are independent, their minimum joint valuation has no cancellation in the physical overlap:

    s = val(S_ij) = min_p(B_p+C_p).

Suppose s<m. Choose a diagonal width gauge eps^(w_p) on B and inverse on C. For every p attaining the minimum choose w_p=−B_p; then both gauged valuations at p are 0 and s respectively. For every other p choose

    −B_p < w_p < C_p−s.

Such an interval is nonempty because B_p+C_p>s. Since b_i,c_j were primitive, B_p,C_p≥0. Those intervals allow choosing weights inside [−s−δ,δ] for any small δ>0, including infinite endpoints; weights of the minimizing p already lie in [−s,0]. Choose rational weights and δ with s+2δ<m, and clear denominators by a finite ramification. The gauge fixes T, and the valuation loss on ANY error coefficient is at most the weight range (one B and one C index), strictly below m. So this is still a genuine border-3t arc to the same full T. After projectively normalizing the two selected factors, the common width support of their heads is exactly the minimizing set, and its overlap is the nonzero leading coefficient of S_ij (same physical factors, rescaled by eps^s). This contradicts F825 for the two distinct term cuts. Hence s≥m. The use of bounded Smith moves before the deliberately small-pole diagonal gauge is essential.

## 3. No saturated arc with all individual poles smaller than the error order

Write P=max_i(−val eta_i) using primitive a_i,b_i,c_i, and suppose P<m. Contracting along any short physical matrix unit gives a slice T_X(eps)=X⊗I_t+O(eps^m), with coefficients eta_j a_j(X) of valuation at least −P. Identify the two long physical copies using their ordinary matrix-multiplication indices. For fixed i,

    T_X(eps) b_i = eta_i a_i(X) b_i (c_i^T b_i) + O(eps^(m−P))

by §1 (the offdiagonal dot products are traces of S_ij). Since the left side is regular and b_i primitive, the displayed scalar coefficient must be regular too. Reducing shows the same nonzero line of b_i in the special fiber is invariant under every physical X⊗I_t. But E_11,E_22 would place it in a single physical channel, and E_12 or E_21 moves that channel to the disjoint other one. Contradiction. Thus P≥m.

Equivalently if the Laurent tape writes T(eps)=eps^(−P) sum of primitive terms and has error order m, its leading target degree P can never be less than m under this normalization. This does not rule out common low-order Laurent tapes with poles as large as or larger than their error accuracy.

## 4. A constraint on maximal poles

More generally test T_X(eps) b_i without reducing for arbitrary P≥m. The offdiagonal part has valuation≥m−P; the left side has valuation≥0. Hence for any j with sufficiently maximal pole, any nonzero diagonal contraction along a given physical long-channel basis must satisfy a matching valuation condition. In particular for every maximal-pole term i with val eta_i=−P, the full two-by-two S_ii has val≥m: apply T_X(eps) (Y⊗I_t)b_i in the same argument for all physical Y, whose offdiagonal dot products are entries/linear combinations of S_ij. Choose X with a_i(X) a unit, possible by primitivity. The diagonal valuation is −P+val tr(Y S_ii) and cannot be less than m−P (which is ≤0). All matrix-unit Y give the claimed bound simultaneously. Thus all B/C widths of the most polar terms are mutually orthogonal mod eps^m, EVEN their self-pairings. This is a restriction on saturation arcs, not evidence that such high-pole cancellations cannot occur.

All parts use F825 and controlled width gauges only. They do not assume any compactification gives a generic term basis, or apply an uncontrolled stabilizer to an approximant.
