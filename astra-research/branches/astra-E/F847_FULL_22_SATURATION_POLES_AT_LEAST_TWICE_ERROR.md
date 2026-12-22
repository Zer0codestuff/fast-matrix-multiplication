# F847. Every saturated even full 22 arc has maximal pole at least twice its error order

Private quantitative obstruction, no claim of an unconditional larger geometric border rank. For full M_t=⟨2,2,t⟩ at an even width where F825/F826 apply, consider ANY length r=3t Laurent decomposition tending to the exact tensor with error O(ε^m), m>0. Normalize all individual factors primitive, and place the scales η_i outside. Then the maximal pole P=max_i(−val η_i) satisfies

    P >= 2m

in every characteristic. In particular this removes the entire open range m≤P<2m that F834 only bounded by a tiny numerical gap. It is not a closure of width eight: larger poles can occur in an unrestricted border decomposition. This uses F826's actual width-overlap theorem for distinct term cuts, not an assumption that all terms meet generic centers or contain rank-two heads.

## 1. Every short center lies on the quadric modulo ε^m

At the actual projective short coordinate a_i of term i, the projected Koszul matrix of the approximant has rank at most 2(r−1)=6t−2: the corresponding individual projected short factor is zero, and each other projected term contributes rank at most two. The quotient bundle may be trivially framed over the DVR at this moving point because the vector a_i is primitive. Its specializing native short center must be on the rank-one quadric D: otherwise the native map is a unit square matrix, which remains invertible after a perturbation ε^m.

At any point reducing to the rank-one quadric, use the common native unit pivot of size 5 per width, i.e. 5t altogether. The native residual Schur block is a regular unit times det(a_i) I_t, exactly, since a width-one projected determinant is the reduced quadric and its corank is one. Errors in the residual block remain O(ε^m) by the unit pivot (including inverse changes). If val det(a_i)<m the residual block is invertible over the fraction field, contradicting the rank deficit. Thus val det(a_i)>=m for every i, independently of P.

After a constant physical GL₂×GL₂ gauge over the algebraic closure, all (a_i)_{11} can be made units simultaneously (their heads lie in finitely many rank-one rays; choose a row and a column evaluating nontrivially on all). Replace a_i by its rank-one matrix with the same three other entries:

    a_i^sep = a_i − γ_i E22,       γ_i=det(a_i)/(a_i)_{11},       val γ_i≥m.

This is an exact rank-one replacement over the Laurent field, and preserves the original primitive long vectors. It need not improve the approximation; instead its cross flattening will have impossible ordinary rank if P is too small.

## 2. Weighting gives a valuation gain for every consecutive correction

Regard the cross flattening as an endomorphism of dimension 4t, with row labels (i,j',w')=short physical row, long output physical index, width; column labels (i',j,w)=long input physical index, short physical column, width. Then the native flattening is the identity by the exact T coefficients δ_i,i' δ_j,j' δ_w,w'. A term with a rank-one short matrix has cross rank one (split the short row and column factors), so the flattened tensor with all a_i^sep has rank≤3t. Write this matrix as I+E−D, where val E≥m is the original approximant error and D is the correction from γ_i E22.

Put P_i=−val η_i, ̄b_i=ε^(P−P_i) b_i. The F826 bounds give for ALL i,j and all physical components

    val ⟨̄b_(i,u), c_(j,v)⟩ >= m.

For i≠j it is the ordinary off-diagonal bound plus nonnegative weighting. For i=j use val S_ii≥P_i−P+m from F832 §1 (apply the actual physical slice to Y b_i and choose a unit a_i(X), then isolate i as in F826). This applies also to nonmaximal poles. No unweighted diagonal bound is being assumed.

Let d=P−m (F826 already showed d>=0). Then D factors exactly as

    D = ε^(−d) C22 Λ B22,

where Λ is a regular diagonal of scalar units times γ_i/ε^m, C22 contains c_i embedded in cross rows with short physical row 2, and B22 contains ̄b_i embedded in cross columns with short physical column 2. In a consecutive product B22 C22 only common labels with BOTH physical entries 2 survive. Its entries are precisely the weighted width contractions ⟨̄b_(i,2),c_(j,2)⟩, so its valuation is ≥m. Thus for every integer s>=1,

    val D^s >= (s−1)m−s d.

The flattening convention is essential: it pairs the coefficient in the long input channel 2 of the left correction with the long output channel 2 of the next. Neither side uses a transposed width pairing hypothesis.

## 3. Topological nilpotence, not a determinant trace divided by t

Expand (E−D)^N as a sum of words. A word with p D letters, q E letters (p+q=N) and k runs of consecutive D has valuation at least

    q m + (p−k)m − p d.

Since k<=min(p,q+1), when p<=q this is at least q(m−d); when p>=q it is at least p(m−d)−m. If P<2m (d<m), both bounds tend uniformly to +∞ with N. Hence E−D is topologically nilpotent in the entire matrix algebra over the complete Laurent field. Its geometric series provides an inverse of I+E−D, contradicting its rank≤3t<4t. This proof includes characteristic two: no use of Newton trace identities, t invertible, or real power estimates. A possible finite extension/ramification to frame the arc does not change P/m.

For a concrete numerical comparison, the previous F834 constant for t=8 was 1+1/(2·3^818−1). The shift to 2 is a pole/error boundary, not a product-count record. The argument does not say P=2m is always attainable, and does not bound P from above. Its usable general lemma is: if short centers have normal valuation at least u, weighted widths contract to order m, and original error is order m, the same proof yields P≥m+u (replace d by P−u; if d<0 the correction itself already has positive valuation).
