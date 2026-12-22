# D715 · A stable low-rank comparison for nonminimum anchor-mask lists

Private scoped lemma for the open bounded-temporary-slack problem. It does **not** extend D705 to shortcuts through higher counts. It supplies a different rank comparison that remains valid with slack, without assuming the exact projector readback of a minimum list.

Let an identity-anchor matrix chart have anchor size R and τ stars (coordinate masks), with specified zeroth matrix M0. Its tensor is M0⊗e0+Σ_j E_j⊗e_j. In an exact formula of length R+τ+s, one can choose a completion
    W = [ I  Y ]
        [ X  Z ]
where rank(Z−XY)≤s. Moreover suppose two exact lists retain their common terms literally and differ by deleting a terms and inserting b terms (their slack may differ). Then one can choose two such readbacks W_old, W_new with
    rank(W_new−W_old) ≤ a+b−2d ≤ a+b,
where d=τ−rank(C_star of the retained terms). The same bound applies to each of ΔX and ΔY. This is valid over any field and is independent of the term heights.

## Proof: interpolate constant-slice functionals rather than projectors

The C factor bank of any exact list projects to a spanning bank on the star coefficient coordinates, because the star tensor slices are independent. If the list uses extra C dimensions beyond the chart, simply project those away. Take τ C-star vectors forming a basis and impose a slice functional ℓ(e0)=1 annihilating the **full projected C factors** of these chosen terms. Such ℓ exists uniquely on the chart C-space because the chosen star projections are a basis. Contracting the tensor with ℓ gives W=M0+Σ_j ℓ(e_j) E_j, hence a completion with no other changes. Chosen τ terms vanish, so rank W≤R+s. Schur elimination of the identity anchor gives rank W=R+rank(Z−XY), as required.

For comparison, choose a basis of the star projections of all retained C factors, of size τ−d. Use those same retained pivots in both constructions and add d *touched* terms in each to extend to a basis (possible by full star-span). The two functionals agree on e0 and on all retained C factors: their projected star parts are in the span of the common pivots; any discrepancy in the e0 coefficient cancels since the two functionals have identical value 1 there. Thus every retained contracted AB term cancels literally in W_new−W_old. The d extra pivots contribute zero in their own list, so the remaining difference has at most a+b−2d rank-one matrix terms. This proves the claimed rank bounds even if some replacement terms introduce new ambient factor supports, no storage of obsolete terms needed.

## Cheap sparse-residual observation and remaining obstacles

If the possible nonzero positions of Z−XY in some chosen chart form a bipartite support pattern of maximum row and column degree Δ, then an s-slack readback violates at most sΔ² prescribed equations: choose at most s basis rows of its rank-s residual; their union occupies at most sΔ columns, and the rest of the rows are supported in this union, with column degree≤Δ. Thus bounded-degree arithmetic specifications plus a truly bounded-degree realization of their residual positions would furnish local-error information for slack. Current D705 group gates use many test entries in one actual column, so their residual maximum degree is not bounded as required. In particular a rank-one error can potentially corrupt a whole group column, and one cannot declare robust Boolean modes or coded blocks from this lemma alone.

There is also a reconciliation issue: if adjacent moves use different star bases for the same intermediate formula, changing one pivot can alter many unselected coefficients. The bound proved above aligns **one pair of readbacks across one packet**, not every readback within a list or a coherent chain over many moves. This is different from the one-class-switch control genuinely available at exact minimum. A proof with slack would need robust mode and source readback, and a way to control these intra-list choices (in addition to C890 exterior tracking). No such theorem is claimed here.

D705/D710 still require nonincreasing moves prior to the first saving; nothing published.
