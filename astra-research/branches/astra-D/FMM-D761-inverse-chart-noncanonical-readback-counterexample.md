# D761 · Exact inverse-chart model with identical-readback isolated minimum lists

Private completion of the boundary of D754: the canonical criterion cannot classify arbitrary minimum lists merely by their set of readbacks, or even by the exact readbacks, not just components. There is a fixed \((2,2,3)\) coordinate tensor whose **entire minimum flip graph is edgeless**, over every field. For every unordered pair of distinct nonzero field labels, it has two distinct isolated minimum lists with exactly that pair of canonical readbacks. This is not an ordinary \(N\)-square MM tensor, and no quotient claim is made.

Use F661's explicitly shared inverse-chart example
    S = I_2 ⊗ e0 + E_21 ⊗ e_X + E_12 ⊗ e_Y.
Its C flattening rank is 3, and the canonical unit-mask formula has exactly three terms, so the exact rank is 3. Every length-three formula has independent C factors, and its three AB dyads form a basis of the fixed slice space
    L = { [[d,b],[c,d]] : d,b,c∈K }.
Conversely any choice of three independent AB rank-one rays from L gives one unordered actual decomposition: choose arbitrary representatives and use the unique three dual C coefficients; regauging any ray does not change the actual atom.

Rank-one rays in L are the two off-diagonal coordinate matrices E_12,E_21 (if d=0), and
    P_x = [[1,x],[x^(-1),1]]   for x ∈ K^×.
A three-ray basis is either one P_x and both E's; two different P_x,P_y and either one E; or three distinct P_x,P_y,P_z. The first is obvious, the second has difference P_x−P_y with both off-diagonals nonzero, and the third is an ordinary Vandermonde determinant on (1,x,x^(-1)) after multiplying each row by x. For field size q the total minimum list count is
    (q−1) + 2 binom(q−1,2) + binom(q−1,3).

In every such list the A rays are pairwise distinct, and the B rays are pairwise distinct. For the normalized P_x they are respectively (1,x^(-1)) and (1,x); the E's use the pure coordinate axes, different from these and from each other in each leg. The C rays are also distinct since the C factor bank is independent. Thus no elementary flip is possible. At minimum any exact 2→2 is elementary-equivalent by F661 §2, so the same isolation also covers arbitrary 2→2 swaps. No field-dependent amplitude or genericity argument enters.

The unique projector class in the chart has anchor rank R=1 and consists precisely of the P_x terms in a given list. Its possible readbacks are \((X,Y)=(x^{-1},x)\) for these exact x labels. In particular with two P rays, choosing E_12 versus E_21 gives distinct isolated lists *with exactly the same two readbacks*. This establishes sharp scope of D754's canonical-only sufficiency, independent of the affine-line-vs-shared-marginal separation test in that earlier note. More generally the same elementary isolation mechanism holds for any such slice plane meeting the projective rank-one quadric in a smooth conic: the common-A and common-B pairs would span a rank-one line contained in that plane section, impossible on a smooth conic.

Local exact exhaustive F3 replay audit_D761_ambiguous_minimum_readback.py enumerates 416 candidate atoms and confirms all four minimum three-term lists, including the two isolated noncanonical lists with identical readbacks. Output audit-D761-ambiguous-minimum-readback.json SHA de7448f5… . Nothing published.
