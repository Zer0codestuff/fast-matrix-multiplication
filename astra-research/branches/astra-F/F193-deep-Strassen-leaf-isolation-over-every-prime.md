# F193 — A poisoned leaf cannot be hidden anywhere under a Strassen skeleton

Let an outer decomposition have terms P_i=a_i⊗b_i⊗c_i, and let L_j be the complete first-order tangent subspace of its jth product (free variation in any one factor, other two fixed). A term i is exposed if there is an outer dual phi_i with phi_i(P_i)=1 and phi_i(L_j)=0 for all j≠i. This is stronger than independence of the P_i and different from pairspan rank-one rigidity.

## Isolation lemma and recursive result

Compose each outer term independently with any inner decomposition E_j of the same inner tensor U. Subtract the baseline obtained by fixing a mod-p² lift of the outer decomposition and arbitrary lifts of each E_j. Its carry modulo p is the sum of P_j box Q_j with no extra outer term. Any perturbation of a composed child factor is allowed to be completely arbitrary in the fused tensor space. Contract by phi_i on the outer axes. Every variation from j≠i vanishes; every surviving variation from i becomes an ordinary tangent variation of the corresponding E_i factor. The contracted baseline carry is exactly Q_i. Hence if this expanded decomposition lifts modulo p², every exposed inner E_i lifts modulo p². There is also a direct proof allowing a nonzero outer carry: it contributes only a scalar times U to the filtered equation, and U already belongs to the tangent of E_i. If all outer terms are exposed and the outer lifts, then the expanded algorithm lifts iff every child algorithm lifts, because the converse is direct substitution of lifts.

For any finite recursive Strassen scaffold, even if its Strassen nodes are independently isotoped, an arbitrary lift of the final flat factor list implies that every grafted leaf scheme itself admits a lift modulo p². Thus any one of the checked nonliftable 47-product characteristic-two 4×4 seeds can be inserted at any selected leaf depth, while all unrelated leaves use any appropriate valid algorithms: arbitrarily entangled global lifts cannot rescue that one leaf without extra products. This applies to every prime for any nonliftable seed, not only p=2. It concerns a fixed composed residual factor list; different representations or unrestricted matrix multiplication rank are not excluded.

Quantitatively, take an outer-to-inner path with c central Strassen edges. The composition of its exposure duals has an explicit CP length bound 4^c: each of the six noncentral edges has length one, the central edge length four over Z. If the poisoned leaf seed is itself independently expanded with inner tensor V, and its carry dual has CP length s, then F192's lower bound for individually invisible appended products is at least ceil(R_Fp(V)/(s 4^c)). In particular any of the 6^d paths with no central edge has **zero depth penalty** relative to the leaf seed alone. This is a lower bound per isolated path, not an additive lower bound for simultaneous repairs at many paths. It does not assert that 4^c is an optimal tensor-power dual length.

## Explicit all-field certificate and a sharp local central cost

Use canonical integer Strassen A(i,j), B(j,k), C(k,i) factors from recursive-poison/leaf_exposure.py. First check exact MM_2 on all 64 coefficients. Use scalar coordinates 16*a+4*b+c on the outer dual. A normalized integral central exposure is
    phi_0 = e_0 + e_9 + e_18 + e_36.
The six other duals, listed by their nonzero signed scalar coordinates, are
    phi_1 = e_33 − e_37 + e_41,
    phi_2 = e_6  − e_22 + e_38,
    phi_3 = e_25 − e_41 + e_57,
    phi_4 = e_22 − e_26 + e_30,
    phi_5 = e_37 − e_38 + e_39,
    phi_6 = e_24 − e_25 + e_26.
Each noncentral dual varies in exactly one coordinate axis and is a single simple tensor. Direct integer dot products check all six other products' twelve tangent columns per dual and phi_i(P_i)=1; the integer identities persist in any field. Independent gauges and product rescalings transport this property via the natural dual map.

The central dual cannot be compressed to CP-length three over F₂: all 64 normalized central exposures form one exact six-dimensional affine space, with 40 of multilinear rank (4,4,4) and 24 at (3,3,3). For each of the latter, project to its intrinsic marginals (which cannot increase CP rank) and exhaust every sum of ≤3 simple dyads in 3×3×3 using a pair-sum membership test. None succeeds. Thus its minimum binary exposure cost is **four**, even though six noncentral slots have cost one. This is a separation between branches inside a formula, not a rank separation between F₂ and Q or between arbitrary algorithms.

Replay: python3 -B recursive-poison/leaf_exposure.py; python3 -B recursive-poison/central_strassen_dual_rank.py. Both runs and machine-readable certificates are local. Prior art: de Groote's isotopy classification motivates the canonical seed but is not needed for the proved statement; only transport of exposure through a specified invertible physical map is used.
