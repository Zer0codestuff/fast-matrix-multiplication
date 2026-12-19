# A482: a pure coupled-core component cannot deform into a mixed algorithm

The four 15-product cores of A473 lie in U_i⊗V_i⊗W_i. The U_i and W_i are each a four-block direct sum, with each block dimension 6. The four V_i are 9-dimensional subspaces of one 27-dimensional space; any three are direct, and the fourth is the diagonal after alignment. In particular V_i∩V_j=0 for each pair. The conclusions below use only **pairwise** disjointness in V, not four-way disjointness, so they apply notwithstanding the shared output.

## Normal-rigidity theorem

Let T be a sum of tensors T_i in U_i⊗V_i⊗W_i as above over a field K. Fix a labeled pure decomposition with terms assigned to their blocks, and suppose all three pair-column lists within every block are independent. In the affine fiber of all decompositions with the same labeled number of slots, there is a Zariski-open neighborhood of this point containing **only pure decompositions of exactly that assignment**. It follows also that there cannot be a nontrivial transverse formal deformation of this algorithm over K[[t]].

Proof: split each factor coordinate in a term assigned to block i into its designated block and a fixed complement. Write X for all complementary coordinates and Y for designated coordinates. Project the tensor equations to every off-diagonal U_i⊗V⊗W_j (i≠j), and to U_i⊗(V/V_i)⊗W_i on the diagonal. Their right hand sides are zero and the left hand sides vanish identically at X=0 for arbitrary Y. Therefore the projected system is exactly M(X,Y)X=0 for a polynomial matrix M, with M(0,Y) equal to the normal linearization.

On an off-diagonal block (i,j), the first-order contributions are (a) U_i variations in terms of block j, with coefficients in V_j⊗W_j, and (b) W_j variations in terms of block i, with coefficients in U_i⊗V_i. Their images are disjoint because V_i∩V_j=0; each family is injective by pair-column independence. On diagonal (i,i), only the V_i-complement variations contribute, and injectivity is exactly the independence of the U_i⊗W_i columns. Thus M(0,Y) has full column rank at the point. Invert one nonsingular square minor of M on the corresponding open neighborhood. The projected equations then imply X=0 there. The same minor is a unit in the local power-series ring, yielding the formal conclusion. This is not an implicit regularity assumption on the interior variables.

If a block decomposition is rank-minimal, its pair columns are independent: any dependence would absorb the factor of one term into the remaining terms, contradicting minimality. Thus, whenever each block is required to use its minimal number of slots, the union of such pure patterns is both closed and open in the entire fiber (each individual pattern is defined by linear equations and is open at every pure point). Equivalently, a mixed exact algorithm at the same rank would have to belong to a component disjoint from all these pure points. This does **not** preclude a distinct disconnected mixed algorithm, a lower-rank solution with different pattern, or a route through rank increase/zero slots. In particular no global tensor-rank lower bound 60 follows from this theorem alone.

A complementary non-infinitesimal consequence is useful for search: if every term has U in a single U_i, decomposition splits by U_i. Each group uses at least the rank of T_i, and equality forces its W and V factors into W_i and V_i by pair-column independence. Same with W. A hypothetical algorithm below the total of the local ranks must therefore feature cross-block U factors **and** cross-block W factors.

## Independent exact replay

`nice -n 19 python3 -B fmm_a482_macro_normal_rigidity_exact_audit.py FMM-A474-coupled-60-product-macro-pilot-verified.txt NEW-RESULT.json`

One matrix of 3,240 columns is formed by expanding actual binary derivatives into 15,552 raw tensor coordinates. Rank is **3,240** at the aligned reference and **3,240** after three different GL₂ inner gauges altering 45 of 60 triples; exact raw tensor equal before/after. The diagonal block ranks are 270 each; the twelve off-diagonal block ranks are 180 each. Artifact: `FMM-A482-macro-normal-rigidity-exact-audit.json`.

## Search consequence

Do not keep trying to reach a mixed solution from a pure one via a rank-60 tangent or an ordinary smooth rank-60 continuation. Search mixed components directly, or engineer a move with true rank expansion and several interacting new atoms before reducing. A476's bounded beam (1.51 million moves at 60–63) found no different rank-60 state; that observation is not used in the theorem.
