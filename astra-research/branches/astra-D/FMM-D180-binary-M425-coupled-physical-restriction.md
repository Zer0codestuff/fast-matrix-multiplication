# Coupled lower constraints from tight physical output restrictions
This is a necessary-condition lemma for any rank-32 decomposition of matrix multiplication ⟨4,2,5⟩, over any field (the finite application here is F₂). It does not assert absolute exclusion of rank 32.

Let U and V be nonzero physical spaces of output test row/column coordinates (dim a and b). Restrict the third factors to U⊗V. Let n be the surviving term count and L(a,b) any valid lower bound for rank ⟨a,2,b⟩. Then n≥L. If n=L, the projected output decomposition, still in the ambient two input spaces, is minimal. Therefore the pair-products opposite either input factor are linearly independent. Applying annihilator slices shows every retained first input form lives in U⊗F² and each retained second input form in F²⊗V.

Choose a complementary physical input row space to U in the dual convention (respectively a complementary column space to V) and restrict the corresponding input to it. Then all n surviving terms are zero there. The inactive cohort, of cardinality 32−n, must independently compute the entire complementary row multiplication ⟨4−a,2,5⟩, respectively the complementary column multiplication ⟨4,2,5−b⟩. Thus if
    L(a,b) + max(L(4−a,5), L(4,5−b)) > 32,
equality at the original restriction is impossible and n ≥ L(a,b)+1. Zero-dimensional formats have L=0. This strengthening is contingent on full rank ≤32. Reaching the strengthened lower bound does not itself imply the original tight-factor confinement.

With the registered 4×2×4 lower 26, Yang's 3×2×b bounds and Shitov's 2×2×b bounds, the "+1" entries for (a,b) are (1,4),(1,5),(2,5),(3,5),(4,1),(4,2),(4,3),(4,4). For example every physical 4×2×4 output cut has ≥27 active terms, though this restricted tensor alone has rank 26. Equivalently, no physical rank-one output column ray can contain six terms in a rank-32 representation of full ⟨4,2,5⟩. Likewise every 3×2×5 physical row cut has ≥26 active terms, so physical rank-one row rays cannot have seven terms. More generally the supports across all complementary pairs of projected output charts cannot simultaneously be optimized in isolation.

Sources for the local lower bounds (all fields): https://arxiv.org/html/2609.14393v3 and https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-26-000064&version=1. Method and coefficients are private; no publication is implied.
