# Nested rank releases for common-factor pairs

Over Q, fix an exact outer decomposition and the same normalized first factor A for two outer slots. In the grouped third axis, fix a basis G and dual basis G⁻¹ of p outer coordinates, with positive physical block widths w₁ ≥ ⋯ ≥ wₚ. The first and second axes may have arbitrary positive widths and fixed gauges.

For S ⊆ {1,…,p}, let X_S=G[:,S] and Y_S=G⁻¹[S,:]. Let B_i, C_i be the remaining outer term matrices and h_i their first-factor normalizations. Form the dyadic channel coefficient matrix

D_g(S) = Σ_{i∈g} h_i vec(B_i X_S) vec(Y_S C_i)ᵀ.

This matrix has both directions projected to S. Physical first/second axis trimming acts separately on both sides of D_g(S), so a rank factorization of D_g(S) is valid uniformly for all surviving rows and inner coordinates. Terms cropped by different effective first/second extents cause no complication: the common first factor vanishes beyond its common support bound, and otherwise a smaller effective extent is due to the other factor already vanishing there. The coefficient matrices can instead be flattened with the full physical masks, which can only lower the rank further.

For any physical column offset q, only block indices S_q={j : q<w_j} exist. Its grouped local channels can be replaced by exactly rank(D_g(S_q)) channels. Distinct offsets use separate virtual columns of the same matrix product and scatter back independently. This is valid for noncommutative inputs with central scalar coefficients: no product order is exchanged.

For nested prefixes S_s={1,…,s}, both factor spaces are projected when passing from s+1 to s. Thus ρ_g(s)=rank(D_g(S_s)) is nondecreasing. Over a pair it is at most 2. If a and b are the first prefix sizes reaching ranks 1 and 2, the total grouped width is

Σ_s (w_s−w_{s+1})ρ_g(s) = w_a + w_b,   w_{p+1}=0,

where a missing rank contributes 0. Larger groups similarly have a multiset of rank releases. The ordinary activation model replaces rank of the sum by the count of separately nonzero dyads, another monotone profile; the new price comparison uses precisely the same outer basis, widths and standard exact leaf palette. If a previously priced leaf has an unrelated partial support bound, it must be audited separately rather than fed into the full-MM price table.

A full Gram/determinant or generic claim for all gauges is not used. Given a fixed basis, all 2^p subsets can be checked exactly, after which all coordinate permutations induce finite paths. Width optimization for a specified path uses ordinary exact integer leaf prices. Attached runs must report their exact basis/permutation/width scope; this note alone proves only the admissibility and width formula.
