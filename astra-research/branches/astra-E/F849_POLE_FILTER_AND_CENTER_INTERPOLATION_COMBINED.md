# F849. Short-head pole filtration: at least t bad terms in any proposed low-pole correction

Private quantitative rank condition extending F847/F848, not a full width lower. In a genuine length-3t saturated even-width arc keep the primitive short factors a_i and pole orders P_i=-val η_i. Write A_R for the integral short lattice. For an integer c≥0 define

    L(c)=A_R + sum_j ε^(c−P_j) R a_j   inside A_K.

If the scalar-normalized short perturbation preserving the exact target to error O(ε^m) has det a_i valuation u_i≥m (u_i=+∞ allowed), fix any integer d with 0≤d<m. Every term with finite u_i and primitive a_i as an element of L(d+u_i) is called good; terms with a_i already rank one (u_i=∞) are also good. Then there are at least t bad terms. All estimates are over the DVR after scalar extensions preserving the calculations. For example, with u_i≥m and P=2m choose c=2m−1. Then at least t of the 3t short heads lie in the projective span of the λ=2m maximal-pole short heads. Indeed ε L(2m−1) reduces to the linear span of those heads, and L increases as c decreases. This is most informative when the maximal-pole heads span a proper short subspace; no assumption of generic first-head position is made.

## Refined weighted contraction

Primitivity in L(c) is exactly the existence of an R-linear dual functional X integral on L(c) with a_i(X) a unit. Such X is an integral physical short test and every coefficient η_j a_j(X) has valuation≥−c. Also, if c<P_i then a_i lies in εL(c) by construction, so a good finite term has c≥P_i. Test the actual approximating slice on every fixed physical Y b_i as in F826. All j≠i overlaps have val≥m; isolating the i contribution and using regularity of the slice gives

    val S_ii ≥ P_i + min(0,m−c).

For the good finite terms choose c_i=d+u_i≥m and replace b_i by b_i^w=ε^(c_i−P_i) b_i. Its exponent is nonnegative. The displayed exact self-overlap bound gives val ⟨b_i^w,c_i⟩≥m (on the right the symbol means the c FACTOR, not the numerical cutoff), and the other width pair contractions still have valuation at least m due F826. These facts are independent of whether the largest scalar pole exceeds 2m. An allowed small short shear changes the normalized short lattice and det values but not the original long overlap or the integral approximation; hence it is legitimate to compute L on the sheared data.

## Rank consequence

Choose a bounded physical gauge so all pivot short entries a11 are units. For the good finite terms, their rank-one correction has coefficient η_i det(a_i)/a_i,11 times b_i, which equals ε^(-d) times a unit times the weighted b_i^w. Thus the same D_good factorization as F847 gives val D_good^s≥(s−1)m−s d. Exact rank-one terms contribute no correction. The word argument of F847 shows I+E−D_good invertible. The full rank-one substitution is again rank≤3t, and differs only by one cross rank-one matrix per bad term. Therefore ≥t bad terms are necessary.

When no short perturbation is used, u_i≥m by F847 and the specialization at c=2m−1 is valid because L(d+u_i)⊂L(2m−1) for d=m−1. For example over an algebraically closed field with all short heads in general linear position, P=2m then requires at least four maximal-pole terms if t≥4: a span of at most three such heads contains no others. That illustrative extra hypothesis is not available in the Borel-coalesced chart. A large P and coincident heads evade this test.
