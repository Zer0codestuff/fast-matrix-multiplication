# Deterministic sharp coarse-graph transfer when the coarse array pays exhaustive setup

Local addendum, independent of the polynomial-size norm tile result. Under DENSE-TILE-COARSE-GRAPH-TRANSFER-WIDE-SPARSE.md §2, replace random H by a deterministically constructed connected seed satisfying its sharp local rectangle envelope, if the number F of supplied coarse edges is at least exp(C B D) for a sufficiently large absolute C. Same w≤B^β for any fixed β<log₂(4/3)/5, O(E) all-ring and deterministic O(E) bounded-integer time, E+O(E B^-η) paired products, Ω(Ew) restricted physical dense-call cost for any fixed-degree coarse skeleton and any gauges. The exponentially large coarse graph assumption is **essential to this setup proof**. For ordinary polynomial-size F the random sharp theorem or the deterministic weaker norm theorem, not this result, applies.

## Exact selection of the one local seed

Put n₀=BD, choose W the maximum integer width to support, and z=1+floor(D/W)>1. In the complete projected base choose a simple 4-cycle, set its three permutations to identity and its fourth to a full cyclic permutation of the D tags. The associated holonomy is transitive, so any choices for all remaining base edges complete a connected lift. Omit these four fixed base keys in the potential. Each is a matching and contributes ≤min(a,b) to any physical rectangle of local sizes a,b. No conditional probability of a shared cycle event is needed.

Under uniform independent permutations on the unassigned base keys let X_R count a local rectangle R's edges excluding the four fixed keys, and set

    Φ = Σ_{R: a,b≥1} z^(X_R) / [3^ceil(ab/W) (2 n₀)^(8(a+b))].

Its expectation <1. Indeed the standard hypergeometric factorial-moment argument for each residual permutation gives E z^(X_R)≤exp(ab(z−1)/D)≤exp(ab/W)≤3^ceil(ab/W). Sum at most n₀^(a+b) rectangles of sizes a,b and a geometric tail. Fix image entries of each remaining permutation one at a time: for each allowed choice compute the exact conditional expectation of Φ and choose a minimizer. Uniform completion of the partial permutation makes the current expectation the arithmetic mean of the candidate values, so it never increases.

Compute the conditional expectation exactly. For a partial base permutation and R, its already-set hits are fixed. Among r unmatched tags per side, the future hits with R's remaining selected left and remaining selected right tags are hypergeometric. Calculate its integer z-MGF with the usual binomial finite sum; the same number is a rational with denominator dividing r! (enumerate uniform permutations conceptually, not in computation). Product across the independent residual base keys gives the rectangle numerator. A single common denominator for all rectangle contributions can be taken as

    3^ceil(n₀²/W) · (2n₀)^(16 n₀) · ∏_base_keys r_k!.

Its bit length and all numerator bit lengths per partial state are polynomial in n₀. There are fewer than 4^n₀ rectangles, at most B² D decisions and D candidates per decision, and polynomial exact arithmetic per rectangle. Hence the total uniform construction is 2^{O(n₀)} time, dominated by E=F B²D under the stated promise. This never requires enumerating all candidate local graphs. It is the same conditional-expectation tool as the earlier affine ultra-sparse selection, but applies to a single wide tile with no field geometry or explicit full-holonomy conditional expectation.

At the last stage Φ<1, so each rectangle obeys

    X_R ln z ≤ (ab/W+1) ln 3 + 8(a+b) ln(2n₀).

Adding the four omitted matchings changes the linear term by only O(a+b)·ln z. Since ln z=Ω(ln(D/W))=Ω_β(log B) on the width margin in the sparse coarse theorem, this is its required local envelope up to absolute constants. It suffices to use this single threshold W for all w≤W because ab/W≤ab/w. Sum over the bounded-degree coarse graph as before; no macro assignments or gauge choices enter the expensive construction and all are compatible. Mathematical arithmetic exactness and paired count are as in the original coarse transfer. This is the deterministic version of the sharper restricted comparison in an explicitly much more sparse range, not a way to derandomize all sizes.
