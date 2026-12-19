# Optional refinement: batch the entire exponent window

The base theorem makes one weighted equality call per exponent level. The same modular data structure admits a weighted **interval** call, reducing that factor from W+1 to its square root in the dominant sparse-oracle term. This uses the integer exponent model and W+1 smaller than the selected prime, which holds in the ranges stated below. The base theorem does not depend on this refinement.

## Change to modular selection only

For an output with maximum M, write the triangle weight S=X+Y−M; the wanted band is S∈[−W,0]. In the notation of Alman–Vassilevska Williams Theorem 17, group each outer pair by the closing residue r=−M mod q. Keep the same disjoint chunks, middle pieces, and virtual labels (j,σ). Connect A to that label exactly when σ≡X+r+d (mod q) for some d∈[0,W], and B exactly when σ≡−Y. Here q is the trial prime, not the output accuracy parameter. The lopsided sparse oracle now detects an interval of congruences, rather than one congruence. Its dimensions and wanted-pair budget are unchanged; its runtime does not depend on row degree. Its two binary incidence matrices can still each be written in O(nD) word operations using a single residue-interval membership check per entry.

Choose trial primes q∈[√D/2,√D) with W+1<√D/2. Every true in-band triple is a modular hit for every q and contributes once, because no two d in [0,W] have the same residue. A wrong triple can hit only if q divides one of the W+1 nonzero integers S+d. Summing the divisor bound over d therefore bounds the average false positives by O(n³(W+1) log n/√D) for polynomially bounded weights. We can deterministically choose a minimizing prime as in the original proof. Their cyclic-product computation already returns the count for every residue; summing the requested window of these coefficients (using a cyclic prefix sum, or even scanning W+1 entries) adds less work than their existing prime-selection bound at the stated parameters.

Use D≈n^(1/18), and g≈√(W+1) D^0.0315; the source's g≤√D remains satisfied in the above W regime. Its sparse oracle calls cost O(n³g/D^0.063) and failed scans cost Õ(n³(W+1)/g). Both are Õ(n^2.99825 √(W+1)). The original instance-writing term O(n²Dg) is strictly smaller in this W range. Every outer pair occupies one residue chunk and the inner pieces remain disjoint. Thus a failed piece still owns a distinct false-positive triple. Successful scans until t=ceil(n^3/4) verified **in-band** witnesses per output cost at most n²t·O(√D/g). Each recorded witness carries its actual level d=M−X−Y. Light pairs have their entire signed histogram exactly.

## Dense interval recovery, without finding a pivot for each level

Greedy hit the dense lists as before, but each pair needs only **one** pivot j0 from anywhere in its window. For an assigned pair, its verified pivot has known level d0. For each chosen pivot, compute the weighted equality matrices for every integer δ∈[−W,W] using labels
     
    L_ij=X_ij−X_i,j0,     R_jk=Y_j0,k−Y_jk,     and test L_ij=R_jk+δ.
     
A matching term then has summed exponent M−d0+δ, so its contribution for level d is the matrix entry at δ=d0−d. No requirement of sharing the pivot level across outputs is needed: select the corresponding already computed equality entry locally. The total weighted cost is Õ(n^2.94 P (W+1)), as in W+1 separate dense weighted recoveries. Weight signs have no effect on incidence or the exact false-positive bound.

The combined accuracy algorithm thus takes
     
    Õ(n^2.99825 (b+√(W+1)) + n^2.94 P (W+1)),
     
where b is the exponent word bit count and P,W are the precision and interval width from the main theorem. It preserves Õ(n^2.99825) for polylog precision and yields Õ(n^2.99975) even through p≤n^0.003 accuracy bits. The interval oracle in the replay is again transparent, not the external sparse oracle. The bounded prime-length assumption, intersecting residue interval including wraparound, disjoint pieces, and dense shifted equality are checked explicitly.

The signed fixtures agree exactly with independent per-level weighted calls at 12, 53, 211 and 509 target accuracy bits. A dedicated adversarial modulus gives 12 modular-only triples and 12 distinct failed-piece scans when no cap stops the search; a second cap on the same input routes all four outputs through dense weighted pivots. These finite fixtures check the local reduction, not the runtime of the external lopsided oracle.
