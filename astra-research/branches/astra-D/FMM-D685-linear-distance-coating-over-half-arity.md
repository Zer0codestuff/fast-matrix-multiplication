# D685. Exact polynomial packet hardness above the square-root arity

Private follow-up to D684. For **every fixed finite field K**, both fixed-level connectivity in the standard physical matrix-multiplication symmetry quotient and reaching an ordinary shared-factor first reduction remain PSPACE-complete on explicit exact square schemes with arbitrary constant-count replacements of at most floor(n^alpha) products for fixed rational

    0 < alpha < 2/(1+log_2(27/4)) = 0.5326... .

The upper endpoint is strict. The new ingredient is an efficient deterministic field-linear small-distance code to avoid C882's k+1 coordinate copies. The proof does not transfer this particular improvement to strict ternary integers: the smaller D684 range remains there.

## Field-linear offset protection without k-fold repetition

Let k=floor(n^alpha), d=ceil(log2(k+2))−1, ell=3d+1 and gamma=3H_2(1/3)=log_2(27/4) as in D684. Before offset protection, all tag-node features form a K-linear coordinate vector of length

    D0 = O(k^(1+gamma) log n):

the Vandermonde tag has O(k log n) coordinates over K and the degree-d node feature has O(k^gamma). Any at most k distinct columns are independent as in C881/C882. We want every nonzero linear combination to remain visible after at most k arbitrary coordinate offsets.

Write q=|K|, choose u=ceil(log_q(D0+k+1)), and pass to a degree-u finite extension E of K. We use this extension *only to construct the fixed linear encoder*, not as a coefficient field of the matrix-multiplication artifacts. Pack the D0 coordinates in a fixed K-basis into r=ceil(D0/u) symbols of E, padding with zero. Select r+k distinct evaluation points in E. Interpolate the unique degree<r polynomial taking the packed symbols as values at the first r points, and append its remaining k evaluations. A nonzero word has at least k+1 nonzero E-symbols by the elementary degree/root bound. Expanding every symbol into its K basis gives a nonzero vector with at least k+1 nonzero physical K coordinates and length

    u(r+k) <= D0 + u(k+1) = O(k^(1+gamma) log n).

This is a fixed K-linear map on the original node features. It leaves their degree at most d in the Boolean node bits, so signed finite difference over ell>3d bits remains an exact rank-one coating over K. The usual possible single spoiled coordinate per coordinate anchor gives at most k changed coordinates in a k-packet; the new distance guarantees that any nonzero projected combination survives. For noncoordinate bulk anchors and split guard anchors use disjoint feature sites as in D684. Strict-ternary integer tables cannot in general interpret the K-valued encoder with the same low degree over Z, so the new theorem is only over finite fields.

Choose a degree-u irreducible polynomial deterministically by exhaustive search plus an exact irreducibility test; since q^u=O_q(D0+k) and K is fixed this is polynomial in n. The interpolation at O(D0/u+k) specified distinct points is explicit polynomial-time linear algebra. No randomness, asymptotic code theorem, or hardness assumption about constructing codes is needed.

## Core packing beyond a single row

Use k=max(k0,S³) for source length S and n=ceil(k^(1/alpha)), so k<=n^alpha<k+1 just as before. D683's wired and replicated core has each coordinate dimension O(S k²)=O(k^(7/3)). This is o(n²) because 7/3<1+gamma and alpha<2/(1+gamma). Pack a core factor into h=O(1+S k²/n) physical rows, indexing coordinates by rows and columns. Duplicate that small strip in a disjoint row band, pairing each old row i with row i+h+13. No pair of distinct old coordinates occupies the same physical cell. A nonzero column in an embedded core factor has a pair of rows more than twelve apart, so cannot be any nonzero column of a guard combination supported within bandwidth six. This is the only purpose of duplicating the core: ordinary coordinate injections suffice in the first-reduction problem (no guards). Sparse tensor anchors increase by at most 2³, hence still O(S k²). The core factors have whole-matrix rank at most 2h=o(n), outside the guard ranks near n. The embedded core, optional circuit, and stencil features occupy disjoint site sets within the same qmargin=O(1+(D0+S k²)/n) reserved row/column margin, with the extra constant 40 unused gap as in D684. Since D0 dominates the core size, qmargin=O(1+k^(1+gamma) log n/n), and qmargin=o(n). A non-zero core vector multiply "saturated" within some marginal doesn't change any support or count proof: all projected core factors continue to be in this injected subspace by literal packet separation.

## Transfer and count

The D684 guards are unmodified and linearly independent modulo the new core by the bandwidth argument. Their compensation factors are split by row halves, and every coated bulk factor has rank at most n-qmargin+t<=n−40, where t is the number of feature-only rows. All non-guards thus have rank outside the labelled guard band. Projection to feature sites plus the new distance property pins the exterior atoms for any allowed packet by C881. Guard ranks and projective identities give physical orbit fixation; for reaching a reduction no guards are required, and the D683 span-resilient circuit is unchanged. The optional circuit exterior sites lie outside the core and feature site sets. L copies, and the initially outward first selected segment of a subdivided wire, keep the same exact semantics at growing k. All explicit construction sizes and finite PSPACE membership remain polynomial. This yields exactly the stated two decision problems.

Coating costs O(k³) terms per original anchor. Use a fast exact bulk on side n−qmargin and a coordinate border of O(qmargin n²) terms. The final count is

    O(n^(omega_K+eps+3 alpha) + n^(1+(4+gamma) alpha) log n),

not O(n^(omega_K+eps)) for growing k. Direct prescribed polynomial level padding by globally tagged zero circuits can be included as in D684; it adds no asymptotic slack beyond the given count envelope. No assertion about a particular canonical scheme's component, a temporary increase of rank, unrestricted multi-product reductions, or an improvement to omega follows.

D685 is separate from the literature claim: its elementary deterministic Reed–Solomon-style encoder is classical. Novelty, if independently confirmed, is its use to retain exact typed stencil degree and improve growing packet arity for both finite-field matrix multiplication search problems. Dependencies: C881/C882, D683/D684, [Kauers–Moosbauer](https://arxiv.org/abs/2212.01175), [Hearn–Demaine NCL](https://erikdemaine.org/papers/NCL_TCS/paper.pdf). No publication.
