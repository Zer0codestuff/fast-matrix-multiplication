# D686. Difference-Vandermonde stencils: near-quadratic packets in the true quotient

Private. This supersedes the finite-field arity bounds of D684/D685, not their strict-ternary versions. Fix an arbitrary finite field K of characteristic p. For fixed rational alpha, put k=floor(n^alpha) on ordinary n-square decompositions. With exact arbitrary constant-count replacements of at most k rank-one terms:

- **Connectivity in the standard physical matrix-multiplication symmetry quotient is PSPACE-complete for every 0<alpha<2.**
- **Reachability of the first ordinary shared-factor reduction is PSPACE-complete for every 0<alpha<1.** The positive path is by ordinary two-product shears and a single two-to-one merge.

This allows packets of n^(2−delta) products in the connectivity theorem for any fixed 0<delta<2; the proof does not cover an exactly quadratic allowance. The input tapes at growing k are not claimed to have exponent omega_K. For any fixed eps>0 one may use the count envelopes in §4. Coefficients and all intermediate states are over the original K; auxiliary extensions are only an encoding/compilation tool. No hardness assertion for cryptographic problems is involved.

## 1. One field-linear feature jointly coding tag and node

Take a fixed prime-field coordinate box F_p^ell for stencil nodes. Let
```
d = max { p-adic digit-sum(j) : 1 <= j <= 2k−1 },
ell = floor(3d/(p−1)) + 1 .
```
Then ell(p−1)>3d and p^ell=O_p(k³). Let A be a polynomial upper bound on the number of anchor tags; choose a>=ceil(log_p A). In a sufficiently small finite extension E of K, fix a set of a+ell independent F_p basis directions. Label every anchor g by distinct a(g) in the first a-dimensional coordinate subspace and every node x by b(x) in the remaining ell-dimensional coordinate subspace. The map (g,x) -> z(g,x)=a(g)+b(x) is injective, including nodes with x=0, and no nonzero node collides with any anchor.

Use the E-vector of length 2k−1
```
Phi(g,x) = (z(g,x)^j − a(g)^j)_(j=1,...,2k−1).
```
Expand its coordinates over a K-basis of E. This is a joint tag-node feature, not a tensor product of independent tag and node columns. It vanishes when x=0. Any t<=k distinct nonzero-node pairs have independent columns: a putative relation among them is a weighted combination of at most t nodes and t corresponding anchors after regrouping anchor weights. The weight of anchor a(g) is minus the sum of weights of used nodes of tag g. Moment j=0 therefore vanishes automatically, while j=1..2k−1 vanish by hypothesis. All z nodes are distinct and disjoint from all anchors. The ordinary Vandermonde matrix on their at most 2k distinct E-points forces every weight to vanish. This proof even gives independence over E for the unexpanded features, hence also over K.

For each fixed tag a(g) and node x in the prime-field box, z(g,x)^(p^r) is affine-linear in the prime-field coordinates x under Frobenius. Writing j in base p as j=Σ_j j_r p^r, coordinate z(g,x)^j is consequently a polynomial of total degree ≤Σ_r j_r≤d *as a function on F_p^ell*. No ring or integer lifting assertion is used at this step. Expansion over K and the distance encoder below are K-linear and do not increase that degree.

Given A polynomial in n, E/K may be taken of degree O(log n) with |E| polynomial in n. Thus the raw feature has O(k log n) K-coordinates. Both extension and Vandermonde tabulations are computable deterministically in polynomial time; brute search for an irreducible polynomial suffices at polynomial extension cardinality. The final artifacts only use K-valued coordinates.

## 2. Cube exactness and linear distance coating

Use D685's systematic linear low-distance encoder, now with raw length O(k log n). The encoded feature retains the same length order and every nonzero encoded vector has at least k+1 nonzero K sites. This absorbs the at most k anchor offsets/suppressions in any allowed packet. Choosing feature sites outside core/circuit/guard supports and all bulk anchor supports is as in D685. Ordinary single-coordinate boundary anchors have at most one spoilt feature site.

An anchored rank-one product is represented as the negative sum of all the nonzero-node products, with each leg factor equal to its anchor factor plus the mapped encoded feature. Proof: each tensor coefficient is a polynomial of total degree at most 3d<ell(p−1). In each monomial some coordinate exponent is below p−1, so that monomial sums to zero over F_p^ell. This follows also for exponent 0, where the sum of the constant over that coordinate is p=0 in K. The full grid sum is therefore zero, and its origin term is the original anchor. The same proof gives a zero circuit when no anchor factor is added and the feature is sent to arbitrary K-linear maps in the three legs. The stencil term count is p^ell−1=O_p(k³). The essential distinction from D685 is the linear-in-k feature length rather than k^(1+gamma), with no asymptotic increase in number of products per coated anchor. For exact zero padding in *every* characteristic, use two grids at the **same** dimension ell: one node box passes through b=0 and omits that zero product (p^ell−1 terms); a second is an affine translate not containing b=0 in an extra prime-field coordinate (p^ell terms, all nonzero). The same summed affine polynomial proves its literal zero identity. Use disjoint tags globally and extend the injection by this one extra coordinate. These two sizes are consecutive, so independent pinned copies give any integer surplus at least (p^ell−1)(p^ell−2)=O_p(k^6). This is an optional exact-level guarantee with the explicit surplus; at large alpha the surplus is not asserted negligible compared with the §4 count.

## 3. Use in the two proofs and arity calibration

For a fixed rational alpha, choose n=max(n0,S)^c where S is the source input length and c is a fixed sufficiently large integer, and **define** k=floor(n^alpha) via exact integer arithmetic. This direct calibration is essential when alpha>=1: rounding n from k need not keep the same arity. In connectivity an ordinary high-girth wired copy has marginal dimensions and sparse anchor count O(S k). For first reduction replicate L odd>k copies, giving O(S k²). The core injection therefore fits into duplicated row strips in n×n under the respective sufficient inequalities

    alpha+1/c < 2      (connectivity),
    2 alpha+1/c < 2    (first reduction).

These can hold for every alpha<2 or alpha<1 respectively. This supplies polynomial-size output and makes the designated core factor ranks o(n). The choice of arity is exact, not a block against fewer moves than the decision problem actually permits. The O(k log n) stencil site requirement is o(n²) in both ranges. 

Connectivity uses the original twelve D684/D685 guards with the band-sparse matrices and duplicated row bands spaced by more than twelve. This ensures guards are independent modulo core. Projecting onto feature sites and using k-wise independence and encoded distance forces all coated terms in a packet to remain literal by C881. Non-guard ranks are kept below guard ranks as before, so the endpoint of a lifted orbit path has the literal designated target. The high-girth projection makes every allowed packet change legal source wires. Membership is finite-state PSPACE over the explicit scheme.

For first reduction use D683's replicated span barriers without modification. For the zero circuit take any one tag and change feature-space coordinates by an invertible linear map so that the single nonzero feature Phi(g,e_1) is the first coordinate vector. Inject that direction into the special A/B trigger factors, and all other coordinates into disjoint exterior sites, analogously to the monomial-coordinate assignment in D683. The feature independence ensures any selected nontrivial circuit combination projecting to zero there is a nonzero multiple of the corresponding trigger. The span barriers exclude it modulo any negative selected core part. The C map is entirely exterior. The signed circuit sum remains zero by §2 because all maps are linear. At positive activation successive four-shear aggregation gives the special product and merge. There is no orbit guard cost or issue for the invariant one-endpoint predicate. This proof does not infer reachability of arbitrary many-to-fewer reductions outside the published shared-factor definition.

## 4. Explicit count envelope and limits

Reserve qmargin=O(1 + [k log n + S k^j]/n) rows/columns, including the fixed 40 margin, with j=1 for connectivity and j=2 for first reduction. This fits the core, features, optional circuit, and guards with disjoint sites. Use a known exact background on the (n−qmargin)-square of O(n^(omega_K+eps)) products, plus only the coordinate border O(qmargin n²), sparse core compensation, and constant guard half-anchors. Apply the O(k³) coating to all these anchors. The final bound is

    O(n^(omega_K+eps+3 alpha) + n^(1+(3+j) alpha+1/c)
      + n^(1+4 alpha) log n).

One may make 1/c arbitrarily small without reducing the chosen alpha. Classical background suffices for PSPACE-hardness independent of any faster base algorithm; the bound then uses its corresponding count. The strict-ternary integer versions still use D684's integer Boolean cube construction, not this field-linear Frobenius identity. Alpha either at its endpoint, or outside the range, is not asserted. Higher arity is not the same as smaller rank, a faster multiplication routine, or the complexity of rank search under arbitrary temporary increases.

Main dependencies: C881 (literal separation/high-girth), C882 (growing packet calibration), D683 (replicated first-reduction triggers), D685 (elementary linear distance encoder), the parallel C883/C886 finite-field coating track (independent overlap, compare its more efficient single-source C885 probe), [Kauers–Moosbauer standard quotient and reduction semantics](https://arxiv.org/abs/2212.01175), [Hearn–Demaine source NCL](https://erikdemaine.org/papers/NCL_TCS/paper.pdf), and the pinned repo. The difference-Vandermonde/Frobenius coating is the new part; no priority or publication claim is implied.
