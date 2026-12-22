# D690. Tag-only distance amplification preserves strict ternarity over Z

Private. This gets the D685 square-root-crossing arity for **literal strict-ternary integer** formulas too. D685 encodes the whole computed feature linearly over the coefficient field, which cannot in general be interpreted at the same polynomial degree over Z. The fix is to encode **only the tag code**, before attaching the Boolean node monomials. Both fixed-level connectivity and reaching a first shared-factor reduction (also an exact reducing packet of ≤k if the replacements must stay strict ternary) are PSPACE-complete on ordinary N-square strict ternary schemes under arbitrary exact same-count replacements of at most k=floor(N^alpha) terms, for every fixed rational

    0<alpha<2/(1+log_2(27/4)) = 0.5326... .

The graph here uses literal coordinates, not arbitrary integer symmetry transformations that might leave the ternary alphabet. A positive route uses literal ternary two-product shears and, where applicable, the single merge. This is separate from the C887/D686 finite-field regime α<2.

## Encoding only the fixed tag

Choose E=GF(2^u) with size at least max(A,2k), A the number of global anchor tags, and distinct tag values g. At a fixed tag g write the degree<k polynomial

    P_g(z)=sum_{j=0}^{k-1} g^j z^j.

Let psi(g) be the concatenated **binary** coefficient expansion of evaluations P_g(z_1),...,P_g(z_(2k)) at distinct E-points (not the coordinates of the raw power vector). For any <=k distinct tags, a nonzero binary combination of their P_g is nonzero by Vandermonde on the initial k coefficients. It has at most k−1 roots, so evaluation has at least k+1 nonzero E-symbols and hence at least k+1 nonzero binary sites. The tag length is O(k log n), not O(k² log n).

Keep the C882 Boolean node feature phi(x) genuinely as 0/1-valued squarefree monomials of degree <=d with d=ceil(log2(k+2))−1, evaluated on ell=3d+1 bits. Its ≤k nonzero-node columns are independent over F2. Use psi(g) tensor phi(x). If a nonzero combination of ≤k distinct tag+node pairs is given, group by tag. At least one tag has a nonzero phi-combination by node independence. Select a node coordinate in which some group coefficient survives. Those coefficients combine at most k distinct tag vectors, so this block of the full feature has at least k+1 nonzero binary sites. Thus a physical projection removing any k sites still has all the needed columns independent. The usual one-spoilt-site property of coordinate anchors now gives separation with no repetitions.

Crucial distinction: **at a fixed tag g**, every actual physical feature coordinate is zero or one **ordinary squarefree monomial over Z** in the node bits. There is no linear encoding of a varying node coordinate over F2 and no reinterpretation of XOR as integer addition. Therefore the exact signed ell-cube sum of three factors is zero **over Z** (total degree≤3d<ell), the origin is the original anchor, and the 15/127/etc. replacement stays strict ternary by suppressing the one possible overlap in a coordinate anchor. For appropriate bulk-supported and other non-coordinate anchors select feature sites outside their supports. This is deterministic and polynomial in N: u=O(log N) and the tag field may be built by a polynomial search over irreducible polynomials at its polynomial cardinality.

## Literal transfer and budget

As in D684/D685, the node monomial dimension is O(k^gamma), gamma=log_2(27/4), so physical feature sites O(k^(1+gamma)log N)=o(N²) in the stated range. The stencil still has O(k³) nonzero nodes. Set N=(S+C)^p and compute k exactly from N. Encode the wired source with O(S k) marginal dimension and use the integrated C885 probe of O(k) new slots for first reduction; pack the core into a reserved row strip rather than a single row if necessary. Its physical support, the circuit, and stencil-site sets are disjoint. No quotient guards needed in the strict-ternary version.

For negative soundness one can reason directly over Q. The binary full-rank minor on each relevant punctured feature family remains nonzero over Q, so the exact integer column matrices give genuine independence there. The zero-mask span barriers and C881 literal packet lemma are field arguments, and the existing legal readout with neutral edges (the finite-field generalization works over Q as well) remains exact. This avoids inferring distinctness of binary summands just from nonzero ternary factors. The positive C885 ternary probe and known two-product shears remain unchanged. The null circuit can use the order-(k+1) Boolean monomials with the chosen distinguished unit node; weights remain signed and no tag encode of its varying node is required.

For comparison only, use any explicit exact strict-ternary reference family (e.g. recursive Strassen), together with its coordinate border and the sparse core compensation. The construction then has the same near-benchmark envelope as D685 with the strict-ternary reference exponent, not automatically omega_K. It does not imply a faster matrix multiplier, remove the no-count-increase condition, or infer a physically quotiented strict-integer path.

Primary dependencies C881/C882/C885/C887, D684/D685, and the pinned repo. New issue addressed: loss of integer low-degree structure under general linear distance coding. The tag-only construction resolves that exact issue; it does not prove integer versions of the finite-field Frobenius feature trick D686. No publication.
