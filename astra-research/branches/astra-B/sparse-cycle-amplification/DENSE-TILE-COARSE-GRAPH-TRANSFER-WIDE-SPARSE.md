# Replace every edge of an arbitrary coarse graph by one gauged tile

Local transfer theorem. This separates coarse graph topology from the selected-entry arithmetic. Given any finite simple bipartite graph G with F nonzero coarse edges, replace each vertex by BD physical vertices, and replace every coarse edge by one copy of the same B²D-edge local graph H, independently relabelable on both of its BD sides. There are exactly E=F B²D specified outputs. H is the connected D-lift of K_{B,B} as sampled before. Arbitrary coarse graphs (including irregular ones) are allowed. A physical vertex over coarse vertex v has degree **B deg_G(v)**, and connectedness of G implies connectedness of the replacement. No sheet partition, affine incidence, or particular regular regions of G are assumed. Outputs remain indexed by their actual physical endpoints; each is computed exactly once.

## 1. Independent arithmetic and comparator criteria

Write L=log₂ B, ell=log₂ D, n=2L+ell, c0=log₂(4/3), and let W be the maximum width. Choose even d, k=2^d, with W−1≤√k. Run the prior binary weight-enumerator signed tape on one H tile, and reuse its fixed linear-map coefficient matrices for **all** F coarse edges. Their inputs and routing addresses are related to physical labels by the edge's two arbitrary bijections; the matrices themselves are literally identical. The nominal extra ordered numerical product ratio at width w≤W is at most

    (w−1)/√k + w·2^(d−c0 L) + D w²·2^(d−c0 L).

Bad types use the classical terms, and the bank charges D² tag pairs across same-tile crossings, not D and not a bank for every requested output. The arithmetic result holds for *every* H and every assignment of gauges, no chance premise. All selected edges are owned uniquely by their coarse edge and canonical H edge.

Choose a dyadic computational batch 2^t≤F and allow at most one all-zero padded batch remainder, at cost ≤2F total columns; no paired products on dummy columns are needed. The three compact thin-work conditions are

    L−log₂ W                 > n²/(n+t)       (pregates),
    c0 L−d−2 log₂ W−ell       > n²/(n+t)       (bank),
    d/2−log₂ W               > d²/(n+t)       (shared decoder).

Here all log-aspects are fixed positive constants on a common scale, with fixed positive normalized inequality gaps, as in previous proofs. The padded shared-only columns can additionally use their own power-of-two ceiling; cost changes by at most factor two. These conditions give O(E) operations over every associative unital ring, using the same fixed-coefficient specialization of the pinned [Uznański Integral/Uniform thin theorem](https://raw.githubusercontent.com/izulin/thinmatmul/e922bf6c181bb0025560e58036aafc817cf1a327/main.tex). If batch dimension F is very long, split rather than apply compactness with unbounded aspect. Bounded signed integers use a word-sized power-of-two modulus and centered outputs. The arithmetic cost includes gauge gathers/scatters and raw bank accesses; none of those requires a field operation on combinatorial labels.

For the comparator two separate envelopes are available:

1. **Every relabeling, bounded degree coarse transfer.** The one H sampled before conditioning obeys the hypergeometric rectangle envelope on its local sides, simultaneously for w≤W, with high probability. Its parameters are D and 2n₀ (n₀=BD); conditioning on connectedness changes the failure bound by at most two. This statement remains true under **every** bijection in each coarse edge. In a physical rectangle A×B' set a_I and b_J to its local sizes. Sum tile products using Σ_{(I,J)∈G}a_I b_J≤|A||B'|; sum local linear terms using Σ_{(I,J)∈G}(a_I+b_J)≤Δ(|A|+|B'|) for maximum coarse degree Δ. This gives on the same physical set, for any choice of gauges including adversarial after seeing H,

       e(A,B') ≤ [|A||B'|/w + 8 Δ(|A|+|B'|) ln(2n₀)] / ln(1+D/w).

   There is no union bound over the possibly enormous number of coarse matrices. This proves Ω(Ew/Δ) dense-call price whenever ln(D/W)≥c ln n₀ for a fixed c>0. More generally the precise lower factor is Ω(Ew · ln(1+D/w)/(1+Δ ln(2n₀))) in addition to Ω(E).
2. **Independent relabelings, arbitrary coarse degree.** If ell/log(L+ell)→∞, the aggregate-moment proof supplies H with p=D^(−1+ε/2) for fixed ε>0. Then all live tiles have independent gauge counts conditional on H, and

       E[(1+1/(p w))^X | H]
             ≤ exp(Σ_{(I,J)∈G} a_I b_J / w) ≤ exp(|A||B'|/w).

   The same global union bound gives the preceding envelope with Δ ln(2n₀) replaced by ln(N_L+N_R), and denominator ln(1+D^(1−ε/2)/w). This proves Ω_ε(Ew · ell/log₂(N_L+N_R)) for w≤D^(1−ε). Conditioning on or fixing G is harmless: only its existing pairs get fresh gauges, and G may be chosen before the gauges with no regularity or full macro-pair count assumption. For the probability estimate the connected H sampler is independent of the chosen G, or the choice of G can depend on H subject to the same size. This does not claim simultaneous over all possible independently gauged coarse graphs.

In each case the conversion is the same coordinate-preserving physical-call charge: for support sizes a,b and dense inner lane count u, its flattenings cost ≥max(ab,au,bu) and useful per-edge capacity ≤min(w,u). Summing those capacities must cover Ew required units. Calls may cover unrequested cells and share linear outputs. This argument does not bound calls that mix several distinct physical vertices into one virtual vertex prior to multiplication.

## 2. A concrete sparse regime with high width, no fixed global topology

Set Q=2^m and target N=2^(m+s) vertices per side, where s≥C_β m for a sufficiently large constant depending on β. Let q=2^j≥2 be any fixed design degree, B=Q/q. Use any connected simple q-regular bipartite coarse graph G on M=N/(BD) groups per side, supplied as a list, or the simple union of q successive cyclic shifts with shifts 0,1 supplying connectedness. Then its replaced mask has degree Q and E=NQ regardless of that list. Choose any

    β < c0/5 = .0830074998…,

and a fixed δ>0 with 5β+3δ<c0. Choose ell=floor((β+δ)m), d=2floor((β+δ)m), W=floor(2^(β m)). The bank deficit is (c0−5β−3δ)m−O(1), the shared deficit δm−O(1), and the pregate deficit (1−β)m−O(1). Since log₂ F=log₂(Mq)=s−ell+2j, choose a fixed large batch scale t=C'_β m+O(1) ≤log₂F such that n²/(n+t) and d²/(n+t) are below half their respective deficits. That is simply possible by taking C'_β large (finite, fixed with β). It covers all possible s≥C_β m including s/m→∞, because batching is done at fixed t, not at an unbounded aspect. All exact circuit conditions hold. There is a fixed η_β>0 with

    work O_β(E),   paired products E+O_β(E Q^−η_β),   width w≤Q^β.

The local rectangle event yields Ω_β,q(Ew) even with arbitrary gauges on all coarse edges, since q is fixed and ln(D/W)≥δ m−O(1). Separate dot products give the matching comparator upper order. This improves the previous .002 exponent in the *very sparse* regime only; the log-aspect bound depends on β and the regime, so it is not a continuous width assertion at moderate s/m.

Sampling H and testing connectivity takes expected O(B²D). Gauge lists consume O(FBD)=O(E/B) word entries; they may be freely supplied instead of sampled. Coarse adjacency needs O(F) entries. Matrix/tape setup can use a fixed finite-field presentation, exact code enumeration and one fixed template; concrete local replay procedure from the previous note costs poly(m)2^{O(m)} and its exponent can be bounded independently of s (for this regime choose C_β sufficiently large). Compile the fixed maps at the chosen batch and evaluate all batches by the same uniform primary gate generators. There is no required query for judging the sampled rectangle event. Word-time cost always O_β(E) for bounded integer data at field/ring sizes as before. A packed all-integer/field speedup cannot promise O(E r/log N) with unrestricted explicitly supplied gauges when log N grows too large relative to B; the list alone can then exceed the packed budget. We claim no such general packing extension here.

The scientific increment is an existential sharp comparator that survives arbitrary coarse structure and arbitrary (not just periodic or randomly generated) distinct tile gauges in the bounded-degree regime, while retaining one linear template and much wider widths. The signed tape and moment proof are inherited from earlier branch work. Comparators remain model-specific; all primary references and broader limits in the previous notes apply.
