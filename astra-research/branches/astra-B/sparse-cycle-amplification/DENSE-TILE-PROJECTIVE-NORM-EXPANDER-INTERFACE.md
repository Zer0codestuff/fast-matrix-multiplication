# Deterministic norm-tile separator can itself be a spectral expander

Local corollary of DENSE-TILE-PROJECTIVE-NORM-DETERMINISTIC-SEPARATION.md (0b939a0d…). Use any supplied connected q_c-regular bipartite coarse graph G of second normalized singular value ≤ρ<1. Replace each edge by the binary-characteristic projective-norm tile H as in that proof, with **arbitrary and independent adversarial** left/right relabelings as desired. The resulting graph, normalized by q_c(B−1), has second singular value at most

    max{ρ, √B/(B−1)}.

Thus the deterministic width/B-count results and the scoped polynomial dense-call barrier can hold on connected, regular, expanding masks and are not an artifact of macros connected only through a sparse bottleneck. This statement does not require the gauges sampled and does not infer a better restricted lower from spectral mixing alone. No absolute novelty for the spectrum itself is claimed.

## 1. Binary tile spectrum directly

For K=F_B=F_{q^{T−1}} and tags i∈F_q^*, edge (a,i)→(x,N(a+x)/i) exists for a≠x. Analyze the real matrix over C for purposes of singular values only, not for the data circuit coefficients. Test right functions f(x,j)=ψ(x)χ(j), with ψ any additive character of K and χ any multiplicative character of F_q^*. Left output is

    ψ(a)·χ(i)^(-1) · Σ_{u∈K^*} ψ(u)χ(N(u)).

Here x=a+u in binary characteristic; in any sign convention the absolute values agree after a unitary permutation. The output basis ψ×χ^(-1) is orthogonal and permuted, so the moduli of the sums are the singular values. If neither character is trivial, χ∘N is nontrivial (N is onto), and the elementary Gauss sum squared absolute value is B: writing u/v=t,

    |G|²=Σ_{t∈K^*} χ(N(t)) Σ_{v∈K^*} ψ((t−1)v)
         =(B−1)−Σ_{t≠1} χ(N(t))=B.

With χ trivial and ψ nontrivial, value −1; with ψ trivial and χ nontrivial, zero; both trivial, B−1. This verifies the binary formulation directly, and the same character calculation is in [Szabó's projective norm-graph spectrum paper](https://page.mi.fu-berlin.de/szabo/PDF/spectrum.pdf) for its original odd-characteristic presentation. No use of Gauss computations in the arithmetic algorithm or new mathematical-foundation claim outside this combinatorial calculation is intended.

## 2. Arbitrary gauges preserve block subspaces

Split each real per-group vector into constant and mean-zero orthogonal parts, on both physical sides. Each dense block is either zero or a copy of the doubly (B−1)-regular H under left/right permutation matrices. Both subspaces are invariant in the respective directional sense. On group-constant vectors, the normalized full adjacency is exactly coarse normalized adjacency, using norm-preserving constant-group identifications. On mean-zero vectors y_J, each tile block sends y_J to a vector of norm ≤√B·||y_J||. Triangle inequality gives at left group I an upper bound √B Σ_{J∼I}||y_J||, and taking Euclidean norms over I proves full operator norm ≤√B q_c on that block subspace. This handles arbitrarily correlated relabelings across macro sharing vertices and does not use a graph cover relation. Divide by q_c(B−1) and take the maximum. All previous algorithms retain their exact actual outputs, B^β width, and deterministic Word RAM independent of the graph expander analysis.
