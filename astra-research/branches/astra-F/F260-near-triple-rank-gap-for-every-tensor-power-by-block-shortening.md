# F260 — Near-triple field rank gap on every power by coordinate shortening

**Uniform theorem.** Let q be any prime power, let A be the product ∏ᵢ F_(q^{dᵢ}), and let N=Σᵢdᵢ. For any integers 0≤tᵢ≤dᵢ, its exact multiplication rank over F_q satisfies

    R_q(A) ≥ ceil[ N − Σᵢtᵢ + (q/(q−1)) Σᵢ dᵢ(1−q^(−tᵢ)) ].

In particular for any s, with all dᵢ=d and q=2, the bound is R₂(A) ≥ ceil[(3−t/d−2^(1−t))·ds] for each 0≤t≤d. It applies to arbitrary mixed tapes, not just direct sums of tapes. The lower never exceeds 3N in the binary case, and it can be weaker than F250 at small d.

For the single explicitly specified 0/1 d=7590 seed T of F254, with m=1, **every** h≥1 has

    R_F2(T^⊗h) ≥ ceil[(46602541/15544320)·7590^h] > 2.998·7590^h,
    R_R(T^⊗h) = R_C(T^⊗h) = 7590^h.

Thus this improves F258/F259 both in ratio and quantifier (all powers, base included), without asymptotic coding bounds. Both asymptotic ranks are 7590, and both geometric border ranks of T^⊗h are 7590^h; this is a separation of exact ranks, not their h-th root or unrestricted matrix-multiplication rank.

## Proof

Write a length-r tape as the sum of products of linear forms ℓ_j(x), m_j(y) with output vectors w_j. The ℓ_j span A*: otherwise some nonzero x annihilates all of them, contradicting x·1=x. Fix N linearly independent ℓ_j, with dual basis b_1,…,b_N in A: ℓ_j(b_k)=δ_jk on that bank. Let πᵢ project onto the i-th field in A. The images πᵢ(b_k) span that whole dᵢ-dimensional vector space. For each i choose tᵢ indices Jᵢ with independent images in component i. Let J=⋃ᵢ Jᵢ and X=span{b_k:k∈J}. Then |J|≤Σᵢtᵢ; no independence between the index choices is required, and overlaps only help.

Restrict x to X. The other N−|J| distinct tape slots vanish identically, since their selected dual coordinate is zero. For x uniform in X, each of the at most r−N+|J| remaining linear forms is nonzero with probability 0 or exactly 1−1/q. On the other hand, for fixed x, the rank of y↦xy is

    Σᵢ dᵢ · 1{πᵢ(x) ≠ 0},

because multiplication by a nonzero element of a field is invertible, independently on each block. This rank is at most the number of active tape slots, whose contributions are rank ≤1. The i-th component of uniform x is uniform on the linear image πᵢ(X), of dimension at least tᵢ. Taking expectations gives

    Σᵢ dᵢ(1−q^(−tᵢ)) ≤ E rank(y↦xy) ≤ (1−1/q)(r−N+|J|).

Rearrange and use |J|≤Σᵢtᵢ. In particular neither independence of the component projections nor any tensor direct-sum conjecture is used. Setting X=0 or tᵢ=0 causes no exception.

## Fixed-coefficient application and unequal-degree scope

Over F₂ the m=1 tensor from F254 is multiplication of E=F_(2^d), using invertible basis changes. The true tensor algebra power is E^⊗h≅E^{d^(h−1)} by the finite Galois decomposition and distribution over direct products. Therefore use s=d^(h−1), N=ds=d^h. On the real side the same fixed coefficient tensor is the d-term diagonal tensor, so powers have rank exactly d^h by flattening. For d=7590, choose t=13 and use exact arithmetic in the replay. Other 0/1 degrees available in F254 are 30 (ratio 133/48) and 330 (41801/14080). For unrestricted integer probe coefficients, F252 gives binary-irreducible/real-split families with d arbitrarily large; t=ceil(log₂ d) makes the ratio lower tend to 3, uniformly over h. No unbounded-degree assertion for the fixed 0/1 construction.

For unequal field degrees, the displayed theorem allows independent tᵢ. It is not a bound for full matrix multiplication, for arbitrary algebra multiplication with zero divisors inside a component, or automatically for the m>1 probe dot product. The foundational observation that the first bank spans the input uses the unit; more generally the same coordinate argument applies to a concise tensor whose slice ranks dominate a weighted support function.

## Prior art / replay

Prior art includes Shpilka, *Lower Bounds for Matrix Product*, [arXiv:cs/0201001](https://arxiv.org/abs/cs/0201001), whose Lemma 3 also compresses a basis of forms to few free coordinates, using polynomial nonvanishing rather than the present per-component pivot union. His ~3n² bound is for ordinary matrix multiplication, not the rank gap of these fixed probe powers. Ballet et al., *On the tensor rank of multiplication in finite extensions of finite fields and related issues in algebraic geometry* [Russian Mathematical Surveys](https://www.mathnet.ru/links/4e57909500c77affedcfb29ed8042ff6/rm9928_eng.pdf), survey a stronger one-field lower ratio ≥3.52 asymptotically in d, from Brockett/Brown/Dobkin. This does not directly give the same coefficient for s identical fields in a direct product; direct-sum rank additivity is not assumed here. Generic shortening/averaging are prior methods and an exhaustive priority search of the product-field specialization has not been completed.

python3 f260-replay/check_block_restriction.py checks 160 explicit basis/block cases (binary, q=3, q=5; equal and unequal dimensions), enumerates each restriction's points, contrasts zero counts with projection ranks, and certifies the exact ratios. Proof is the universal argument above, not the finite replay. No publication.
