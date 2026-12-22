# Actual RNE: polynomial redundancy cost when the exact product span stays small

B local delta to MASKED-BILINEAR-ACTUAL-RNE-ZONOTOPE-ENTROPY.md d66fbad6…. No change in rounded operator or precision-first quantifier. This addresses a different design axis from the unrestricted logarithmic bound. It restricts the dimension of the *nominal bilinear product span*, not the number of encoder/decoder linear operations, and permits arbitrary rational relations between the paired products.

## 1. Statement

In the fixed dyadic fully rounded binary masked algorithm model with nonzero nominal product gates, let d be the dimension of their product-polynomial space, E the requested output count, and γ=r/E. Suppose a family satisfies d≤κE for a fixed κ≥1. For every fixed η∈(0,1/4) there is c_(κ,η)>0 such that
```
liminf_{p→∞} ( E||actual−exact(stored)||² / [u² E w] )^(1/2)
  ≥ c_(κ,η) sqrt(w) / [γ^(1 + κ/(1−η)^2) log(2γ/η)] .    (1)
```
Uniform bounded limit coefficient relative to u, as w→∞, consequently requires liminf log(r/E)/log w ≥ 1/(2+2κ).
In particular if d/E tends to 1, any exponent below 1/4 is excluded for the **paired-product overhead**, even if the decoder has as many fixed dyadic additions as desired. Redundant gauges/products within a bounded-span basis do not automatically buy an O(log w) stability repair. This is not a conclusion for schemes adding many independent product polynomials, changes across p, or actual finite hardware p.

## 2. Bin count now depends on basis dimension rather than codimension

Use the same macro-adaptive max-volume normalized basis: every square minor of U has |det|≤1. Fix the macro context, independent coarse symbols and resulting center g. The label is the vector round_to_even(g−UV), with V uniform in the d-dimensional cube and s=r−d rows of U. Only positive-measure labels matter. A nonzero dependent row defines finitely many relevant parallel walls U_j V=g_j−m−1/2, m integral, intersecting the open cube. (Each row is nonzero since each nominal dependent product is nonzero.) The labels are constant in the open regions cut out by these finitely many walls; all walls themselves have conditional measure zero.

For a finite arrangement inside an open convex set in dimension d, the number of regions is at most the number of subfamilies with independent normals and a common intersection meeting the open set, including the empty subfamily. Proof by induction when inserting a wall H: each previous region is convex so splits at most once; the extra regions are the regions of the restricted arrangement in H∩cube. Duplicates add zero, parallel restrictions can be omitted, and independent restricted normals correspond to original normals independent together with H. Thus inductively each counted subfamily can be associated with an admissible subfamily whose last inserted wall is H. This is the ordinary deletion/restriction argument, with walls/clipping explicit (see primary [Zaslavsky, *Facing up to arrangements*](https://doi.org/10.1090/memo/0154)).

An independent k-wall subfamily uses k distinct row labels J. Its half-integer intercept vector is feasible only if it lies in a fixed translate of U_J[-1/2,1/2]^d. By the same unit-cube-volume test as in the main entropy note, the number of these feasible intercept vectors for this row set is at most vol_k(U_J cube+[-1,1]^k) ≤ 2^(d+2k), by all minors. Therefore with s=r−d,
```
   #positive-measure labels ≤ 2^(3d) Σ_{k≤min(d,s)} binom(s,k)
                       ≤ [8e · max(1,s/d)]^d
                       ≤ (8e γ)^d .
```
For s≥d use ∑_{k≤d} binom(s,k) ≤ (s/d)^d(1+d/s)^s ≤ (es/d)^d; for s<d use 2^s. Ignore if this bound is weaker than 2^(d+2s) or D894's improved (φ²)^r, since all hold. It is the relevant scaling when d is only a fixed multiple of E while the redundant part s can grow. Using the old enlarged s-dimensional zonotope for this estimate is not sufficient: its 2^s padding exaggerates the independent number of walls almost everywhere when s≳d.

## 3. Gaussian scale threshold and preserving almost all output singular dimensions

For independent standard normals G,H, P(|GH|<t) ≤ C t (1+log(1/t)) for 0<t<1/2. Split the |G| integral into |G|≤t, t<|G|<1 and |G|≥1. Bound the first by the density bound, use P(|H|< t/|G|)≤√(2/π)t/|G| in the second and third and integrate. Thus for t=cη/[γ log(2γ/η)] with numerical c small, a specific gate is poor with probability ≤η/(4γ) when |q_j|<t||a_j||||b_j||. Despite product dependencies this bound uses only each gate's left/right independence. Expected poor count among *all* r is ≤ηE/4, so with probability ≥3/4 there are ≤ηE poor original gates, controlling the later macro-adaptive basis as well. Project off poor effective decoder columns and retain dimension n≥(1−η)E. Non-poor basis spacings s_i≥t||a_i||||b_i||. The main note's output-energy argument now gives ||P D_0||_F² ≥ t² w² k²/d on every k-dimensional subspace of the retained output.

Take m=ceil((1−η)n), so m≥(1−η)^2 E. The trailing n−m+1≥η n directions yield σ_m²≥t² w² η(1−η) E/d. Attain entropy m log σ_m−½ log binom(d,m) by the same Cauchy–Binet argument; binom(d,m)≤2^d and d/m≤κ/(1−η)^2, so the determinant factor is now bounded below by a κ,η dependent constant after normalization. The label cost factor for RMS is at least (8eγ)^−(d/m) by §2. Substitute the non-poor singular floor, good-event probability, m/E bounded below, and E/d≥1/κ to obtain (1). If a uniform upper on the coefficient holds, take logs of (1). On a subsequence where the claimed lower exponent could fail, γ is at most a fixed power of w and log log(2γ/η)=o(log w); for any η the lower exponent is 1/[2+2κ/(1−η)^2]. Let η decrease after taking the liminf. For d/E→1 first choose arbitrary κ>1, then decrease κ. No interchange of circuit-size with p is made.

## 4. Stable repairs must bring independent product directions

The same calculation with ξ=d/E not assumed bounded gives a necessary joint condition for bounded normalized RMS, with any fixed η∈(0,1/4):
`[ξ/(1−η)^2] log(C max(1,(γ−ξ)/ξ)) + O_η(log(2γ)) ≥ (1/2) log w − O_η(1)`.
Use binom(d,m)≤(ed/m)^m, so the determinant cost per output norm is only O(log ξ); the Gaussian threshold costs log γ+log log(2γ/η). The arrangement entropy carries the displayed ξ term. In particular with γ=O(log w), a stable repair must have ξ=Ω(log w) as well: for ξ=o(log w), ξ log(C max(1,O(log w)/ξ))=o(log w), in contradiction. This complements the unrestricted Ω(E log w) count with a comparable independent-direction requirement at that scale.

For a portfolio of k exact formulas for the *same* mask, each using ≤(1+ε)E paired products, all k product spans contain the common E-dimensional space of target output polynomials. Quotient by it; the union span has dimension d≤E+kεE. Hence any fixed dyadic decoder assembling an exact result from just those paired products is subject to the fixed-span result whenever kε stays bounded, regardless of how its round-to-nearest operations combine them. For families with ε=w^(−a+o(1)), a>0, stable portfolios cannot have k=w^β with β<min(a,1/4): γ≤k(1+ε) while ξ→1. In particular simply pooling logarithmically many verified E+O(E w^−a) schedules cannot give O(u) RMS in the full RNE model. This does not rule out adding genuinely new product directions or changing the precision/circuit model.

### Scope / prior

Zaslavsky-style region counts and product-normal density estimates are standard; the point is to apply them to the *actual wrapped product torus* feeding the decoder and then compare to projected exact masked tensor energy. See parent note for Shannon, Shephard and floating-point prior. No lower for unrestricted circuits or merely all formulas of a given rank when representation/precision can change.
