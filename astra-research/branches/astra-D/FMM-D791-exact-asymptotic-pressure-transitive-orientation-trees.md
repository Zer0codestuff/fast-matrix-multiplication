# D791 — Exact asymptotic orientation-tree pressure for an arbitrary fixed seed

**General theorem.** Let a fixed ordinary bilinear seed have r products and d output coordinates. It has nonnegative coefficient weights (b[x,t]=\|U_t\|\|V_t\||W_t[x]|) for input coefficient norms that are multiplicative under Kronecker products and invariant under the physical coordinate permutations in use. Suppose an allowed finite group acts transitively on the d output coordinates, implemented by exact physical relabeling of inputs/outputs, so that one orientation simply permutes the rows of b and preserves ordinary multiplication. Define
```
m = (1/d) Σ_(x,t) b[x,t],      B = max_(x,t) b[x,t].
```
At any depth L, allow each node of the r-ary arithmetic tree to choose its orientation independently, without changing the seed's gauge otherwise. Let (P_L) be the infimum over these deterministic trees of the maximum positive expanded tape weight over all (d^L) output coordinate words. Then
```
lim_(L→∞) P_L^(1/L) = max(m,B).
```
When (Q_{max}=\max_x \sum_t (b[x,t]/m)^2<1), one has the stronger (P_L=O(\sqrt{L+1}\,m^L)) (nonzero m), with an all-outputs simultaneous coefficient certificate obtainable by expected constant trials. This is a fixed-seed theorem; it does not assert optimality among nonorthogonal gauges, general nonstationary changes of the seed, flops, or measured hardware errors.

For ordinary 2×2 matrix multiplication, the physical row/column swaps act transitively. A rational Strassen seed (spelled out below) gives the coefficient bound
```
Γ₂(expanded) < (1+2 ceil(√(L+1))) · 4.470367^L
```
using (7^L) multiplications at size (2^L), with certified expected constant-sample construction and all coefficients exact rational. It improves the D789 fixed transition-table rate 4.475750 and the D790 same-metric lower rate 4.50195327148 for the five DPS schemes with all output rotations and even arbitrary nodewise selections. It is not a reduction in their product count or a comparison with an unrestricted nonorthogonal gauge.

## 1. Expanded positive tape, and two independent lower bounds

For a fixed output word x₁…x_L, the coefficient weight is a sum over leaf term paths of the product of the local (b[g^{-1}x_j,t_j]) along that path. This follows exactly from Kronecker products of coefficient factors along each leaf, input norm multiplicativity, and multiplication of absolute output entries, as in D789. It remains valid for independently oriented children. Averaging over all output words yields exactly (m^L), by induction: each root term multiplies its local mean weight by its child's mean (m^{L-1}), independent of orientation. Thus (P_L≥m^L). Separately, choose at each node a local output coordinate and term attaining B (possible under every orientation), follow that term's child, and repeat. The resulting valid output word has one leaf of weight (B^L). This is an existence/evaluation argument, not an instruction to choose orientation after seeing the requested output; gives (P_L≥B^L) for every fixed tree.

## 2. Upper for a common all-outputs tree at any β>max(m,B)

Choose the node orientations independently uniformly from the finite group, before any inputs or output words. For a fixed output word, divide its random tape weight by `β^L`. Its distribution (Z_L) obeys
```
Z₀=1,
Z_L = Σ_t a_t Z_{L−1,t},
```
where (Z_{L-1,t}) are independent child copies for the fixed suffix, independent of the root orientation, and (a_t=b[X,t]/β) for one uniform output coordinate X. Uniformity follows from transitivity; comparison of different output words does not assume they are independent. In particular (max a_t<1), and (S=\sum_t a_t) has (mathbb E S=m/β<1). Hence for some (s_0>0), (mathbb E e^{sS}≤e^s) for all 0≤s≤s₀, by taking the derivative at 0 of (log\mathbb E e^{sS}-s) (finite distribution). Induct (mathbb E e^{s Z_L}≤e^s) on this interval: conditional on the root, multiply child bounds at arguments (sa_t); they are in the interval, and then average the resulting (e^{sS}). The base is equality. For any one word, Markov bounds (\Pr[Z_L>1+u]≤e^{-s_0 u}). Set (u=(L\log d+\log 2)/s_0) and union-bound all (d^L) words, so probability ≤1/2 of any violation in the *same* tree. Thus (P_L≤O(L+1)\beta^L). Taking L-th roots and then β down to max(m,B) gives the exact limit, with no minimax interchange. This also covers (B≥m>0), without claiming bounded prefactors at the endpoint in that case.

## 3. Sharper endpoint bound when the normalized squared row mass is <1

Normalize by m itself. Let (Delta=\max_x \sum_t b[x,t]/m-\min_x \sum_t b[x,t]/m). Then (S) has mean 1 and range Δ. Let (Q_{max}) be as above; it implies (max a_t<1). For any (C≥Delta^2 / (8(1-Q_{max}))), conditional independent-child multiplication shows
```
E exp(s Z_L) ≤ E exp(s S + C s² Σ a_t²)
            ≤ exp(s + (C Q_max + Δ²/8) s²)
            ≤ exp(s + C s²).
```
This holds for all s≥0 by induction from the constant base; the middle inequality is Hoeffding's lemma for the bounded random S. For C>0, the resulting tail is (Pr[Z_L>1+u]≤e^{-u²/(4C)}). If the range is zero one may choose any C>0, or simply observe all normalized masses are 1 by induction. Union-bounding the (d^L) words gives the claimed O(√(L+1)) envelope in one realization, with arbitrarily chosen constant success probability. It also gives the existence of an infinite labeled orientation tree satisfying a suitable envelope simultaneously at every depth: increase the tail threshold to make the union over L summable with total <1. This latter existence does not prescribe a fast deterministic generator.

## 4. Rational exact witness and expected near-linear schedule certification

Use the Strassen table of D789 with common outside gauge (H(y)=\left[\begin{smallmatrix}1&1/2\\0&y\end{smallmatrix}\right]), internal gauge (H(z)), (y=127/121, z=61/68). Use an exact rational upper table (	ilde b) computed by replacing each (|U_t|_F\|V_t|_F) with its integer-sqrt rational upper bound (absolute output entries exact). This pointwise dominates all actual positive tape weights. For that explicit rational table, all following values are certified:
```
m̃=2270946293668219/508000000000000 ≈ 4.470366719819329 < 4.470367;
B̃≈2.0247092527985 < m̃;
max_x Σ_t (b̃[x,t]/m̃)²≈0.45405975549 < 1/2;
Δ̃≈0.8370724984 <1.
```
Thus choose (C=1/4). The bound holds with rational threshold (1+2\lceil\sqrt{L+1}\rceil); for a fixed word the bad-tail probability ≤(e^{-4(L+1)}); (4^L e^{-4(L+1)}<0.019) simultaneously for all words at each depth. Exact depth-two Brent replay checks a 49-term tree with distinct root and children orientations; 43 exact sampled trees at depths 1–6 check mean equal to (	ilde m^L) and the all-word cap. Replay tests are sanity checks, not the proof of that tail.

To certify any candidate tree, store one array per node indexed by its output suffix and compute weights bottom-up using the rational upper array: at depth remaining k the array has (d^k) entries, each a sum of r products. For (r>d) (here 7>4), total operations (sum_{k=1}^L r^{L-k+1} d^k=O(r^L)); use the common denominator of the fixed rational bounds to make all stored integer numerators O(L) bits. A rejected tree is resampled; expected trials are <1.020. All schedules compute the same exact tensor even before testing, the test certifies only the output weight. This is a Las Vegas *schedule generator*, not a deterministic running-time claim; recursing with any one accepted schedule is deterministic. The generator is independent of inputs, and a certified tree can be reused. Non-optimized bookkeeping stores O(r^L) entries; this is not a claim about a streaming implementation, coefficient overhead, or actual real-world speed. D789's scoped direct-evaluation forward-error conversion applies to each accepted tree, substituting this deterministic conditional coefficient cap for its (4μ^L).

## 5. Prior scope

[D'Alberto 2014](https://doi.org/10.4236/alamt.2014.41002) exploited nonuniform Strassen schedules, and [Numaro 2026](https://numaro.tech/research/strassen-stability-2026/) proves the classical l¹-input switching rate 8 for standard Strassen using entrywise mass and the classical deterministic switch. In this fixed-seed theorem that case again has max(mean, single atom)=8; neither switching nor the known 8 is new. Initial specific searches for random orientation, coefficient cascade, and D'Alberto's scheme found the latter historical work, not the arbitrary-seed mean/atom formula here, but broader priority is not asserted. [DPS 2506.19405](https://arxiv.org/html/2506.19405v1) and [Xie et al. 2609.26077](https://arxiv.org/html/2609.26077v1) optimize other fixed-seed objectives or the non-switched output bound, not an arbitrary independent permutation-tree theorem in those sources. The probability here is over computational schedules, not data, evaluation noise, or an fp8 error model.

Local certificate `verify_D791_transitive_orientation_pressure.py`, SHA `4896367638297ac22dd2d3b183b953c1cfa8efc50d0222222892c7cef2ce98ed`; JSON `54776b12a437119bc548a5df322d29f752ce25425b39aa6638b2d7e0caf57a64`.
