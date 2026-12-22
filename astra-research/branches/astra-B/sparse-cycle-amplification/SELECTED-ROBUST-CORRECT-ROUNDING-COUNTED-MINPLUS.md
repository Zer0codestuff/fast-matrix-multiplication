# Robust correctly rounded selected dots and counted min-plus are equivalent

Local B strengthens f4fce883… from factor-two to **exact p-bit rounding away from midpoints**, with the precisely different oracle: counted min-plus returns each minimum and its multiplicity. The reductions use identical masks and widths, up to polylog word work and calls. In particular, general robust rounding is already as hard as counted min-plus on the same operator, not only minimum detection. No claim for unconditional correct rounding at arbitrary near-midpoints, signed cancellation, an ordinary-floating main pass, or a new arithmetic rank count.

## 1. Scope and statement

Take any selected bipartite mask with E outputs, polynomial width w and normalized nonnegative binary inputs, p=Θ(log E), exponents of polynomial magnitude with logarithmic storage. Choose p≥ceil(log₂ w)+2. An output's exact dot S may be zero; otherwise define its leading term exponent
```
      M=max_{l:Xᵢl Y_lj>0} [floor(log₂ Xᵢl)+floor(log₂ Y_lj)].
```
This is the highest **individual bit monomial** exponent in the product of the two integer significands, not necessarily log₂ of the entire dot. Fix t≥2 with t=O(log E). Call an instance robust if every positive output S has distance to every p-bit RN midpoint strictly greater than 2^(M−p−t−1). Zero is handled explicitly. This is a promise on S, not on the input dynamic range. Then:
- counted selected min-plus and robust correctly rounded nonnegative selected dots reduce to each other on that same mask and width with polylogarithmic overhead in the compact Word RAM;
- for general (unpromised) inputs, the reverse reduction yields an **always valid** rigorous interval of width at most 2^(M−p−t−2) and exact rounding wherever both interval endpoints round identically. An explicit exceptional branch can compute other outputs by sparse exact binary arithmetic at classical per-dot input cost. This is not a claim such exceptional sets are universally small.

Polynomially bounded integer weights and their +∞ sentinels form the counted min-plus task; ties count the number of participating lanes at their finite minimum (zero count if none). Negating gives counted max-plus. Under dense unrestricted topology, use [Chan, Vassilevska Williams and Xu, *Fredman’s Trick Meets Dominance Product*, Theorem 1.5 / counted Min-Plus equivalence](https://arxiv.org/abs/2303.14572) to get the corresponding truly-subcubic equivalence of **robust nonnegative correct rounding** and dense integer APSP. This last assertion concerns truly subcubic existence, not identical runtime exponents or same-shape extension of that paper's dense reduction. No use of counting all near-min triangles or the harder general Exact-Triangle oracle is assumed.

## 2. Counted minimum from a strongly spaced correct-rounding oracle

Given finite integer weights a,b∈[−H,H] or +∞, use left exponent −g(a+H+1)+2 and right −g(b+H) (zero for +∞), with g=p+ceil(log₂ w)+10. If finite minimum m has c≥1 witnesses, put h=−m−2H−1 and d=gh+2. The exact dot is
```
       S = 2^d (c+ε),              0≤ε≤w 2^−g<2^(−p−9).
```
The leading bit exponents sum M=d. Since c≤w and p≥ceil(log₂ w)+2, the positive dyadic c2^d is exactly representable at precision p. Its distance to either adjacent rounding-cell boundary is at least 2^(d−p−1), including c=1 (the lower neighbor may be in the lower binade). Thus S is robust under the stated promise for t≥2 and RNE returns c2^d exactly. Read the stored normalized exponent e. Because e=d+floor(log₂ c), g>2+floor(log₂ w) implies h=floor(e/g) with true floor even for e<0. Decode d,m, and shift the stored word back by d to read integer c. If all terms are infinite, exact zero reads (+∞,0). This is the leading-exponent encoding from the scalar min-plus reduction with a larger guard band; retaining the leading significand supplies the count, not just the value. No huge integer is materialized; all exponent magnitudes remain polynomial and inputs ≤1. The input-probe materialization lower from §3 of 9d00a7c0… applies as before.

## 3. Count only the near-top bits without a threshold-specific oracle

Write each nonzero input as m·2^u with m an integer mantissa in [1,2^p). Expand m conceptually into p binary bits; no multiplication tape calls receive more than the original w lanes. Every term in the exact dot is then a binary monomial 2^d with
```
       d = (u_A+r)+(u_B+s),        bit r of m_A and bit s of m_B both set.
```
There are ≤w p² monomials for a fixed dot, all positive. Obtain M by one selected max-plus call on the per-input leading bit exponents (the max of each significance list, -∞ for zero). Let
```
       L = p + t + ceil(log₂(w p²)) + 1,      B=L+1.
```
For each pair of bit indices r,s and pair of residue classes a,b∈[0,B), run counted selected max-plus on the SAME mask and width. Its left entry is u_A+r if bit r is set and u_A+r≡a mod B, otherwise -∞; the right entry uses s,b similarly. Hence every finite sum of this trial has the **same residue** a+b mod B (take residues of negative exponents consistently). For a specific output, this one profile can have at most one exponent in [M−L,M], since B>L. If it has one, that exponent is its actual maximum: any larger term in the profile would differ by≥B and exceed global M. Thus the oracle returns its exact multiplicity, even though M is output-specific. If its returned exponent is outside the window, that profile contributes nothing to the window. Every bit monomial belongs to exactly one trial; do not merge multiplicities across different bit pairs without summing them.

This gives all leading-window counts in ≤p² B²+1 calls, polynomial in log E, each on unchanged width. Accumulate any returned exponent d in the window with count c as integer c·2^(d−M+L) (at most O(log E) bits overall), and multiply the integer by 2^(M−L) symbolically. Call it S_hi. Since all omitted monomials have d≤M−L−1,
```
        S ∈ [ S_hi, S_hi + (w p²) 2^(M−L−1) ],
        (w p²) 2^(M−L−1) ≤ 2^(M−p−t−2).
```
The interval endpoints are exact compact dyadics, so both can be RNE-rounded by significand guard/sticky bits and normalized exponent. The interval contains S and, under the promise, no midpoint, giving the correct single answer. If S=0, M=−∞ and output exact zero. In the unpromised case, identical endpoint answers certify the exact answer by monotonicity even if one endpoint is itself a tie; differing endpoints call exact fallback. No coefficient from below the window is used to infer which side of a midpoint it contributed to. Rare midpoint ambiguity is a separate probabilistic or structural question. This proof assumes nonnegativity: signed terms could cancel the top region and break the scale implication.

The residue split is a simple same-mask transformation of bounded **near-optimal** witness counting to optimal witness counting; no all-threshold or single-sided error oracle is required. Previous work on counted min-plus itself is indispensable for the comparison, not a standalone innovation claim. The scope gap between f4fce883… (factor two without any gap promise) and this note (exact RNE with promise or certified fallback) is intentional.

## 4. Reproduction

Run `python3 verify_selected_robust_correct_rounding_counted_minplus.py`. The two finite masks exercise 112 requested coordinates and 21,479 nonempty counted bit/residue profiles, explicitly checking that nonmaximal exponents tied in the *residue* do not leak into the leading accumulator. The directed tests keep 12 true/grazing midpoint fixtures unresolved (including four lower-endpoint falsifiers). The other direction tests 225 distance/count instances, including 71 nontrivial multiplicities and two all-infinite cases. Only the finite interfaces, not any timing or oracle hypothesis, are being replayed.
