# Two independent dominant products remove one p factor in exact-tie intensity

Local B refinement to 6c265a5d… and 829d1165…. The previous sharp signed conditional Θ(p²2^−p) example smooths only one dominant product while conditioning the others to create a fixed subtractive offset. When **two coactive products of equal greatest exponent scale** both have independent uniform p-bit mantissas, the fully smoothed signed bound improves by one p factor, and is sharp already at width two. Positive sums at fixed width gain another negative-binade factor. This is a stored exact-midpoint statistic, not a rank, an IEEE signed-subnormal claim or timing benchmark.

## 1. Bound with two dominant lanes

Put H=2^(p−1). Condition on all other lanes and on fixed binade exponents and signs. At a selected output with two lanes attaining the largest coactive exponent sum D, suppose its scaled exact stored dot is
```
         Z=S/2^D = R + σ₁ X₁Y₁/H² + σ₂ X₂Y₂/H²,
```
with X₁,Y₁,X₂,Y₂ independent uniform integers in [H,2H), σ_i∈{−1,+1}, and arbitrary fixed R from remaining stored contributions. Then |Z|<4w and for δ=2^(−p−t−1) (t≥1), or δ=0,
```
    Pr(dist(Z,p-bit midpoints) ≤δ OR |Z|≤2/H)
             ≤ C(p+log(2w)) [2^−t+2^−p]    (omit 2^−t for δ=0).
```
If all terms are nonnegative then Z≥2 and only O(log(2w)) bins are tested, removing p from the bin count as well. For two products whose binade exponent sums differ by a fixed constant d≥0, with the larger sum D dominant, the same statement holds with a constant depending on d; the clean independent-period argument below is d=0.

### Proof of the improved per-bin probability

As in 6c265a5d… §2 the tiny neighborhood of zero has mass O(1/H) by varying X₁ after conditioning on X₂,Y₁,Y₂, and tiny midpoints are covered by it. For each remaining candidate midpoint bin j≥−(p−1), set N=H2^j an integer; scale Z by H² so its designated midpoint residue is N/2 modulo N. Let ε=δH², and fix Y₁,Y₂. For either sign of the considered bin, conditional on X₂ the allowed X₁ positions are clipped to a consecutive interval of length O(N), since an X₁ step changes Z by ≥1/H. There may be two signed intervals; sum the same bound. Set g₁=gcd(Y₁,N), a power of two dividing H. The X₁ residues have period N/g₁ and spacing g₁ in scaled numerator units. Thus in each bin and for fixed X₂ the number of admissible X₁ is O(ε+g₁) by the clipped interval count, or probability O((ε+g₁)/H). If ε≥g₁ this is already O(ε/H).

If ε<g₁, at most O(g₁) X₁ positions can pass, and moreover the other offset R H²+σ₂Y₂ X₂ must lie within ε of the midpoint residue **modulo g₁** (otherwise no possible X₁). Put g₂=gcd(Y₂,g₁). As X₂ uniformly runs over a block of H integers there are an integer number of complete periods of length g₁/g₂, since both g₁ and g₂ are powers of two dividing H. In each period the accessible scaled X₂ offsets form an equally spaced grid of spacing g₂. The additional condition therefore has conditional probability ≤min(1,(2ε+2g₂)/g₁), independent of how the clipping interval depends on X₂. Multiply by O(g₁/H): the per-bin bound in this case is O((ε+g₂)/H). R need not lie on this grid; a fractional target offset merely changes which points are included. Signs do not alter any spacing, including around the half-step parity grid. Thus both cases are bounded by O((ε+g₂)/H).

Over Y₁,Y₂, `g₂≤2^min(v₂(Y₁),v₂(Y₂))`. The two independent valuation tails give Pr(min≥r)=2^(−2r) for 1≤r≤p−1, hence E g₂≤1+Σ 2^(r−1)2^(−2r)<2. Therefore `Pr per bin=O(δH+1/H)`, as claimed. Sum over j through ceil(log₂(8w)). When both contributions are positive and other contributions nonnegative, Z≥2 and no tiny or negative binades enter.

For a fixed gap d, scale the numerator by 2^d; the first lane shifts residues by 2^d Y₁ and its step period is unchanged at N/g₁. Midpoint tolerance becomes 2^dε and the admissibility modulus for X₂ is 2^d g₁. Its period `2^d g₁/g₂` is at most 2^d H, so the complete-or-incomplete-period bound increases the preceding X₂ probability by at most 1+2^d. Averaging uses `g₂≤2^min(d+v₂(Y₁),v₂(Y₂))≤2^d·2^min(v₂(Y₁),v₂(Y₂))`; combine with the same O(g₁/H) X₁ part. This gives the stated constant-gap variant (do not extrapolate it to growing d).

## 2. Sharp fully independent width-two example

For p≥16 take R=0 and Z=(X₁Y₁−X₂Y₂)/H². Every mantissa is independent uniform, nothing else is random. Restrict
```
   5H/4 ≤ Y₁ < 3H/2,       v₂(Y₁)=3,
   H ≤ Y₂ < 9H/8,          Y₂ odd,
   13H/8 ≤ X₂ < 7H/4,      X₂ divisible by 8.
```
These have probabilities 1/64, 1/16, 1/64 independently. All endpoints are aligned to the relevant periods. Then X₂Y₂/H²∈[13/8,63/32), and its integer numerator is divisible by 8. For each j in [−p+5,−4], the X₁ interval giving `2^j≤Z<2^(j+1)` lies within [H,2H), has length ≥(2/3)N, and the required midpoint congruence is
```
           X₁Y₁−X₂Y₂ ≡ N/2 mod N.
```
Here N=H2^j≥16 so N/2 divisible by 8, and gcd(Y₁,N)=8. Thus the congruence has exactly one residue class modulo N/8. At least four X₁ words in that interval have it. The j bins are disjoint, giving conditional probability ≥4(p−8)/H. Combining the three fixed-probability restrictions proves `Pr(exact midpoint)=Ω(p/H)`. Together with §1 at δ=0 and w=2 this is **Θ(p2^−p)**. If magnitudes must be ≤1, scale all inputs by 1/2, exactly moving all midpoints by the induced common power.

For the all-positive Z=(X₁Y₁+X₂Y₂)/H² reuse the same restrictions and choose X₁ from [H,5H/4); the sum necessarily lies in the bin [2,4). Now N=2H, g₁=8 and the target residue X₁Y₁+X₂Y₂≡H mod 2H is solvable modulo its X₁ period H/4, which equals that interval length. Thus at least one X₁ word works, and combined probability Ω(1/H), matching §1: **Θ(2^−p)**. Compared with Θ(p2^−p) for a single nonnegative product (829d1165… §4), the independent second lane smooths the binary phase; the signed difference reinstates a p factor through multiple genuine binades but not the full conditional p² factor.

No primary source found for this paired exact intensity classification. The proof uses elementary binary valuation, clipping and two independent modular progressions, not a stochastic rounding model. It is not a claim that arbitrary positions of active lanes, arbitrary correlated distributions, or a typical end-to-end implementation have these exact constants.

## 3. Reproduction

Run `python3 verify_selected_two_dominant_midpoint_intensity.py`. Carry-free integer convolution gives **exact** distribution counts for independent quadruples at p=4,…,9, including 4,294,967,296 represented tuples at p=9 (not enumerated one by one). It counts signed and all-positive ties by the integer bit criterion. Separate restricted congruence witnesses are checked up to p49. No empirical claim substitutes for the asymptotic proof.
