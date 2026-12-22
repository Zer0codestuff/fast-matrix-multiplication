# F284 — Sharp leading ramified pole surcharge at exact rank

Let p be a fixed prime. Let E/Q_p be any totally ramified extension of degree e≥2, with valuation v_p(p)=1 and integer ring O. Fix a real output lattice cutoff A≥0 in this component: an output vector supported on the component belongs to the ambient lattice iff its component value c satisfies v_p(c)≥A. Both original input lattices project onto O. This encompasses A=0 (plain multiplication in O) and each pure packet of the folded probes in F270.

Among all exact minimal tapes of m=2e−1 products for this single field, let B_A denote the smallest worst depth on the given input/output lattices. Then
```
B_A = A + [p/(p²−1)] (2e−1) + O_p(log(e+1))
```
with a constant uniform in A, e, and the totally ramified field E. The minimization is over actual Q_p slot tensors; any prescribed shift in A costs the same at leading order. In contrast to the exact unramified formula F282, a finite exact classification of the ramified optimum is not asserted here.

**Application.** For the p-ramified folded 0/1 seed of F270, fix any odd p, let e=e_k=(p−1)p^(k−1)/2, and let D_h be the optimal worst p-depth among exact rank-optimal **rational** tapes at power h. Then
```
D_h = A_k(h) + [2p/(p²−1)]e + O_p(log(e+1)),     all h≥1,
A_k(h) = hk−k+1/(p−1)−(h−1/2)/e.
```
This sharpens the F270 additive interval from zero versus roughly 2e/(p−1) to matching leading asymptotics. It leaves the fixed-seed slope in h unchanged. No claim for nonminimal tapes or ordinary matrix multiplication.

## 1. Normalize the field generator without normalizing the input lattices away

Use the split-input Winograd normal form in F282 §1 ([primary source](https://doi.org/10.1016/0304-3975(79)90017-3)), with m distinct primitive projective nodes (A_i:B_i), field generator w, and field isotopes a,b∈E*. As in F282 an affine change to the coordinate polynomial variable and all its nodes leaves each actual term tensor unchanged once reparameterized.

Take u∈Q_p maximizing v_p(w−u). Such a maximum exists because values lie in (1/e)Z and w is not in the closed base field. It **cannot** be an integer: at an integer valuation l, (w−u)/p^l has residue in F_p since this extension is totally ramified, so lifting that residue gives a better base approximant. Thus after affine normalization t=(w−u)/p^floor(v_p(w−u)), the valuation θ=v_p(t) is strictly between 0 and 1. This t need not be a uniformizer, and its power basis is **not** assumed to be a Z_p basis of O.

Write n₀ for the number of nodes reducing to zero in P¹(F_p), i.e. B_i is a unit and A_i divisible by p. For those nodes v_p(B_i t−A_i)=θ; for all other nodes, including infinity, it is zero (A_i is a unit and v_p(B_i t)>0). For each i let D_i=Σ_{j≠i}v_p(A_i B_j−B_i A_j), the total projective collision count. The homogeneous interpolation coefficient C_i(t) from F282 therefore has
```
v_p(C_i(t)) = θ(n₀−1_{i zero-reduction}) − D_i.
```

## 2. Two literal integral input tests force the opposite biases

Let f_a=v_p(a), f_b=v_p(b) for the actual Winograd isotopes. In a zero-reduction node use the monomial of exponent ℓ=0 in each of the two test inputs; in any other node use ℓ=e−1. For a first input define
```
x = p^ceil(f_a−ℓθ) · a^−1 · t^ℓ ∈ O
```
and do the same for b on the other input. The displayed integral membership holds by direct valuation of this element; no assumption about the coefficient change matrix. In the actual slot formula the evaluation of the homogenized monomial gives a unit at the selected node (B_i^(e−1) in the first case, A_i^(e−1) in the second). The inverse isotopy on the output leaves a total valuation contribution
```
[ceil(f_a−ℓθ)−f_a] + [ceil(f_b−ℓθ)−f_b]
 = −2ℓθ + ε_a + ε_b,       each ε∈[0,1).
```
When applying the component result in an original tensor order, lift these two original tests integrally via the surjective projections; the term is fully pure, so other CRT components of the lifts do not change its value. Thus if every term has depth ≤B, its tested output has valuation ≥A−B. In particular
```
B ≥ A + D_i − θ(n₀−1) − 2                    (zero-reduction),
B ≥ A + D_i + θ(m−1−n₀) − 2                  (every other node).
```
The second equation uses 2(e−1)=m−1. The loss of at most 2 is independent of the field isotopes, their size, the power h, and the chosen local basis. Counting the first-class numerator benefit without this second-class input test would give the wrong asymptotic optimum.

## 3. Optimizing over all residue loads

In any fixed first-level residue class of n≥1 nodes, the projective congruence tree now has branching p at every deeper level. Successively following most occupied children provides a node with collision count at least
```
H_p(n)=Σ_{j≥0}(ceil(n/p^j)−1)
      = κ n − O_p(log(n+1)),       κ=p/(p−1).
```
Indeed the first-level occupancy n contributes n−1 to each D_i, then there are p choices per deeper cell; omitted geometric tails cost O_p(1) and rounding contributes O(log(n+1)). No lower on arbitrary prescribed *nodes* is inferred from this densest path, only one node in each used cell.

The largest ordinary residue class has size at least (m−n₀)/p when nonempty. Writing x=n₀/m, the two class tests in §2 give
```
B ≥ A + m · max{ (κ−θ)x, (κ/p+θ)(1−x) } − O_p(log(m+1)).
```
If one side is empty its displayed competing bound is zero; the nonempty bound alone already gives this maximum. For positive c,d, max{cx,d(1−x)}≥cd/(c+d) over x∈[0,1]. Here c+d=κ+κ/p and cd=κ²/p+θ−θ²≥κ²/p. Consequently the leading coefficient is at least p/(p²−1), uniformly over θ and the unknown normalized generator. This lower uses only a projective occupancy optimization, not any restricted family of evaluation node spacings.

For the matching upper, take any uniformizer t of E; it generates E (its ramification degree is at least e by its valuation denominator), and its powers form an O-basis over Z_p (their valuations have distinct fractional parts, so integral element iff all original coefficients are integral). Take a=b=1, and balance m rational projective nodes as in F282 §3. Every homogeneous input form is integral, while the output interpolation numerator contributes only nonnegative valuation. Hence every actual term has depth ≤ceil(A+Σ_{j≥1}(ceil(m/((p+1)p^(j−1)))−1)). The sum is [p/(p²−1)]m+O_p(log(m+1)) by the geometric series and at most one rounding loss at each of O_p(log m) levels. This construction needs only finitely fine primitive projective representatives; they can be chosen rational even on a Q_p field not globally specified.

## 4. Folded-order application uniform in h

Each rank-optimal rational probe tape splits into pure singleton packets by F269 or F279. At level i of F270 these fields are totally ramified degree e_i and have maximal component cutoff A_i(h); each maximum is attained by the all-level-i word. The upper construction on that component can use a **rational** uniformizer α+2 from F270 and rational residue-node representatives. Consequently the global upper and local lower are the maximum over levels of A_i(h)+(2p/(p²−1))e_i up to O_p(log(e_k+1)), including the harmless degree-one level if p=3 (its multiplication is scalar without interpolation denominator). The leading comparison is maximized at i=k: A_(i+1)−A_i=−1+(h−1/2)(1/e_i−1/e_(i+1))≥−1, while the price increase 2p(e_(i+1)−e_i)/(p²−1)=2p e_i/(p+1)>1 for p≥3. This proves the claimed uniform formula, rather than silently exchanging h and k limits.

## Replay/qualifications

`f284-replay/check_ramified_bias.py` checks the bias algebra and occupancy bounds, exact tests of the two input monomial gauges and interpolation valuations in tame and wild totally ramified fields, including a generator whose powers are not an integral basis. F282's separate projective tree replay verifies the underlying unramified tree convention and node determinant counts. The theoretical proof does not depend on these samples. No publication or novelty claim about Winograd's classic classification.
