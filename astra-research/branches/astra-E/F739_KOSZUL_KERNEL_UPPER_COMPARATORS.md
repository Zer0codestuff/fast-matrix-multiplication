# F739. Certifying the ceiling of every projected Koszul comparator for two F710 examples

Private delta to F733. This proves an upper on the numerical lower bound attainable by a particular class of methods, not an upper on border rank. For full ⟨6,6,270⟩ and ⟨8,8,3458⟩, **every** ordinary Koszul flattening, with any wedge degree, any preliminary linear projections and any axis order, certifies at most respectively 2970 and 51870. This remains true after ordinary minimum-based border substitution on any single leg, by any codimension, followed by any one such Koszul flattening. F710 yields 2971 and 51871 over characteristic zero (first example also away from characteristic 7; second away from 11). Thus the +1 survives the complete named comparator, not just the published balanced short-leg choice.

References and scope: Landsberg–Ottaviani and Landsberg–Michałek (arXiv:1112.6007 and 1608.07486) give the ordinary projected and substitution approaches; F733 records public upper algorithms and records where the new lower does not imply equality. The estimate below does not encompass recursive/Kronecker exterior powers, border apolarity, or simultaneous nonstandard flattenings.

## 1. Independent universal kernel family

Consider the single-width square core ⟨k,k,1⟩ after any projection of its k²-dimensional short leg to Q of dimension d. Its Koszul map is

    K_p : B*⊗Λ^p Q → C⊗Λ^(p+1) Q,
    (b,ω) ↦ Σ_i c_i ⊗ L_i(b)∧ω,

with dim B*=dim C=k, and L_i: B*→Q linear. If p≥k, the universal polynomial family of vectors

    b ⊗ L_1(b)∧···∧L_k(b)∧η,       η∈Λ^(p−k) Q

lies in the kernel. We need a lower on its span dimension at generic L_i, hence a bound on the maximal flattening rank. Do not confuse this with specializing the flattening rank itself.

If d≥2k−1, fix a decomposition Q=Q0⊕Q1 with dim Q0=2k−1, and use only η∈Λ^(p−k)Q1. Specialize L_i to the Toeplitz convolution in Q0: identify b with the coefficient vector of f(z) of degree≤k−1, and let L_i(b)=z^(i−1)f(z), viewed in Q0=K[z]_(≤2k−2). The degree-k polynomial W(f)=f∧zf∧…∧z^(k−1)f has coordinate polynomials spanning **all** degree-k homogeneous polynomials in the k coefficients of f. Indeed evaluate its wedge along k distinct evaluation nodes x_1,…,x_k. The resulting linear functional on W(f) equals the nonzero Vandermonde times ∏_j f(x_j). If a linear functional on the space of degree-k homogeneous polynomials annihilates all such products, it does so as a polynomial identity in x_1,…,x_k by density. Each coefficient of x_1^i1···x_k^ik is its value on the monomial b_i1···b_ik, so the functional is zero. This argument works after passing to an infinite algebraic closure, in every characteristic without using factorial denominators.

Multiplying coordinates by the entries of b shows that b⊗W(f) has span of dimension binom(2k,k−1), the full degree-(k+1) coefficient dimension; wedging independently by a basis of Λ^(p−k)Q1 multiplies that dimension by binom(d−2k+1,p−k). Because the **generated kernel-vector matrix** is polynomial in L_i (or choose finitely many constant b evaluations giving the same rank), this lower dimension survives on a nonempty Zariski open of projections. Since the maximum *flattening* rank also occurs on an open, both facts jointly imply a rank upper on every projection. By complementary wedge duality, apply the same bound to its transposed map with p' = d−1−p (the physical square shape is unchanged).

Define g(d,p)=binom(2k,k−1) binom(d−2k+1,p−k), interpreted as zero if d<2k−1 or invalid binomial. Then every short-leg Koszul rank per term ratio for width t is at most t times

    min(k binom(d,p)−g(d,p),
        k binom(d,p+1)−g(d,d−1−p)) / binom(d−1,p).

This uses exact tensoring with width I_t. It is valid in arbitrary characteristic. The accompanying strict integer enumeration `F739_check_koszul_ratios.py` checks all d≤k² and all p for k≤8. Its maximum is 2k−1 attained at (d,p)=(2k−1,k−1). For k=6, excluding this pair, the largest ratio is 145901/13485 (d=35,p=17); at t270 the rounded comparator is 2922, gap 48. For k=8 the corresponding maximum is 25857891081/1725115868 (d=63,p=31); t3458 gives 51833, gap 37. These are certificate **caps**, not observed lower values. The finite estimate is not asserted unchanged for k≥9, where the particular kernel supply may be insufficient.

## 2. Arbitrary ordinary substitution on the short leg

Write Q0bound=q t, q=2k−1, δ=binom(2k−2,k−1), and assume the two displayed (k,t) values. For codimension a≤k, the adversary in the minimum-based substitution may delete a diagonal set of a distinct row/column coordinates. For the balanced (d,p)=(q,k−1), each deleted coordinate in a distinct input column y_j gives an independent kernel vector y_j⊗ω_j: the k coefficients in that column span at most k−1 dimensions (one vanished), so choose a nonzero (k−1)-fold wedge containing their span. Independence comes from the y_j. Thus the flattening loses at least a t rank from its square size q t δ, and rounding gives ≤q t−floor(a t/δ). Since t≥δ, charging a substitutions does not exceed q t. For any unbalanced (d,p), the caps from §1 hold because projection composes with the first restriction, and a≤k cannot erase the verified 48/37 gap.

For a≥k, choose a coordinate truncation that deletes an entire physical output row. At least the other two dimensions for short-leg exterior are (k−1)t and kt. Its source/target ratio is ≤q t·d/(d+1), with d≤k(k−1); this is just min(B d/(d−p), C d/(p+1)) ≤ (B+C)d/(d+1). For both cases ceiling of this cap plus even the largest possible a≤k²−1 is <q t, as checked by exact arithmetic. Wedge on a long leg after any a short-leg deletions costs at most the sum of its remaining two other dimensions, (k²−a)+kt, plus a; also <q t.

## 3. Arbitrary ordinary substitution on a long leg

Write the codimension h=k m+j, 0≤j<k. Delete m complete width cells and j coordinates of the next. If h leaves no active cell the comparison is trivial. On the common short exterior leg, when m≥1 ignore the last partial cut and use the pure cap q(t−m). With h charged, total is ≤q t−(k−1)m+j ≤ q t. For m=0 and j>0, all unbalanced choices still have the ≥37 gap by restriction monotonicity. At balanced d=q,p=k−1, consider the partly retained width cell alone: its one input/output leg has dimension k−j, so the source or target cap on its normalized contribution is at most (k−j)q/k, a loss of j q/k from q. Rank is additive over the disjoint width cells with the same short projection, so after ceiling and charging j the result stays ≤q t.

For exterior on the long leg being reduced, its other dimensions after this explicit projection have sum ≤k²+k(t−m); charging h gives ≤k²+kt+k−1 < q t. For exterior on the untouched long leg, the sum is ≤k²+(kt−h), which also suffices. Ordinary substitution uses the minimum over allowed subspaces, so these one-leg adversarial choices cap every such proof, regardless of axis order.

The underlying small kernel identity was independently falsification-tested with exact bitset ranks at oversized (q+2,k) for k=4,5,6 (file `F738-large-p-koszul-scout.log`), but those numeric ranks alone are not used in the upper comparison.
