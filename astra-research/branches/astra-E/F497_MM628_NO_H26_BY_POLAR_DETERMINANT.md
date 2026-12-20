# No saturated H=26 in the residual h=8 rank-68 chart

Conditional 6×2×8 exact over Q, hypothetical R68. After F492, h=8 and the full crossed kernel is precisely physical. This proves neither a global rank69 result nor the remaining H25 case, but removes **both** original rho profiles at H26. The central count is a degree-54 determinant with pole orders exactly the nonexclusive output dimensions.

## Polar facts at fixed generic contraction

Let W be the 48-dimensional physical output map, K=ker W dim20, P=span f_a(U)⊂K dim14. Let G run over projective first-column evaluation groups, W_G be the output span of G, and W_out its complement span. The W columns **within each G are independent**. Otherwise a nonzero coordinate vector supported on G and in ker W is, after reference normalization, multiplied by one scalar under every normalized diagonal; it belongs to the full crossed kernel J. A nonzero physical J word cannot be supported on one first-column ray by strong normalization. This proves independence, and dim W_G=|G|≤4 (F471's packet bounds).

The cross identity W μ=0 implies every pure row from G is in the span of the pure rows outside G: choose an output covector selecting that term alone within G, possible by independence. Therefore evaluation of the eighteen-dimensional first prolongation onto the fourteen-dimensional cross rowspace is surjective also at the generic point of each single pole hyperplane. (All pure square evaluations from the complement survive.) Restrict pivot a to a general projective line in P⁵; it meets the hyperplanes at distinct points and avoids exceptional codimension≥2 loci. Evaluation is everywhere onto on this line. All following line bundles and degrees are on this P¹.

## The degree of Yang's square quotient map

Let ℓ=O(−1) be the pivot line, Q=D/ℓ (rank5, degree1) the nonreference quotient. The physical U is a constant eight-space and J=μ(ℓ⊗U)≅ℓ⊗U. Write W0=P/J (rank6, degree8), V=K/J (rank12, degree8). The skew map H:∧²Q⊗U→Q⊗W0 has constant rank26 along the line: its annihilator identifies with the kernel of prolongation evaluation (F464). This kernel lies in the constant eighteen-space and evaluates onto the fixed fourteen-space tensored by ℓ*, so its degree is −14. Thus coker H has degree14; im H has degree (6·1+5·8)−14=32.

Yang's Φ, after dividing the last components by im H, is a morphism between rank40 bundles
```
  ℓ⊗Q⊗U  →  (ℓ⊗W0) ⊕ ((Q⊗V)/im H).
```
Indeed the first component is multiplication mod J (leaving the ℓ weight), and the last is the negative of the second-column map g_a= D'_a B_perp−D_a B_parallel, linear in the pivot representative a. Changing a representative of Q adds a first-column reference product, zero mod J. The source degree is 8−40=−32. The target degree is (8−6)+(12+40−32)=22. It is an isomorphism at a nonpolar pivot by Yang's saturation. Its nonzero determinant consequently has degree **54**, with all zeros on the single poles of the line.

## Its order at a pole

Over the regular locus the inverse is the cancellation map, in a local pivot frame:
```
  (p,(v_i)) ↦ W D_a^(-1) (D'_a p + Σ_i D_i v_i)  mod a⊗U.
```
Here p lifts the first component in P and v_i lift the last components in K (multiply the final result by the local a-frame to restore the ℓ in the source). This kills im H by diagonal commutation. Changing the lifts changes only the reference-row output or zero.

The inverse has at most simple poles. At a single group pole, the last summands realize the entire residue image W_G∩W_out, after projection modulo a⊗U: choose a nonreference direction not annihilated by that group, and use an arbitrary lift in K. The ratio D_i/D_a on G has a common scalar simple residue (all within-group factors cancel), and W(K|_G)=W_G∩W_out by directly balancing with a vector on the complement. The first summand cannot enlarge this image: in a moving rank-two left group the full left factors are proportional by constants, so D'_a/D_a has a common scalar residue; in a fixed rank-one left group this ratio is regular as the projective ray is constant. In either case p lies in K. Also W_G∩(a⊗U)=0 at a generic point of the pole hyperplane: otherwise choosing five independent left lines from that projective hyperplane gives five independent output vectors in W_G of dimension≤4. The chosen general projective line avoids this exceptional subset.

Local Smith form of the regular square morphism now shows that the determinant order is exactly the residue rank: the inverse has at most a simple pole, hence all nonzero local elementary exponents are one. Thus its order at G is
  dim(W_G∩W_out) = |G|−c_G, where c_G=48−dim W_out.
Summing and using Σ|G|=68 and degree54 gives **Σ c_G=14**.

## Contradiction from the rank-two output span

Any nonzero output covector exclusive to one group G produces a nonzero scalar matrix-product bilinear form of rank 2 rank(Ω)≥2. If its group's full left factors are proportional, that packet would give rank at most one, impossible. Therefore a group with c_G>0 has physically rank-one left pencils on a fixed outer ray. (The right factors are then also fixed-ray or full proportional by F424; this further distinction is unnecessary here.) All exclusive covectors vanish on all rank-two-left output factors. Exclusive spaces for distinct groups are linearly independent because W^* injects into the coordinate dual and their images have disjoint support. Hence the span of rank-two-left output factors has dimension at most 48−14=34. But F441 proves that this span contains the annihilator of every generic moving cross rowspace and hence has dimension at least 35. Contradiction.

Thus only the H25 original profile can survive at rank68 over Q. The determinant argument specifically uses the H26 isomorphism, so it does not yet rule out the H25 residual chart.
