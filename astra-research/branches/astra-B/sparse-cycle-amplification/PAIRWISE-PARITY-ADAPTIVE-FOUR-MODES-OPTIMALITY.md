# The 1/8 lower survives adaptation to both immediate child parities

In 6fee4386… the asymptotic variance minimum 1/8 applied when each node's one tie mode was fixed before reading its inputs. This result enlarges the class: at every node one may choose an arbitrary table mapping its **two ordered child parity bits** to any of ties-even, ties-odd, ties-up or ties-down. The same sharp finite-height variance lower holds for iid identical seed parities and identical seed error variance with conditional mean independent of parity. In particular adapting the rule to distinguish (0,1) from (1,0) does not improve the leading variance or the attainable 1/8 MSE. The proof must track conditional error means, which no longer coincide across output parities after a mixed policy. It does not cover tables reading deeper bits/older rounding errors, data shared across branches, or an exact controller.

Use the same ideal high-bit residue model; fixed tables using only already revealed parity bits preserve the induction, and the same uniform physical transfer applies above the pure-tree split. Randomly preselecting a joint set of such tables independently of the values is a mixture and cannot lower the optimum variance. The same caveats as 6fee4386… apply to the p-bit physical model.

## 1. Conditional-mean gap never exceeds 1/8

For a child normalized error E_i and its parity β_i∈{0,1}, denote by q_i the probability of parity one and δ_i=E[E_i|β_i=1]−E[E_i|β_i=0]. If parity is deterministic use δ_i=0. Initially δ=0. Write x_i=|1−2q_i| and W_i=E Var(E_i|β_i). The child's error centered around its unconditional mean has conditional mean l_i(β_i)=δ_i(β_i−q_i).

The non-tie parity classes use the unique exact result, with fresh fair parent parity. In each of the two tie classes, a direction target gives fixed error ±1/2 and fair parent parity; a parity target gives fair ±1/2 and a fixed parent parity. These properties hold conditional on the lower transcripts given the two child parities, because no rule sees the fresh sum bit used in the lookup. Thus a table with two direction targets has δ′=0. With two parity targets the direct residual contributes no conditional mean, and the difference of each child parity expectation across output classes has magnitude ≤1. Dividing the sum of child errors by two shows |δ′|≤max(|δ₁|,|δ₂|).

For a mixed table let a=P(parity-target tie class), b=P(direction-target tie class), and let A be the former class. It is the only class with a forced output parity; all others are fair. Comparing conditional means on its forced output parity and the other parity gives

    |δ′| ≤ a ( |l₁(A)+l₂(A)| + b )/(1−a²),

for 0<a<1. The end cases are immediate (no mixed effective target if a=0, deterministic parity if a=1). To verify the bound, the forced class has conditional mass 2a/(1+a) when conditioning on its output target and zero on the opposite. Its child-sum-centered mean differs from the complementary class by its value on A divided by 1−a. The complementary direction's mean sign term is ±b/[2(1−a)], whereas the forced target has zero signed mean. These two contributions give the formula (parent weights child sum by 1/2).

Assume |δ_i|≤d=1/8. Parameterize a=uv, b=(1−u)(1−v) with u,v the two child bit probabilities of class A. Then |l₁+l₂|≤d(2−u−v). For fixed a the right side is largest at u=v=√a, where writing t=√a gives

    |δ′| ≤ t²(2d+1−t)/[(1+t)(1+t²)] ≤ d.

The last inequality is t²(1−t)≤d(1+t−t²+t³). For t≤1/2 its left side is ≤1/8 and denominator factor ≥1; for t≥1/2 the left side is ≤4/27 and the factor ≥11/8. This proves the claimed invariant.

## 2. Unexplained variance protects the bound

Use the all-direction baseline B_h from 6fee4386…. We prove by induction the stronger state inequality W_h≥B_h+x_h²/4, using the notation W=E Var(error | output parity) and x=|1−2q|. At height one the identical seed parities give two tie classes of equal probability and total T=(1−x₀²)/2. There are no conditional-mean gaps in the seed errors. Two direction rows give unexplained variance at least B₁ and x′=0. Two parity rows give direct conditional variance T/4, and x′≤T, so subtracting x′²/4 still gives B₁. For the mixed first stage a=b=T/2; its direct unexplained variance is T/4−b²/[4(1−a²)], and x′=a. Indeed the directional post-tie mean is ±b/2, and its conditional variance decrement contributed by output parity is (b/2)² a²/(1−a²). Here b²/(1−a²)+a²≤(a+b)² since a=b≤1/4. This verifies every first-stage case.

For later stages, let L=l₁(β₁)/2+l₂(β₂)/2 and ξ be the normalized direct error. Conditional on the two child parities, the centered child residuals after removing their conditional means do not correlate with the fresh-bit choice; their averaged variance contribution to W′ is (W₁+W₂)/4. The remaining term is E Var(L+ξ | new parity); it suffices to show it plus (x₁²+x₂²)/16, minus x′²/4, is at least 1/16. Put S=x₁²+x₂² to simplify the cases.

- **Two direction rows, same sign.** Output parity is fair independent of L+ξ. Project L+ξ off the affine span of β₁,β₂. The remaining interaction is ±(β₁−q₁)(β₂−q₂), since ξ=±(β₁+β₂−2β₁β₂)/2. Its squared norm is (1−x₁²)(1−x₂²)/16. Add S/16; x′=0.
- **Two direction rows, opposite sign.** Again x′=0. Here ξ=±(β₁−β₂)/2, and independence gives variance at least (7/16)²[Var(β₁)+Var(β₂)], since |δ_i|≤1/8. Adding S/16 gives [49(2−S)+64S]/1024≥1/16.
- **Two parity rows.** Each tie contributes direct ±1/2 centered even after revealing the forced output parity. Thus the remainder conditional variance is at least T/4; x′≤T. Its contribution after subtracting x′²/4 is at least T(1−T)/4=(1−x₁²x₂²)/16. Add S/16.
- **One parity and one direction row.** Retain first the a/4 direct variance on the parity-target class. On the other classes the new parity is fair and independent of their identities. The mean L+ξ in the directional class differs from each nontie mean by magnitude at least 7/16, with the same sign: each nontie differs from that directional class in a single child parity and contributes change ≤1/16 to L, whereas ξ jumps by 1/2. Using the between-class variance within the unforced part, and then its mass 1−a, gives the lower bound

      a/4 + (49/256) b(1−a−b)/(1−a).
   
  Here x′=a. It remains to show S+4a(1−a)+(49/16)b(1−a−b)/(1−a)≥1. For a=uv, b=(1−u)(1−v) we have S=2−4(a+b)+4(a−b)². Hence the inequality reduces to

      1−4b−8ab+4b² +(49/16)b(1−a−b)/(1−a) ≥0.

  For fixed b the left side decreases in a, since the nonconstant derivative is −8b−(49/16)b²/(1−a)². Feasibility gives a≤(1−√b)². Substitute a=(1−t)², b=t² and multiply by the positive 8(2−t), obtaining polynomial
     
      16−8t−143t²+303t³−192t⁴+32t⁵.
   
  In degree-five Bernstein coordinates on [0,1/2] and [1/2,1], respectively, its coefficient lists are
  
      (16, 76/5, 433/40, 533/80, 41/10, 25/8),
      (25/8, 43/20, 221/80, 99/20, 73/10, 8).
  
  Both are positive. Degenerate a=1 is just the deterministic tie case, covered by the first-stage/one-effective-mode formulas or continuity. This completes the four-case induction.

Thus V≥W≥B_h, while the pure directional schedule attains B_h and can cancel the means asymptotically. The proof does not assume zero parity/error covariance: in a genuine mixed table that covariance need not vanish, which is why the stronger state W and conditional mean gap are needed.

## 3. Replay and scope

Run python3 verify_pairwise_parity_adaptive_four_modes_optimality.py for the exact Bernstein certificate, exact conditional mean-gap corner checks, and sampled full-tree distributions and exhaustive shallow state sets with all 16 ordered-parity tie tables. No benchmark or optimality under policies seeing additional digits is claimed. In the actual pure-tree transfer every such table is translation-equivariant on the required even periods, so the existing uniform TV and centered-moment transfer use the same physical precision assumptions as before.
