# NP-completeness remains at the strict physical ternary alphabet

The result of SMALL-INTEGER-REACHABILITY sharpens to **every factor coefficient in {-1,0,1} at every state**, in the physical ordinary matrix coordinates. Nonincreasing target-count reachability with unary move bound is NP-complete for ordinary integral square multiplication, already for elementary shared-factor two-product shears and merges and locally irreducible starting lists. Without a move limit it is NP-hard and in PSPACE. Neither larger factor coefficients nor a moment-curve over an extension is used. Moves remain on labelled product lists. This bound concerns an optimization graph, not the best scalar count of ordinary multiplication.

## A ternary positive certificate for the Shitov payload

Use the Boolean gates and rational bypass in SMALL-INTEGER-REACHABILITY. There are fixed signs for all Shitov σ expressions on the chosen integral Boolean witnesses (some expressions are identically zero there): each expression lies in {0,1} or {0,−1}. The claim follows from the same ordered partial sums: for each unmultiplied Boolean gate the listed prefixes are 0 or 1 on a satisfied relation, while among its multiplications by the bypass equations, only the −f prefix survives at u=v=0. The coefficient monomials and constants carry their predetermined signs. Thus each Gram entry W_ij in `U^T U` lies in an integer interval of length at most 3 known syntactically before solving the instance: its three coordinate products each have their preassigned sign and magnitude ≤1. For an original star t=(i,j), select an integer midpoint m_t of that interval, so that `q_t=m_t−W_ij` splits as `q₁+q₂` with both q_l ternary. Put m_t, rather than zero, in that star coordinate of the payload's zeroth slice; an ordinary slice shear by a mask slice leaves the rank-equivalence unchanged.

Let H index the original Shitov rows and columns. For every original star t=(i,j), adjoin an extra matrix column j'_t with **all** its H entries stars, each with its separate coordinate mask slice. Their zeroth entries are set to zero. Let the original mask label be t and the new labels be `(t,k)` for k∈H. There are `τ'=τ+|H|τ` unit masks in all; put r=τ'+3. A positive integer solution gives the original ternary 3×H matrix U. In the appended B-factor column j'_t choose a latent column z_t, zero or a signed latent unit, such that `U_i^T z_t=−q₂`; this is possible because U_i has a coordinate ±1. The three basic Gram products now use U in A and `[U,z_t]` in B and unit zeroth C factor, all ternary. For each original star, use these two terms:

```
e_i ⊗ e_j           ⊗ (e_t − e_(t,i) + q₁ e_0)
e_i ⊗ (e_j+e_j'_t) ⊗ (e_(t,i) + q₂ e_0).
```

They give the original mask at t and the new coordinate mask at (t,i). In the zeroth slice they contribute q₁+q₂ in the original star and q₂ in the new column, cancelling its basic Gram entry. Each remaining padding mask `(t,k)` for k≠i uses `e_k⊗e_j'_t⊗(e_(t,k)−(U_k^T z_t)e_0)`, again ternary. The resulting exact positive decomposition uses exactly τ'+3 products with **no coefficient 2 or 3 anywhere**.

## Padding preserves the negative implication over Z

The τ' mask slices are distinct matrix units and belong to the dyad span of any proposed decomposition of the padded payload. Project the matrix dyads to just the original nonstar coordinates of the original H×H block; this kills every mask. If the decomposition has at most τ'+3 terms, the image of the span of its dyads has dimension at most three. The zeroth-slice rank-one summands project into this image and sum to the fixed entries of the original incomplete matrix. On its specified 3×3 identity block these projected summands must span at least three rank-one contributions. Thus choose three independent nonstar restrictions from the integral zeroth-slice summands as a basis of the relevant image and rescale over Q so their projected **original H×H rank-one matrices** sum to a completion of the original specified entries. Every scaling is nonzero (otherwise the identity block would be a sum of only two rank-one matrices).

Use [Shitov, Lemma 13](https://arxiv.org/abs/1611.01559) **on that original H×H incomplete matrix**, not on the padded one. It says that every nontrivial projected original rank-one zeroth piece belongs to one of these three rational matrix rays, including its values in the old star positions. Group the original H×H pieces accordingly; the three grouped matrices have integer entries and rational rank at most one. Every such integer matrix is rank at most one over Z: choose a primitive integer vector v on its nonzero column ray and an integer row functional taking v to 1; all column multipliers are then integers. Hence the grouped sums give an integral rank-three completion of the original incomplete matrix, so the Boolean instance is positive. This argument does not assume any original-star control of the new B columns; it does not eliminate terms by dividing by nonunits. The same image dimension argument gives the unconditional lower τ'+3, and the rational bypass gives attainment over Q using a trivial all-zero extension of the rational completion. Thus the rational reference rank is exactly r=τ'+3 on every instance.

## Ternary states throughout the positive path

Use the signed Boolean-cube ballast from SMALL-INTEGER-REACHABILITY in the literal ordinary coordinates. Every residual coordinate coefficient is bounded by an absolute constant (split it into signed unit repeats) and every ballast factor is ternary. Pad the active core if needed and use its small pair-protecting stencil before the reserves, making the input active factors all ternary and pairwise distinct in each mode. Convert each of the active input and the above positive ternary target to the same signed unit expansion by successive one-axis splits and opposite cancellations. All intermediate factors are ternary. Reverse the target expansion. Unit pair births can be drawn from reserve coordinate banks. To pay for an intended split `t=t₁+t₂` sharing two factors, simply **merge t with the negative reserve −t₂**, producing t₁ and leaving the positive reserve +t₂ live. This is nonincreasing without ever creating a doubled coefficient. Assemble desired reserve factors from signed coordinate units by merging one mode at a time; all nonzero coordinates being assembled are disjoint, so the resulting factors stay ternary.

Use the following rank-three zero circuit in place of each directly visible reserve pair. Its two opposite presentations of the identity on the target and two private dummy basis coordinates are displayed as (B columns; inverse C rows):

```
((0,-1,1),(1,-1,0),(1,-1,1)); ((-1,-1,0),(0,-1,-1),(1,1,1))
((0, 1,1),(1,-1,-1),(1,0,-1)); ((1,0,-1),(-1,1,0),(0,0,1)).
```

All six B rays are distinct; all six C rays are distinct. Every ray uses a private dummy coordinate. The two ternary paths from the identity are the column shears `(modified,added,sign)`

```
(0,1,-1),(0,1,-1),(1,0,1),(0,1,-1),(0,2,1),(2,1,1)
(0,1,-1),(2,0,-1),(2,1,1),(0,2,1),(1,2,-1),(2,1,1),(2,1,1).
```

Apply the inverse shear to the corresponding opposite C row; both bases stay ternary at each step. Decode by reversing these paths and merge away the two dummy pairs, leaving the intended reserve pair. Reserve factors cannot collide in B or C across blocks since private dummy supports are disjoint, nor with the active starting tape; ballast is protected by independent quotient projections. Hence the initial list admits no immediate one/two-product shortening. The reserve padding count, positive move horizon and ambient dimensions stay polynomial. Use the same arbitrary-coefficient LP converse; it implies absence of any ternary negative path. NP membership and the unbounded-horizon statements follow as before.

## Important scope

This strict-alphabet result uses the particular completion-theoretic padding to make the positive payload ternary. The general fixed-size undecidability result still needs unbounded integer coefficients: with fixed size, count and a finite alphabet there are only finitely many states. The binary F₂ result is independent (no need to pad coefficients into ternary), and no PSPACE lower bound or fixed known endpoint theorem is asserted.
