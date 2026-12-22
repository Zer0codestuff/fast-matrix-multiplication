# The composed characteristic polynomials cannot change through third order

Over every field, in any exact ordinary Brent 3-jet through the ordered
Strassen square, each ordered atom's composed characteristic polynomial is
constant modulo t⁴. This strengthens D1109's two-jet result, still without
assuming the jet belongs to the known components. No fourth-order or
global nonescape result is claimed.

Use D1109's seven integral one-digit trace normal covectors Y_i and D795's
complete tangent span. Remove the common physical and reciprocal-scale
first derivatives by exact curves. Given any remaining 3-jet x, let y be a
conditional product benchmark matching its first derivative, as in D1109.
Column j's outer physical change and row i's inner one act linearly on each
factor according to its physical vertex; write G_j(t) and H_i(t) for their
linear actions on the three-leg *one-digit coefficient tensor*. Both
equal identity at t=0. Thus a particular input velocity at slot (i,j)
transported by the corresponding factor actions has conditional Brent
derivative (G_j⊗H_i) times the original slot derivative. At that slot,
the composed characteristic polynomial of the benchmark y is exactly
constant, since the composition is conjugate to the original composition.

## Move the trace normal with the chosen term

Fix the ordered atom (s,u) whose trace φ is to be tracked, and choose the
moving output functional

```
N(t) = (Y_s ∘ G_u(t)^(-1)) ⊗ (Y_u ∘ H_s(t)^(-1)).
```

This tracks the two gauges precisely for the **label being measured**.
Check the normal equality (d\phi_y=N(t)J_y\) modulo t², using transported
elementary matrix-pair velocities:

* At slot (s,u) both gauges cancel, so the equality is exact.
* At slot (s,j) with j≠u, the inner gauge cancels since the outer slot
  index is s; Y_u already vanishes on derivatives of every inner atom
  other than u. Both sides vanish exactly. At slot (i,u) with i≠s
  interchange the roles.
* When i≠s and j≠u, a pure Kronecker input perturbation's derivative
  factors into derivative coefficients of the single atoms i and j.
  The two normal evaluations are separately O(t), since both respective
  normals vanish on that slot's derivative at the base. Their product
  is O(t²). Sum over elementary Kronecker matrices to handle arbitrary
  four-by-four input matrices.

This is why a fixed normal alone would not have justified the third jet:
its first-order derivative matters.

## Third-order cancellation

The whole benchmark error is exactly

```
E(t) = F(y(t)) − F(x(t)) = Σ_(i,j) ΔO_(i|j)(t) ⊗ ΔI_(j|i)(t)
```

because the two single changes each sum to zero. Every one-digit
factor in this error is O(t), and its degree-one value is an isolated
physical gauge tangent, annihilated by every one-digit trace normal.
The moving normal reduces at t=0 to the fixed one, so each paired
one-digit value is O(t²). Hence (N(t)E(t)=O(t^4)).

The factor-coordinate difference h=x-y is O(t²). Trilinearity gives
(F(x)-F(y)=J_y h+O(t^4)\), and similarly
(\phi(x)-\phi(y)=d\phi_y h+O(t^4)\). Replace the latter derivative by
(N(t)J_y+O(t²)\) and use the benchmark error pairing. It follows
(\phi(x)=\phi(y)\pmod {t^4}\), the desired conclusion.

For the whole characteristic polynomial, at the benchmark P(t) is a
rank-r idempotent conjugate over the formal ring to the base projector.
The cyclic identities PA=A and BCP=BC for the three displayed factor
matrices are invariant under these gauges; therefore the characteristic
polynomial's derivative is the same scalar polynomial multiple of
dφ_y derived in D1109. The difference of its two values is its differential
on h plus O(t⁴), so the conclusion follows for every characteristic
coefficient as well. This works over finite fields and fields of
characteristic two; there is no integer division in the argument and
all matrices near identity are formal units.

Companion exact source: D1109 integer-normal replay SHA256
`34cfdc906cc866e3521431e2ba71e2e4d36fac5eb3abdd70ba0f6a23fad7c1d3`.
The claim concerns genuine feasible 3-jets; no assumption on a 3-jet
integrating to an actual full curve is made.
