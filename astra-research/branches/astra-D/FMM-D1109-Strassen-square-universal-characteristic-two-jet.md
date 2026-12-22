# The composed characteristic polynomials cannot change to second order at Strassen square

For **every field** and every exact Brent 2-jet through the ordinary
ordered 49-term Strassen square, the characteristic polynomial of the
cyclic product of the three factor matrices in each ordered atom is
unchanged modulo t³. In particular every term trace is unchanged modulo
t³. This is a restriction on *all* feasible jets, not just on the
components already exhibited, and holds for formal arcs as a consequence.
It is not a third- or higher-order statement, a local classification,
or a claim about finite degenerations.

## Integral one-digit normals

For each of the seven standard Strassen atoms s let φ_s=tr(A_s B_s C_s),
and let J₁ be the 64-equation, 84-variable Brent derivative. The independent
exact verifier gives a functional Y_s on the coefficient tensor such that
dφ_s=Y_s J₁. All seven Y_s have integer entries of absolute value ≤2 (no
reduction denominators); all 588 gradient coordinates are checked exactly.
Consequently Y_s annihilates the image of the variation of **any individual
atom** under a physical vertex gauge, even when only that atom, not the
whole Strassen tape, is changed. The gauge preserves its own cyclic trace,
and leaves each other atom's trace alone. The program also independently
checks these 588 normal evaluations for the elementary vertex generators.

At the square, reorder coefficient indices by their two Kronecker digits.
Then Y_s⊗Y_u is a normal functional for the derivative of the individual
trace φ_(s,u). This follows by testing one factor variation at one slot:
decompose an arbitrary matrix perturbation into elementary Kronecker matrix
pairs, and both the one-mode derivative and the trace pairing factor as
products of their respective one-digit pairings. Therefore the equality of
the two linear forms holds on every entry, not only on gauge directions.

## Mixed benchmark and cancellation of every quadratic trace defect

By D795, over every field the tangent of the square is spanned by physical
global gauges, reciprocal scalings, and the two families of conditional
one-digit gauges (conditionally on the other digit's label). Remove the
global and reciprocal first derivatives by exact gauge curves. This
preserves the characteristic polynomials in question. The t-velocity of
any remaining exact 2-jet is now matched by the following not-generally-
exact benchmark: in every slot (i,j), take the Kronecker product of
the outer Strassen atom i in column j's independently gauged outer
algorithm and the inner Strassen atom j in row i's independently gauged
inner algorithm. This benchmark keeps each atom's composed characteristic
polynomial *exactly*, whether or not its full sum is the target.

Write the changes of the *whole* one-digit atoms as ΔO_(i|j)(t) and
ΔI_(j|i)(t). In the full benchmark error, the terms with only one change
sum to zero by the exact row/column gauge identities. The remaining error
is exactly Σ_(i,j) ΔO_(i|j)(t)⊗ΔI_(j|i)(t). Its t² coefficient is annihilated
by each Y_s⊗Y_u: both factors are first-order isolated-atom physical
variations, each of which is annihilated by all one-digit trace normals.
In fact the whole benchmark error pairing is O(t⁴) since each paired
one-digit linear factor is O(t²).

The actual exact jet differs from the benchmark first at order t². If that
difference in factor coordinates is t²H, then J₂H is the negative of the
benchmark error coefficient. The difference of individual traces at order
t² is dφ_(s,u)(H)=(Y_s⊗Y_u)(J₂H)=0. This explicitly handles a feasible
second-order correction coming from outside the conditional chart.

## Whole characteristic polynomial, not just ordinary trace

At the base, the cyclic product P=ABC of any term is a nonzero idempotent
of rank r∈{1,2,4}. In each base Strassen atom the cyclic identities
PA=A and BCP=BC hold, as do their cyclic variants. These identities persist after tensoring two atoms. For an
arbitrary factor variation `dot P` in the composition,
tr(P·dot P)=tr(dot P), by linearity and these identities in each of the
three factor positions. Differentiating det(zI−P) with respect to the
factor entries gives
```
d(det(zI−P)) = −z^(4−r) (z−1)^(r−1) · d tr(P).
```
Indeed the resolvent is P/(z−1)+(I−P)/z; the second trace term vanishes.
The displayed final polynomial identity uses no scalar division and so
holds in every characteristic. The same normal-covector argument now
kills the correction H’s entire characteristic-polynomial jet, while the
benchmark's polynomial is exactly constant.

Replay: `OPENBLAS_NUM_THREADS=1 SYMPY_GROUND_TYPES=flint ../../../.local/env/bin/python -B verify_D1109_Strassen_square_characteristic_two_jet.py`.
Artifact SHA256 `34cfdc906cc866e3521431e2ba71e2e4d36fac5eb3abdd70ba0f6a23fad7c1d3`.
D795 supplies the exact all-characteristic frame for every tangent vector
of the square; Vermeylen Table 4.1 previously supplied the characteristic-
zero Jacobian rank, which is not the new conclusion.
