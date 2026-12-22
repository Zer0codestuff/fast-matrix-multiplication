# D1158 — the first continuous native-leaf mixing radius is exactly twelve over a split field

For the specific 48-leaf integral 8×8/336 formula D1046, over a
characteristic-zero field with a root of z²−z+1, the minimum number of
native leaves supporting a **continuous exact mixing of their products**
from some separated state is 12. The lower bound D1143 holds at every
separated state with up to 11 leaves, in any characteristic-zero field.
The upper bound is an explicit 12→12 rational family on precisely
one product per affected leaf. It is not a rank-335 formula,
not a lower bound for nonlocal packet refactors, and not a rational-
or real-field upper bound on this radius.

## Exact separated starting state

The twelve native leaf labels, 0-based, are

    33 34 35 37 38 39 40 41 43 44 46 47.

Each contributes one rank-one product supported in the same matched
spectral triple (the 0,0 sector of each of the three legs). The
coefficients in the pure-sector rays are the exact original native
spectral coefficients, not arbitrary independently chosen amplitudes.
From the exact physical integral D1046 tape, split its two-dimensional
vertex algebra by D1121's change of basis. For all twelve leaves,
check that all 64 possible triples of sector rays have zero coefficients
except the eight matched triples (ab,bc,ac). The eight nonzero weights
factor as x_ab y_bc z_ac by elementary diagonal rescaling. For example
fix x_0b=z_0c=x_10=1, use y_bc=weight(0,b,c), then z_1c from
weight(1,0,c), then x_11 from weight(1,1,0), and check the last equation
weight(1,1,1). This supplies an exact diagonal equivalence with MM₂.

To see explicitly that the chosen product belongs to a full native
seven-product formula, put standard Strassen product P6 into matched
(00,00,00) by its physical isotropy. In output-index convention its
factor matrices are a e₀ᵀ, e₀ bᵀ, e₁ e₁ᵀ, with
a=−e₀+e₁ and b=e₀+e₁. Take Q=I,
P with columns e₁,e₀+e₁, and R with columns e₀+e₁,e₀.
The isotropy maps (A,B,C) to
(Pᵀ A Q^(−T), Qᵀ B R^(−T), P^(−1) C R). It sends all three P6
matrices to E₀₀ and preserves the full MM₂ tensor. Apply the diagonal
weight equivalence above to the seven terms. Thus the remaining six
terms in each leaf can be frozen literally, and the transformed
separated state can be reached from D1046 by successive seven-term
within-leaf replacements. All other leaves can stay exactly original.

## Crossing and exact verification

The JSON lists each of the 36 16-coordinate factor functions as
numerator and denominator polynomials over Q(z). The parameter is y,
all denominators equal one at y=0, and all initial factors agree
coefficient-by-coefficient with the above exact matched realization.
The verifier clears the 36 denominators globally and the constant
rational coefficient denominators. It compares all 16³=4096
coefficient polynomials over the quadratic ring, not sampled values,
with maximum common denominator degree 36. The 12 complete atoms retain
their joint subtotal for every point of the regular locus.
The same is therefore true in the full 64³ space by embedding the
three sectors.

At least one factor line leaves its original plane on **every one of
the twelve labels** (20 explicit first-derivative 2×2 witnesses). A
factor stays in its original ambient sector; inside this sector its
native plane is exactly the original ray. A nonzero projective
derivative therefore certifies an actual failure of native support.
For sufficiently small nonzero parameter all products remain active
and no relabeling can identify the mixed state with a separated
one: distinct native planes are pairwise disjoint, and the finitely
many other native sectors are closed. The lower bound and exact
upper therefore concern the same local leaf-support metric.

The rational formula was discovered from a normalized implicit
series and algebraic Padé reparameterization over split primes. The
result relies on neither numerical convergence nor a formal-series
integrability guess. The exact JSON SHA256 is
`fdf7a4f008cd262b3297003b7ddc769579fdf03039b78a85fdcddaba6b3cb651`.
The separate valuation calculation D1159 finds no direct regular
specialization dropping one of these 12 products. It does not exclude
finite mergers or new replacements *after* leaving the separated locus.

Replay constructor and checker:
`OPENBLAS_NUM_THREADS=1 SYMPY_GROUND_TYPES=flint ../../../.local/env/bin/python -B verify_D1158_DPS48_twelve_product_exact_first_mixed_arc.py`.
