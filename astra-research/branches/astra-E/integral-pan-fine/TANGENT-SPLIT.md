# Exact local rigidity of the Fano×MM₂ fine lift

Let n=m+1 with m≥4. Let θ_1,…,θ_m be the coordinate vectors in K^m
and θ_* = −Σ_i θ_i. The centered-diagonal tensor is C_n=Σ θ_i^(⊗3).
The oriented Pan Fano sector is the n=8 case. The literal fine
Strassen construction of C_n⊠MM₂ has 7n atoms, indexed by one
centered coordinate and one rank-7 MM₂ atom. Reducing the n=8 lift
from 56 to 55 would improve the leading cost if justified in a
physical strict ternary chart; the following obstruction instead
kills perturbation of its native factor tape.

In each pair of fine modes, the seven Strassen pair dyads are
linearly independent (see the exact seven-column computation).
A first-order variation of the factor tape in the three modes
therefore gives, for any single block and mode, an injective map
from the seven varied fine vectors to the fine 4×4×4 tensor.
The ordinary θ_i-blocks can contribute to first order only at coarse
coordinate triples where a pair of the coordinates equals i.
Use an all-distinct coarse coordinate triple (x,y,z): only the
θ_* block contributes. Absorbing the fixed signs of θ_*, the
linearized equation on that coarse coordinate becomes
    τ_A(x) + τ_B(y) + τ_C(z) = 0 .
For any x≠x', choose y,z both outside {x,x'} and distinct; m≥4.
Subtract the two equations to conclude that τ_A(x) is constant
in x. Likewise τ_B and τ_C. By pair-dyad injectivity, the varied
factors of the θ_* block all stay on its original coarse line.
The sum of its three fine variations is zero, so its contribution
to the linearized equality is zero on *all* coarse positions.

Now test a coarse position with two coordinates equal to i and the
third x≠i. The only possible variation comes from the regular block i,
on the third leg. That component is zero by the same injectivity.
Therefore all regular block variations stay on their original
coarse lines as well. Finally positions (i,i,i) give the independent
fine rank-7 tangent conditions in each block. This proves an exact
splitting of the tangent space for every n≥5; it does not use a
random Jacobian or an unproved stability assertion.

Over C,
the fine rank-7 tangent after fixing both scalar gauges has
dimension 9. The 12 explicit physical-gauge derivatives after atom-scaling
normalization have rank 9, and the exact rank-61 Jacobian on 70
variables verifies the upper bound (rational_tangent.py). An independent
3-vertex gauge for each block therefore supplies a smooth family of
dimension 9n attaining the tangent dimension at the native point.
Over C the affine factor-fiber is smooth at the native point and
has exactly that local solution germ. Its irreducible component
through that point is the closure of the separate fine-gauge
family, and all its factors retain their original coarse lines
there (closed linear constraints).

No finite-factor point on that component drops any slot: the n
coarse terms θ_i^(⊗3) are independent, so each fixed coarse block
must still realize an exact MM₂ with its seven atoms. The known
rank 7 of MM₂ forbids a zero product in that block. This excludes
a rank-55 degeneration along the finite native component of the
Fano fine lift, not a component of some other decomposition, a
pole-cancellation construction, or a new coefficient stencil.

A contrasting small case is real: already n=4 has gauge-fixed
nullity exactly 50 (only 36 are explained by the four independent
fine gauges) at the displayed native tape; n=3 has nullity at
least 64 (27 explained). Exact rational certificates for both statements are in
rational_tangent.py and rational-tangent.log. They do not automatically integrate to new exact formulas.

This is a direct proof for the precise centered product under
consideration, not a claim of general Kronecker rank multiplicativity.
