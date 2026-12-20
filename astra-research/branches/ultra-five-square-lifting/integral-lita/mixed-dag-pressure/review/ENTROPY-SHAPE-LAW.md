# Explicit nonconvex shape law for the integral two-exit template

The two-exit example has a closed form on a full cone, not only
on the equal-selectable-axis section. Use base-two log growth
coordinates `x0,x1,z`, where `z>=max(x0,x1)` is the unselected
axis. Set `S=x0+x1`, `r=abs(x0-x1)/S`, and keep `D=3-log2(7)`,
`alpha=1-D/5`. If `S=0`, use the face exponent `z`. Otherwise
the exact two-exit exponent is

    alpha*S + z + S*psi(r).

Define `f(p) = log2(cosh(p ln 2))/5`. There is a unique negative
`p_*` solving `p_*+2 f(p_*)=-D/10`; put `q=f(p_*)` and
`r_*=-f'(p_*)`. Then

    psi(r) = [H_2((1+5r)/2)-1]/5          for 0 <= r <= r_*,
             q+p_* r                      for r_* <= r <= 1/2,
             -3D/10 + D r/2               for 1/2 <= r <= 1.

Here `H_2` is binary entropy, with base-two logarithms. The first
piece is an exact entropy curve; it is not a fitted interpolation.
At `r=0` it gives the established balanced exponent. The other
pieces give an exact continuum of genuinely asymmetric shapes.

## Reduction to a symmetric walk with a stopping obstacle

On this cone the A descendants stay in it on ideal log dimensions;
the unselected axis shrinks less than either selectable axis.
Normalize the leaf-charge recursion by
`V=2^(alpha*S+z)`, which is harmonic for A. The 28 children
of each type have total normalized weight one half. In signed
coordinates `Delta=x0-x1`, a normalized continuation thus makes
the two moves `(S,Delta)->(S-5,Delta+1)` and
`(S,Delta)->(S-5,Delta-1)` with equal weights. The optimal
B exit, using the larger selectable axis, has normalized
log-price per unit `S`

    G(r) = D * [1/5 - min((1+r)/6,(1-r)/2)].

Classical normalized price is no smaller. B's exact sharp price
was derived in `TWO-EXIT-SEPARATION.md`; no extra downstream
kernel is added. At a thin selectable axis, `r` tends to one,
and the normalized boundary exponent is `D S/5`. The face and
volume bounds agree there. Bounded actual padding can change
log dimensions along an ideal A path only by `O(1)` before a
fixed thin cutoff (the ratios all strictly contract). Prices
of the B solvers are Lipschitz in the logs and agree with face
bounds at thin widths up to constants. Thus the ideal reduction
changes no limiting normalized price. Equivalently use the
same padded upper/lower-relaxed scheme and observe that `z`
cancels on this invariant cone. At its edge `z=max(x0,x1)`
all ideal descents stay on its allowed side; the reduction
requires no prescribed data from the complementary cone.

Apply the scalar obstacle comparison from the main theorem to
the two variables `(S,Delta)`, with terminal obstacle `S G(r)`.
The normalized continuation equation is

    U_S = f(U_Delta),

below that obstacle. For an above-test the inequality is
`U_S<=f(U_Delta)`; for a below-test strictly below the obstacle
it is the reverse. The boundary is `S=abs(Delta)`, with the
stated face price. Comparison uses the same strict downward
barrier in `S`; both child moves decrease `S` by five. The
operator no longer depends on `z`, since both the normalized
transition and all normalized terminal charges in this cone
depend only on the two displayed state variables.

## Verification of the three exact pieces

Write `U=S psi(r)` and first take signed `Delta>=0`. Then
`U_S=psi-r psi'` and `U_Delta=psi'`. On the entropy piece,

    psi'(r) = -atanh(5r)/ln 2,
    psi-r psi' = f(psi').

This also follows by the binary entropy Legendre identity.
At `r_*` its derivative is exactly `p_*`, and its value is
`q+p_* r_*`. It is simultaneously differentiable in the even
extension around signed `Delta=0`. On the linear piece the
same PDE is simply `q=f(p_*)`. Its intersection with the B
obstacle at `r=1/2` gives precisely `2q+p_*=-D/10`.

For existence and size of that solution, put `a=-p_*>0`.
The function `a-2f(a)` is strictly increasing with derivative
at least `3/5`, hence there is a unique root and `a<=D/6`.
The bound `ln cosh v<=v^2/2` gives
`q <= ln(2)*D^2/360 < D/30`. Also `0<r_*<1/5`. Thus the
entropy piece is nonpositive under its nonnegative obstacle.
The linear piece lies below `D(1/30-r/6)` up to `r=1/2`, with
strict inequality before their contact. Both pieces satisfy
the continuation equation.

Beyond `r=1/2` the proposed function equals the B obstacle;
its partial derivative in `S` at fixed signed difference is
`-3D/10`, so the above-test inequality holds. At precisely
`r=1/2`, the slope in the difference variable jumps **up**
from `p_*<0` to `D/2>0`. No smooth above-test can touch such
a kink from above along that line. Below-tests require no
continuation inequality at obstacle contact. At `r_*,0` the
first derivatives agree, and at `r=1` the claimed value agrees
with the face boundary. These checks cover all points. The
unique obstacle solution is therefore the stated exact law.

## A strict numerical nonconvexity of the shape exponent

Compare growth vectors `(5,3,5)` and `(3,5,5)` with their
midpoint `(4,4,5)`. The midpoint has exponent `5+8 alpha`.
Both endpoints have exponent `5+8 alpha+8q+2p_*`, since
`r=1/4` is in the linear piece. The midpoint exceeds the
endpoint average by `D/5-4q>0.038`, certified exactly in
`verify_shape_law.py`. Thus this is a genuinely **nonconvex**
optimal exponent as a function of growth shape inside the
specified fixed-start mixed recursion. A single convex
support formula cannot solve this several-exit problem.

The library is the same integral ordinary template library in
all three comparisons. This is not a nonconvexity claim about
the unrestricted matrix multiplication exponent. In the full
unrestricted model one can tensor algorithms from different
libraries and does not have these irreversible phase restrictions.
