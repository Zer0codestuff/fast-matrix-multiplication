# Exact full-orthant law via one invariant third-width floor

The entropy shape law and sharp prefactors extend from
`z>=max(x_0,x_1)` to **every** shape. No new template is used.
In the exact dyadic count model this extension follows from
a finite-scale additive inequality, not another limiting PDE.

For finite integer log sizes k_0,k_1,z, write S=k_0+k_1,
Delta=k_0-k_1 and normalize the paid scalar multiplication
count by `2^(alpha S+z)). Denote the actual normalized
optimum by W(S,Delta,z), and the unlimited-third optimum by
W_inf(S,Delta); the latter is exactly the normalized outcome
with z initially at least max(k_0,k_1). Then, at all such
integer sizes,

    max(W_inf, K) <= W <= W_inf + K,
    K = 2^[-D(z-S/5)].

These bounds also imply `0<=W-W_inf<=K`. They compare the
optimal separately paid algorithms from this same fixed library,
not unrestricted matrix multiplication.

## Finite proof

In either possible A move, S decreases by five and z by one.
Therefore `z-S/5`, and hence K, remains invariant until
the selected B finish or classical termination. As before an
A move acts on normalized charges as one fair ±1 step of
Delta. The best B finish at a given state uses

    u = min(floor(max(k_0,k_1)/3), min(k_0,k_1), z)

complete steps and then solves classically. Without the third
limit it uses u_inf, the same minimum without z. Its normalized
charge is `2^(D S/5) (7/8)^u`, which is *exactly* the maximum
of the corresponding unlimited-third B charge and K. The
classical charge is also at least K. Thus every stopping policy
has normalized charge at least K. If it treats the unlimited
width as virtual and follows the same branch labels and
stops, those virtual prices are never larger, proving the
other lower bound.

To prove the upper, follow a virtual optimal unlimited-third
A policy while its actions remain feasible. At its leaves,
execute the same stop mode, with B cut down by the actual z
if necessary; the pointwise increase is at most K. If the
policy were to continue A at z=0, stop at that node and pay
classical normalized charge exactly K. This discards the
virtual descendants, whose charges were nonnegative. It
spends at most K extra on each root-to-stopping path. Taking
the stopped fair-walk expectation gives the exact upper
inequality. This does not assume any preservation of
future subcalls across an infeasible step.

## Complete shape and prefactor diagram

For growth log coordinates x_0,x_1,z and S=x_0+x_1>0, let
`r=abs(x_0-x_1)/S` and use the explicit three-piece psi from
`ENTROPY-SHAPE-LAW.md`. The sharp exponent everywhere is

    U(x_0,x_1,z) = max(alpha S+z+S psi(r), S+(1-D)z).

When S=0 use the face exponent z. At a zero selectable axis,
psi(1)=D/5, so the first term is the largest face. At z=0 the
second term is S and dominates. These checks cover all faces.

For the exact dyadic growth sequences of the prefactor theorem:
if the first term strictly dominates and r<r_*, the count is
`Theta(2^(L U)/sqrt(L))`; if the second term dominates or
ties, or if r>=r_*, the count is `Theta(2^(L U))).
The ties here allow O(1) rounding of log widths, not arbitrary
unbounded sub-log perturbations. Where the first term strictly
dominates inside the entropy region, the same residue-class
leading constants from `SCALING-CONSTANT.md` hold because
the additive K error is exponentially smaller even after
the square-root normalization. This also yields the sharp
prefactor with linear work counted, by the face domination
proved earlier.

The proof gives a direct independent check on the viscosity
shape equation for this example and extends the explicit
nonconvex formula through the thin-third region. The maximum
of terms above is not a convex-support assertion.
