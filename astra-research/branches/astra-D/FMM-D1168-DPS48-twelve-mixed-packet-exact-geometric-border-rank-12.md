# D1168 — absolute geometric border rank 12 for the minimal D1158 mixed packet

The particular constant twelve-product subtotal of D1158 has
**geometric border rank 12** over characteristic zero, and hence
ordinary rank 12. This is the tensor in that explicit support/chart,
not the rank of the whole D1046 formula, not a result about all
twelve-leaf selections, and not a bound for unrestricted 8×8 matrix
multiplication. It says that even a degeneration cannot shorten
this whole first unlocked packet.

## General saturated-image test

Let Phi(T) be any Koszul flattening taking a decomposable tensor
a⊗b⊗c to a map of rank k, whose image is

    (a wedge Exterior^p A) ⊗ c.

Here k=binomial(dim(A)−1,p) if a,b,c are nonzero. Assume we are
testing the border-rank bound r. If the flattening rank exceeds kr,
the usual linear Koszul rank bound already excludes it. Otherwise
consider the saturation stratum rank(Phi)=kr, and choose a full-size
minor to work in a local chart on it. Put S=image(Phi).
For an actual decomposition into at most r terms, linearity gives

    image(Phi(T)) ⊆ sum_i image(Phi(a_i⊗b_i⊗c_i)).

The dimension kr forces equality, all r terms nonzero, and each
individual image lying in S. Therefore every opposite dyad
v_i=a_i⊗c_i lies in the linear inverse constraint space

    L(S) = {v in A⊗C : W_u(v) lies in S for every u in Exterior^p A},
    W_u(a⊗c) = (a wedge u)⊗c.

Choose some independent inverse constraints and solve just those
for a chartwise superspace K of dimension d, containing L(S);
it is not necessary to compute the whole characteristic-zero
constraint kernel. Rank one for a dyad v∈K imposes the full 2×2
minor equations. With a basis of K they give a linear map H
on degree-two monomials in its d coordinates. Consequently
each Veronese vector of an admissible dyad is in ker H.
If T is concise in C with C-flattening rank c, r decomposable
summands must include c terms whose c_i are independent. Their
dyads v_i are independent since each a_i is nonzero and the c_i
can be separated by linear functionals. Their degree-two
Veronese vectors are likewise independent: choose a basis
including those v_i, then their squares are distinct coordinate
basis monomials, and returning to another basis acts invertibly
on the degree-two construction. Thus the necessary condition is

    dim ker H ≥ c.

This is an open obstruction on the saturation stratum. On the
open where the chosen flattening, inverse-constraint, and H
minors remain nonzero, the chart bases depend rationally on the
tensor. The C-flattening lower bound also holds in an open.
Every tensor of rank at most r in this open would have to be on
the saturation stratum by the usual upper bound kr and the lower
minor. If the above necessary condition fails throughout this
open, none of those tensors occurs there. The low-rank locus
is contained in the closed rank(Phi)≤kr locus; the chosen open
rank(Phi)=kr chart is relatively open in that closed set. So the
same obstruction excludes its Zariski closure, not just ordinary
rank r. This avoids any assumption that limits of individual
factors give independent vectors.

## Exact transfer from one residue field

Use the tensor at y=0 in the verified D1158 arc, and apply the
specified coordinate projections and a seven-row integer matrix
to get dimensions 7×8×8. For p=3, a term has Koszul rank at most
binomial(6,3)=20. At the split prime 65521 with the indicated
root of z²−z+1, the exact computation gives:

| map | rank of certified minor | determinant residue |
|---|---:|---:|
| C flattening | 8 | 39932 |
| Koszul flattening, 280×280 | 220 | 12702 |
| inverse image constraints, on 56 coordinates | 48 | 26906 |
| second compound on 36 quadratic coefficients | 32 | 7628 |

Over characteristic zero, either the Koszul rank exceeds 220
(already sufficient for border rank >11) or it equals 220.
In the latter case its 220-minor is a unit in the local coefficient
ring at the indicated prime, and the 60-dimensional annihilator
of the image commutes with reduction by solving its pivot system.
The same is true of the 48 chosen inverse constraints (even if other
inverse constraints may become independent over the fraction field).
Thus their 8-dimensional solution superspace has an integral
localized basis whose reduction spans the computed modular kernel.
Changing the basis of that space merely makes an invertible linear
change on its homogeneous quadratic coordinates. The modular
second-compound minor certifies rank at least 32 on 36 columns
in the exact chart. Its kernel has dimension at most four, whereas
the necessary bound is eight. This proves the claimed absolute
border-rank lower, including after any algebraically closed
characteristic-zero field extension. The same residue argument also
applies at the specified good split prime.

The only general ingredient attributed here is the usual
[Landsberg–Ottaviani Koszul flattening](https://theoryofcomputing.org/articles/v021a013/v021a013.pdf)
and the standard second-compound equations for rank one. The
additional test uses the saturated image rather than only its rank.
No priority claim for the abstract construction is made without a
broader comparison to saturation and prolongation methods.

D1158 input SHA256 `fdf7a4f008cd262b3297003b7ddc769579fdf03039b78a85fdcddaba6b3cb651`.
This replay's minor receipt SHA256
`b5e94bb290203fdf804808377b6663b5b8272d843188a3637122cc09c0c47aa7`.

Replay:
`OPENBLAS_NUM_THREADS=1 SYMPY_GROUND_TYPES=flint ../../../.local/env/bin/python -B verify_D1168_DPS48_twelve_packet_geometric_border_rank12.py`.
