# The best separate diagonal signed-Gram certificate for stationary Strassen

In the fully rounded direct-tree error bound proved in README.md, one can
use a rational growth base

    33461/3465 < 9.656855

for unmodified stationary Strassen, instead of the customary 12.
The squared perturbation constant for either encoder is 338/239. The
number of products and the floating-point graph are unchanged. Only the
analysis is sharpened. The exact best diagonal-Gram base in this framework
is 4+4√2. This does not claim optimality of the true max-norm rounding
error or exclude certificates using a different proof technique.

## Upper bound: exact rational witness

For diagonal output C₁₁, label the four active left factors as

      r0    r3   r4    r6
      a+d    d   a+b   b−d .

The matched right forms are

      e+h   g−e   h    g+h .

Choose λ₀=λ₆=1, λ₄=y, λ₃=1/y. The right factors, with reciprocal weights,
are the same weighted Gram up to signs and relabeling (a↦e, b↦−g, d↦h,
with terms r3 and r4 interchanged). The other diagonal output obeys the
same calculation by a coordinate permutation. The signed left Gram has
trace 4+1/y+2y. Its three off-diagonal magnitudes are y, 1, 1, with
negative sign product. Change variable signs so all off-diagonals of
the Gram become negative. The slack to a diagonal majorizer
has off-diagonal entries y,1,1, so it can be exactly the PSD matrix

    (sqrt(y), sqrt(y), 1/sqrt(y)) (sqrt(y), sqrt(y), 1/sqrt(y))ᵀ.

This contributes 2y+1/y to the diagonal trace. Off-diagonal output digits
use only two rank terms; the verified rational row-sum certificates are
strictly smaller than this diagonal-output bound. Take y=70/99 to get
33461/3465. The verifier represents the rank-one slack as y rrᵀ with r
rational, so it does not depend on floating-point square roots.

## Lower bound within this framework

Let f(λ) be the least trace of a diagonal PSD majorizer of the active left
Gram. By semidefinite duality it is the supremum of tr(H X) over
positive semidefinite X with diag(X)=1. Strong duality holds: the primal
allows a sufficiently large scalar diagonal with strictly positive slack,
and the dual allows the identity. Equivalently optimize over unit-vector
correlations. Each tr(H X) is a positive linear form in λ with nonnegative
coefficients (sum of λ_r times squared norms of vector combinations).
Therefore x↦log f(exp(x)) is convex by log-sum-exp and taking a supremum.
For C₁₁ the right optimum with the reciprocal weights is f(exp(−P x)),
where P exchanges r3 and r4, by the explicit signed variable relabeling
above. The sum of the two log traces is symmetric under x↦−P x. Averaging
x and −P x cannot increase it. Thus the product of the two smallest
traces is minimized with λ₀=λ₆=1 and λ₃=1/λ₄ as above.

In the resulting Gram take X to be the correlation matrix of three unit
vectors. After switching signs all triangle off-diagonals of H are
negative. If the two endpoints of the weight-y edge have inner product t,
take the third vector opposite their sum. Its two unit-weight edge
contributions are then maximized. Setting l=sqrt(2+2t) gives the full
off-diagonal contribution

    max_{0≤l≤2} (2l − y l² + 2y).

For y≥1/2 its maximum is 1/y+2y. The rank-one slack above attains the
dual lower bound. Consequently each trace is at least 4+2/y+4y,
with equality minimized at y=1/sqrt(2), giving 4+4sqrt(2). For y<1/2
the maximum is 4−2y; including the Gram trace gives >10, so this region
cannot improve the bound. The off-diagonal outputs at y=1/sqrt(2) are
bounded by a separate exact diagonal certificate. Each off-diagonal output combines
a product with one unit form and a product with one two-entry signed form
on the other side. The two left weights are y and 1/y as above, and the
left certificate trace is 4y+1/y; the right has the same value.
At y=1/sqrt(2) this is 3sqrt(2), strictly less than 4+4sqrt(2).
This proves exact optimality in the specified diagonal-Gram family.

The exact maximum coefficient for an adversary perturbing **only** the
scalar leaf products is smaller already at one level: 8 versus 9.656….
At two levels both sides share all signs and the exact peak equals 80,
not 8². See README.md for the model distinction and exact check.

## Replay

    python3 -B strassen_optimal_diagonal.py --verify
