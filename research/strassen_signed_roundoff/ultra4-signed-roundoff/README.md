# Preserving sign correlations in recursive matrix multiplication roundoff

**For stationary standard Strassen, the same signed additions and seven
products give a certified growth base below 9.656855 rather than the customary 12
in the max-norm rounding-error bound.** The analogous exact certificate
for the stationary ternary 313-product 7×7×9 rule lowers 1585 to
`sqrt(2681885147541433/2000000000) < 1157.991`. These are bounds under ordinary
relative roundoff for every addition and multiplication. No arithmetic
was added or moved to higher precision.

This is not a rank or runtime improvement; the result does not say that
floating-point errors actually grow at either base. The earlier **switched**
Strassen algorithm has a different classical coefficient bound with base 8.
Our bound below 9.656855 is for **stationary** Strassen, without switching or input
permutations. The analogous 313 bound is also for the stationary kernel,
not its separately optimized 63-state switched implementation.

For shared linear arithmetic graphs, including the existing 1,473-addition
313-product DAG, see [SHARED-CIRCUITS.md](SHARED-CIRCUITS.md). It covers
exact cancellations that can become nonzero in floating point.

## 1. Local signed Gram certificates

For an exact signed rule write a scalar output as

    C_g = Σ_r w_gr (u_r^T A) (v_r^T B).

Here A,B are the vectors of block entries. Use only coefficients 0, ±1,
and evaluate each input and output linear form with a direct signed addition
tree (no zero terms). Choose positive analysis weights λ_gr for every active
term (these are not executed). Define

    L_g[r,:] = sqrt(|w_gr| λ_gr) u_r^T
    R_g[r,:] = sqrt(|w_gr| / λ_gr) v_r^T.

The signed Gram matrix on the left is H=L_g^T L_g, with nonzero
cross-correlations where two coordinates occur in the same form. Choose
nonnegative diagonal matrices D and A satisfying

    H ⪯ D,           |L_g|^T |L_g| ⪯ A,           A ⪯ K² D.

Use analogous right-side witnesses. From x^T D x and |x_i|≤1, each
input contributes at most sqrt(tr D) in its corresponding weighted
Euclidean norm. Cauchy–Schwarz bounds the joint output with a factor

    β = max_g sqrt(tr D_left,g · tr D_right,g).

No intermediate triangle inequality over input signs is taken before the
Gram is formed. A suitable A is the diagonal of row sums of the nonnegative
Gram |L_g|^T |L_g|. It dominates that Gram by a graph-Laplacian identity.

### How to check D exactly without a semidefinite solver

1. Set D_ii=H_ii+Σ_{j ≠ i}|H_ij|. Its slack is the sum of edge terms
   |H_ij| (x_i−sign(H_ij)x_j)^2.
2. On any triangle with negative product of edge signs, consume a common
   positive edge weight t, no more than each of its three remaining weights.
   The three unit-weight edge squares dominate x_i²+x_j²+x_k². To see it,
   change variable signs to make all three edge signs negative; the sum
   then equals x_i²+x_j²+x_k²+(x_i+x_j+x_k)^2.
3. Subtract t from the three positions in D. The remaining slack is a sum
   of nonnegative unused edge terms and one square per used triangle.

All the elements of H are rational despite the square-root notation.
signed.py clears a common denominator before forming H and checks the
edge weights, signs and diagonal arithmetic exactly. For Strassen take
λ_gr=1. For the 313 rule take λ_gr=||v_r||₁/||u_r||₁. Both are fixed
before certification and are not claimed to be optimal. In the 313
example, using signed Gershgorin majorization alone gave a less sharp
certificate; verified triangle contributions lower it to 1254.146 or lower.
Weighted-triangle witnesses improve this to 1248.425. The strongest 313
witness (<1157.991) uses 126 rational diagonal slacks, each proved
strictly positive definite by integer fraction-free elimination. Numerical
barrier iterations propose the diagonals but are not part of verification.

## 2. Passing the same bound through fully rounded recursion

Use the usual relative rounding model fl(x op y)=(x op y)(1+δ) with
|δ|≤ε; means of exact sign changes and copies are not rounded. Inputs
are stored exact for the purpose of the forward bound. Exclude overflow
and underflow. Use scalar products at the leaves, not a dense BLAS kernel
with a different error model. Let q_U,q_V,q_W be the largest path lengths
from an input leaf to the top of a local left, right, and output signed
sum, respectively. Fixed balanced pairwise trees suffice. Write

    η_U = (1+ε)^q_U − 1,      η_V = (1+ε)^q_V − 1,
    F_U = (1+η_U max_g K_left,g)^L,
    F_V = (1+η_V max_g K_right,g)^L,
    G   = (1+ε)^(1+L q_W).

Then L stationary recursive levels satisfy

    ||computed C − AB||_max
       ≤ (G F_U F_V − 1) β^L ||A||_max ||B||_max.              (1)

The first-order prefactor is
ε[1+L(q_W+q_U max_g K_left,g+q_V max_g K_right,g)].
Formula (1), rather than just the first-order term, also accounts for all
cross-products of the bounded local rounding errors.

### Proof of (1)

Fix an output entry, identified by its L positional digits g₁,…,g_L.
Discard rank branches on which the exact corresponding W entry is zero;
the fixed computation does not use them in this output. Weight each remaining
complete left leaf with the product of sqrt(|w|λ) along its path; weight the
right leaf reciprocally in λ. These weights are purely for the analysis.

For a **fixed realized run**, freeze all rounding parameters. A direct signed
linear sum then acts as a linear map with each scalar coefficient perturbed
relatively by at most η_U (or η_V): the coefficient passes through at most
q_U tree additions. Perturbations may depend arbitrarily on the block entry,
the parent branch and the rest of the run. There is no statistical independence
assumption. The direct trees ensure each summed input coordinate is used
once per form; a different arithmetic graph with algebraically cancelling
multiple paths is not automatically covered.

At left encoding stage j, put the standard Euclidean norm on prefix rank
indices; for still unencoded coordinates put the diagonal weight
D_left,g_j ⊗ … ⊗ D_left,g_L. The next stage replaces the first coordinate
with a rank index and incorporates its chosen sqrt(|w|λ). For each fixed
prefix and each fixed suffix coordinate it is exactly one copy of L_g_j,
a norm contraction by the signed Gram certificate. The weighted perturbation
on that slice obeys, for any real vector x,

    ||ΔL_g_j x||₂ ≤ η_U || |L_g_j| |x| ||₂
                  ≤ η_U K_left,g_j sqrt(x^T D_left,g_j x).

Sum the squares with the unchanged nonnegative suffix diagonal weights.
Each stage has norm at most 1 for the exact encoder, at most
1+η_U K_left,g_j for the realized encoder, and deviation at most η_U K_left,g_j.
Zero diagonal weights cause no division by zero: every such coordinate is
absent from both the exact and rounded local forms by Gram dominance.
Multiplying stage bounds and telescoping gives the full left encoder norm
at most F_U, and its deviation from the exact encoder at most F_U−1.
Repeat the same argument for the right side.

Each complete product leaf reaches the specified output along a unique
recombination path, and the diagonal form pairing the two weighted leaf
vectors accounts for all the signs on that path. The exact diagonal
entries have modulus 1. Each computed entry is additionally multiplied
by the relative roundoff from its scalar product and at most L q_W
output additions; hence the computed diagonal form has operator norm
at most G and differs from the exact one by at most G−1. Subtracting the
three factors of the exact pairing, and applying the norm bounds above,
gives the prefactor G F_U F_V−1. The input weighted norm product is bounded
by the product of sqrt(tr D_left,g_j tr D_right,g_j) times the two input
max norms, which proves (1).

The diagonal certificate matters because actual rounding parameters can
change with each suffix coordinate. A non-diagonal weight on future
coordinates would couple these different slices, so the same proof would
not go through unchanged.

## 3. Precisely scoped numerical results

| Stationary rule | Direct tree depths q_U, q_V, q_W | Classical coefficient base | Certified signed Gram base | max K_U², max K_V² |
|---|---|---:|---:|---|
| Strassen 2×2×2, 7 products | 1, 1, 2 | 12 | <9.656855 | 338/239, 338/239 |
| Ternary 7×7×9, 313 products | 5, 5, 6 | 1585 | <1157.991 | 500000/133337, 160000/36667 |

For Strassen the exact worst sensitivity to independent **leaf multiplication
errors only**, with the inputs encoded exactly, is 8 at one stationary level
and 80 at two. Exhaust all sign inputs for each output digit pair after
discarding inactive coordinates (at most nine per side). The maximum
exists at signs because the objective is convex separately in each
coordinate. Tensoring the two-level maximizing sign matrices and taking all
multiplication perturbations adversarially gives a lower bound sqrt(80) on
the asymptotic base for **that restricted perturbation model**. In particular
one cannot simply use 8^L with stationary factors. This lower does not assert
that IEEE rounding can realize all adversarial signs simultaneously.

A first Strassen certificate uses only the signed-triangle rule and achieves
base 10. The stronger rational slack and exact diagonal-Gram-family
optimum 4+4sqrt(2) are proved in [STRASSEN-OPTIMAL-DIAGONAL.md](STRASSEN-OPTIMAL-DIAGONAL.md).

## 4. Replay

From this directory, using Python and the standard library only:

    python3 -B strassen_optimal_diagonal.py --verify
    python3 -B stronger313.py --verify
    python3 -B diag_opt.py --verify
    python3 -B slp.py --verify
    python3 -B signed.py strassen --verify
    python3 -B signed.py 313 --verify
    python3 -B strassen_sharp.py --verify

The main verifier checks all Brent coefficients, constructs exact rational
Gram data, checks every signed triangle and its available edge weight, and
reproduces the uniform constants. The 313 factors are read from the pinned
portable bundle in the sibling branch `ultra4-growth-313`. No C++,
third-party optimization libraries, downloads, or changing the factors are
needed to replay this branch.

## References and limits

The customary pointwise coefficient factor is from
[Ballard et al. (2016)](https://doi.org/10.1137/15M1032168).
[Dumas, Pernet and Sedoglavic](https://arxiv.org/abs/2506.19405) review the
classical stationary max-norm exponent base 12 and tighten/extend prior
bounds with other norms and algorithms. We instead retain a diagonal
Hilbert-space domination of the *signed* Gram between recursion levels
to improve the stationary max-input/max-output bound under the stated
evaluation graph, and verify it using explicit triangle decompositions.
No literature-wide novelty or optimality claim is made.
