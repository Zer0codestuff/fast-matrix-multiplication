# The switched Strassen forward-error bound can have a growth base below eight

For the seven-product, two-state switched Strassen kernel defined below,
we certify a max-norm rounding-error coefficient growth base of
**less than 7.748129 per original level**. This bound covers every addition,
subtraction and leaf multiplication under the usual relative roundoff
model. No multiplication, addition, coordinate permutation, or precision
was added to the kernel. Six-level groups are used **only in the proof**;
the switch state is carried across group boundaries without a reset.
Even a much smaller two-level certificate gives a base below 7.905695.

This does **not** contradict the lower bound of eight for a *different*
quantity: the sum of absolute rank-path coefficient masses. That measure
discards cancellation before applying the common input signs. It still has
base eight in exactly this switched kernel. It also does not claim that
actual IEEE rounding errors attain our bound, or that the algorithm is
faster or has fewer than seven products per node.

## The exact kernel and control

Use standard Strassen factors with zero-based products r=0,…,6, in the
ordering in the sibling branch `ultra4-signed-roundoff/signed.py`.
Use a state s∈{0,1}. State 0 calls the unmodified Strassen kernel. State 1
swaps the two columns of the right input before the local kernel, with
the corresponding swap of its two output columns. The state of product r
is s XOR 1 for r∈{0,2,3}, otherwise s. This is a D'Alberto-type
two-orientation policy, not a claim that the numbering matches any
particular published implementation of his rule. The root starts at 0.
The exact 64 tensor coefficient equations pass for each orientation.

For the familiar positive coefficient transfer, encode the original
four output entries in trace order. A heavy output (local coefficient
total 12) sends six units to each next state; a light output (total 4)
sends two. For a fixed output digit the other state exchanges heavy and
light. Thus every digit transfer has column sum eight. Relative to the
root, the maximum absolute accumulated coefficient is precisely
12·8^(L−1) at original depth L≥1, with no numerical approximation.

## Grouped signed-Gram construction

Group k consecutive levels for analysis, and let g be the k-digit output
word within a group. For every start state s, group its active macro rank
paths r by the terminal state t determined by the actual switch rule.
Each path specifies signed vectors u_r,v_r in the macro input arrays and
a signed weight w_gr∈{−1,+1} in the specified output. Each nonzero entry
of a path vector comes from exactly one sequence of local input block
indices. A leaf path likewise reaches the chosen output through a unique
sequence of output summation edges. Inactive terms have exact coefficient
zero because they are structurally absent, not because of cancellation
between multiple circuit paths.

Let a_r=||v_r||₁/||u_r||₁. Form two Grams, separately for each g,s,t,

    H_U(g,s,t) = Σ_{r:s→t} |w_gr| a_r u_r u_rᵀ,
    H_V(g,s,t) = Σ_{r:s→t} |w_gr| /a_r v_r v_rᵀ.

Take nonnegative diagonal majorizers D_X(g,s,t) ⪰ H_X(g,s,t)
with X=U,V. The exact integer certificate first takes diagonal
dominance, preserving signs when aggregating the Gram. It then uses
negative signed triangles to reduce the diagonal. See
[the triangle identity](../ultra4-signed-roundoff/README.md#how-to-check-d-exactly-without-a-semidefinite-solver).
For each side also take the diagonal of row sums of the corresponding
**absolute** Gram. Call this diagonal A_X. It majorizes the absolute
Gram in Loewner order, and A_X ⪯ K_X² D_X componentwise on the
diagonal for the constants below. This extra step is used for rounded
encodings, not assumed for their exact signed parts.

Set M_X(g)[s,t]=tr D_X(g,s,t), and let Λ_X be the largest column sum
across the nonnegative matrices M_X(g). All the following values were
obtained with exact rational arithmetic; B=(Λ_U Λ_V)^(1/(2k)).

| Group depth k | Λ_U | Λ_V | K_U² | K_V² | B (rounded upward) |
|---:|---:|---:|---:|---:|---:|
| 2 | 125/2 | 125/2 | 8/7 | 8/7 | 7.905695 |
| 4 | 29609/8 | 59203/16 | 88/57 | 656/425 | 7.799553 |
| 5 | 906343/32 | 452963/16 | 536/315 | 176/101 | 7.769777 |
| 6 | 13862845/64 | 3457873/16 | 12992/7141 | 3216/1741 | 7.748129 |

The replay uses a symmetry rather than examining redundant output words.
Simultaneous reversal of the two row/column coordinates at one digit
permutes the seven products by [0,4,3,2,1,6,5], with possible factor signs
whose product is +1. It commutes with the phase transition and holds for
both current orientations. It maps an output digit i to i XOR 3.
Apply this at independent digits, so every word is equivalent to one
over {0,1}. Diagonal majorizers for other words are transported by these
exact permutations; nothing assumes that a fresh greedy search will
make the same tie choices after a permutation.

## Why the transfer gives a fully rounded bound at any depth

Define a diagonal weight on the entire unencoded suffix for side X.
For an empty suffix use the diagonal [1] in both states. Recursively,

    J_X(s,gw)=Σ_t D_X(g,s,t) ⊗ J_X(t,w).

The diagonal weight applies to a matrix of original input variables
in positional digit order. After one macro encoding, use a direct sum
over each actual rank-path prefix, with its own terminal state t and
suffix diagonal J_X(t,w). Include sqrt(|w_gr|a_r) on each left macro
branch and sqrt(|w_gr|/a_r) on each right macro branch. These are formal
norm weights only and are not multiplied into the actual computation.

For exact encodings the map is a contraction between these two weighted
spaces: its per-terminal-state Gram is H_X(g,s,t)⊗J_X(t,w), which is
majorized by D_X(g,s,t)⊗J_X(t,w). Sum over the end states. This works
at each prefix independently, because all branches arriving in a given
state share the same suffix weight. The diagonality in the suffix allows
the same argument after perturbations that vary independently across
suffix entries and rank prefixes.

Trace now tensorizes but still remembers the state:

    tr J_X(s,gw) = Σ_t M_X(g)[s,t] tr J_X(t,w).

For m macro levels, the trace at any initial state is at most
2 Λ_X^m: the recursion starts with the vector (1,1) and every transfer
has induced 1-norm at most Λ_X. Thus the product of the original two
input norms in the analysis is bounded by

    2 (Λ_U Λ_V)^(m/2) ||A||_max ||B||_max = 2 B^(km) ||A||_max ||B||_max.

For actual rounded encoders, freeze every realized rounding parameter,
requiring only that its absolute value is at most ε. There is at most one
addition along each input coefficient path per original level, so the
relative perturbation to each nonzero macro coefficient is bounded by
η=(1+ε)^k−1. For a fixed exact input slice x, the perturbed part of the
weighted encoder is bounded in Euclidean norm by η times the absolute
encoder applied to |x|, and hence by η K_X times the D_X norm. This is
valid for any choices of errors; no independence or signs of errors are
assumed. Orthogonal direct sums over prefixes then give macro operator
norm at most 1+η K_X and deviation at most η K_X. After m macro
encodings, telescoping yields norm at most F_X=(1+η K_X)^m and
deviation at most F_X−1.

Output decoding for the fixed entry is a diagonal pairing of complete
weighted leaf vectors. Exact signs contribute unit-modulus entries.
Each actual diagonal coefficient is also multiplied by one relative leaf
product error and at most 2km output-rounding factors because an original
output sum needs at most two balanced-tree additions per path. Thus the
actual pairing has norm at most G=(1+ε)^(1+2km), and deviation from the
exact pairing at most G−1. Subtract the exact encoded pairing from the
rounded one and telescope its left encoder, pairing and right encoder.
For L=km it follows that

    ||computed C − AB||_max
      ≤ 2 (G F_U F_V−1) B^L ||A||_max ||B||_max.             (1)

The first-order prefactor is
2ε[1+L(2+K_U+K_V)]. Formula (1) is nonasymptotic and covers the
higher-order terms as well. If L is not a multiple of k, pad the proof by
a bounded remainder of r=L mod k original levels, using their absolute
diagonal Grams. The exact inequality is (1) with 2 B^L replaced by
2 B^(km) 8^r, each F_X multiplied by (1+ε)^r, and G defined
with L=km+r. No actual padding or changes to the implementation are
needed; the same exponential base applies.

The finite-roundoff factor can also be retained in the exponential.
At binary16 or finer (ε≤2^−11), the five-level constants satisfy
K_U,K_V<4/3 and B<7.77. In (1), dropping the subtraction only for this
coarse asymptotic comparison bounds the effective growth base by

    7.77 (1+ε)^2 [1+(4/3)((1+ε)^5−1)]^(2/5) < 8.

The latter follows, for example, by replacing the power 2/5 by 2 and
checking rationally at ε=2^−11. This does not claim practical deep
binary16 behavior: overflow, underflow and input rounding are not covered
by the relative roundoff model used here.

The same terminal-state argument also sharpens the fully rounded bound on
the 63-state ternary 313 controller: see [TERNARY313.md](TERNARY313.md).

## Exact replay and finite checks

    python3 -B verify.py 2 13
    python3 -B verify.py 4 13
    python3 -B verify.py 5 13
    python3 -B verify.py 6 13

This standard-library verifier checks both input tensors, the symmetry,
all path-state assignments and all signed transfer certificates with
arbitrary-precision integers. It reconstructs the rational constants and
cross-checks the saved C++ search results. The 5-level certificate contains
32 reduced output words × 2 initial × 2 terminal states, on each side.

An exhaustive sweep of all 128 two-level column-switch assignments gives
a minimum peak of exactly 62 for adversarial *leaf-multiplication errors
only* (eight assignments tie), compared with stationary 80 and the unsigned
switched coefficient peak 96. Reproduce with `c++ -O3 -std=c++17 leaf.cpp -o leaf`
and `python3 -B leaf.py --all --verify`. This is a finite
diagnostic, not the proof of (1). In particular one cannot simply tensor
a two-level 62 bound: the two input sign matrices at larger sizes need
not be separable. The diagonal-operator state transfer is the part that
proves an arbitrary-depth bound.

Prior work: [D'Alberto (2014)](https://doi.org/10.4236/alamt.2014.41002);
[Ballard et al. (2016)](https://doi.org/10.1137/15M1032168);
[Numaro's lower bound for the absolute coefficient-mass metric](https://numaro.tech/research/strassen-stability-2026/).
No literature-wide priority is claimed.
