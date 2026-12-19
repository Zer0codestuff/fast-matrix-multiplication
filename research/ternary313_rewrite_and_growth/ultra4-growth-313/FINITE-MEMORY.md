# Why a finite recursive permutation rule cannot always attain the best growth rate

**Claim.** Fix an exact bilinear matrix multiplication rule with nonnegative
rational coefficient weights. At each product occurrence allow independent
permutations of the output rows and columns, together with the corresponding
input permutations. Let q be the number of outputs, μ their mean total
coefficient weight, B the largest single weight, and D any positive integer
clearing the denominators of the weights. If μ ≥ B and Dμ is not an integer,
then no deterministic, time-homogeneous finite-state controller attains
the unrestricted asymptotic coefficient-growth base μ. Its base is strictly
larger, however many finite states it uses. Finite controllers have infimum μ,
not a minimum. This last assertion is about controllers of unboundedly large
finite size, not about any one implementation.

Here coefficient growth is the positive weight in a normwise roundoff bound.
It is not the measured error, the multiplication rank, the running time or the
exponent of matrix multiplication. The controller reads the product index
and its current state, not the contents of the matrices. A finite-period clock
is included by adjoining its phase to the state. An unbounded clock, an
unbounded product history, or replacing the fixed kernel by a different kernel
is not part of this theorem.

## Transfer proof

For a fixed output digit i and rank-one product r put

    c(i,r) = |w(i,r)| ||u_r||₁ ||v_r||₁.

At state s let π_s be its output permutation and f(s,r) its prescribed child
state. Form the finite nonnegative integer matrices

    A_i[s,t] = D Σ_{r: f(s,r)=t} c(π_s(i),r).

Let w=i₁…i_L be an output word and A_w its ordered matrix product. The
scaled coefficient growth for that word is x(w) = e₀ᵀ A_w 1, with e₀ the
initial state. Write β = limsup_L max_w x(w)^(1/L) / D. Every row of
Σ_i A_i has sum qDμ. Thus summing over all q^L output words gives the
exact mean: q^(-L) Σ_w x(w) = (Dμ)^L.

Choose an integer p≥2 with a=q(Dμ)^p nonintegral. Such a p exists: a
prime in the reduced denominator of Dμ eventually occurs to a higher
power than in q. For the finite nonnegative integer matrix

    H = Σ_i A_i ⊗ … ⊗ A_i    (p copies; the same digit in every copy)

we have e_(0,…,0)ᵀ H^L 1 = Σ_w x(w)^p. Jensen's inequality and the
peak bound give

    a^L ≤ Σ_w x(w)^p ≤ q^L (max_w x(w))^p.

The exponential limsup of the middle sequence is the spectral radius R of H
restricted to tuples reachable from (0,…,0) by positive edges. For completeness:
the upper bound is the matrix norm of that restricted power. For the lower
bound, positive paths reach a strongly connected component of maximal Perron
radius. On that component, its positive Perron vector is bounded above by a
constant times 1. This gives the matching lower rate after a fixed prefix.
No irreducibility of the full tensor transfer is assumed.

Consequently a ≤ R ≤ q(Dβ)^p. R is the nonnegative Perron eigenvalue of an
integer matrix and hence an algebraic integer. A rational algebraic integer
is an integer (rational-root theorem). If β=μ this forces R=a, a rational
noninteger, which is impossible. In particular β>μ. This proof itself uses
only the mean lower bound; the condition μ≥B identifies the unrestricted
optimum as that mean.

**Why the infimum is still μ.** The established unrestricted theorem gives
infimum max(μ,B): [Numaro, NUMARO-2026-024, “The fixed-formula result”](https://numaro.tech/research/strassen-stability-2026/).
Its proof uses independent transitive output relabelings at nodes. Rectangular
outputs admit the same transitive action by unrelated cyclic row and column
shifts; neither the word recurrence nor the moment proof needs square sides.
Specifically, for θ>max(μ,B) and fixed digits, independently uniform node
shifts give normalized weights b_r=c(π(i),r)/θ, with EΣb_r=μ/θ<1 and
max b_r≤B/θ<1. The pth moment of normalized growth is uniformly bounded in
depth: in the multinomial recurrence the pure p powers have multiplier
EΣb_r^p<1, and all mixed powers use bounded moments of smaller order by
independence of the child trees; the first moment is ≤1. For any θ′>θ choose
p with q(θ/θ′)^p<1. Markov's inequality and the union bound on all q^L
words give a summable failure probability at threshold (θ′)^L. Taking a
countable sequence θ′↓max(μ,B) gives an infinite realization of that
asymptotic rate. The lower bounds are averaging and following the largest
single weight one digit at a time. This unrestricted theorem and its moment
argument are **prior work**, not a new claim.

For any ε>0 choose a finite depth k and an output-permuted tree with peak
at most (μ+ε)^k. Repeat this finite block. Its coefficient-growth maps
multiply between complete blocks, with bounded residual cost from at most
k−1 leftover levels. A controller needs only the length-<k product address
within a block, including its depth; this uses finitely many states and
has asymptotic base ≤μ+ε. The nonattainment applies even to this family.

## A (usually tiny) uniform gap for bounded state budgets

If a controller has ≤s states, let n=s^p, b be the reduced denominator of
a=q(Dμ)^p, E=max_i Σ_r c(i,r) and U=q(DE)^p. Its reachable moment transfer
has size n′≤n and maximum row sum ≤U. At the rational point a its monic
integer characteristic polynomial has absolute value ≥b^(-n′). Every
eigenvalue of this transfer has modulus ≤U. Factoring off its Perron root R
therefore gives

    R−a ≥ 1 / [b^n′ (a+U)^(n′−1)].

For nonzero cleared integer weights in matrix multiplication here a+U≥1;
substituting n for n′ weakens this into a common positive lower bound.
This is a nonasymptotic obstruction, not a practical estimate of the precision
needed in a floating-point implementation.

## Applications

- The locally replayed rank-313 ternary 7×7×9 rule in meanreflect313.json has
  q=63, D=1, μ=39761/63, B=128. Here p=2 already suffices. The optimum
  per-output relabeling base for these fixed factors is 631.126984…; no finite
  controller achieves it. The explicit 63-state controller lies very close.
- The matched ternary rank-314 reference, also transformed before the test,
  has μ=37269/63, B=128 and the same obstruction. It has *lower* growth on
  this measure, despite using one more multiplication.
- The published [dyadic 3×3 seed 9537](https://numaro.tech/assets/research/strassen-stability/growth-evidence.json)
  has μ=319/18 and B=8. Since all weights after dyadic scaling are dyadic,
  one can take D to be a power of 2. Dμ retains a factor of three in its
  denominator. This proves that **no finite controller realizes 319/18 on
  those fixed factors**. The previously reported 36-state upper estimate is
  consistent with the obstruction; this does not exclude other 3×3 formulas.
- The obstruction does not rule out an optimal finite controller for ordinary
  Strassen where μ=8: a historical rule indeed attains this base.

## Context and scope of originality

Ballard et al. provide the nonuniform-recursion coefficient expression and
review D'Alberto's Strassen switches ([SIAM 2016](https://doi.org/10.1137/15M1032168)).
[Numaro's earlier result](https://numaro.tech/research/strassen-stability-2026/)
already provides the unrestricted max(mean, single-weight) formula and a
finite 3×3 controller. Tensor powers to bound product growth are standard;
see [Jungers and Protasov](https://doi.org/10.1137/090777906). The contribution
in this note is applying the integrality of a synchronized moment transfer to
exclude **every finite controller attaining a specific unrestricted optimum**,
and giving verifiable rectangular witnesses. No broad priority claim is made.

## Independent proof without synchronized tensor powers

Restrict the controller to any reachable closed strongly connected component
of the union of positive digit edges. The summed transfer divided by qDμ
is row-stochastic on this component. If β=μ, products of the normalized
digit matrices M_i=A_i/(Dμ) have joint exponential rate at most one there:
each state is reachable from the original root along a fixed positive
prefix. Every normalized product then has spectral radius ≤1, by repeating it.
For states j,k choose a product Q with Q[k,j]>0. For every product P,
the diagonal entry of PQ at j is at least P[j,k] Q[k,j]. Since the Perron
radius dominates any nonnegative diagonal entry, P[j,k] ≤ 1/Q[k,j]. Thus
the normalized semigroup is bounded on this component (even if it is not
irreducible on arbitrary linear subspaces). In the equivalent norm
||v||* = sup_P ||Pv||∞, including the empty product, each M_i is
nonexpansive. If ρ(M_i)<1, some power strictly contracts in this norm.
Averaging all words of that length then gives a strict contraction, because
all other words are nonexpansive. But the averaged matrix is a power of
the stochastic digit-mean matrix, fixing 1. Contradiction. Hence every
digit matrix on this component has spectral radius 1 when normalized,
so each integer principal submatrix of A_i on the component has the rational
nonintegral Perron eigenvalue Dμ. This is impossible.
