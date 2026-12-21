# Beyond the asymptotic-rank floor for ordinary square multiplication

Let M_N be ordinary square matrix multiplication of side N. Over
every field, its geometric border rank B_N (over the algebraic
closure) satisfies

    B_N ≥ N^(9/4) + N^((9/2)(√2−1)) 2^(−O((log log N)^2)).    (1)

The second power is approximately 1.863961. The implicit constant
in the lower-bound factor is absolute; the bound is for sufficiently
large N. Exact bilinear rank is at least geometric border rank, so
(1) also applies to ordinary exact algorithms and to integral split
formulas. The asymptotic exponent is still precisely 9/4. This is a
finite lower bound, not a new upper bound or an algorithm.

The two published global inputs are the all-field exact exponent
9/4, and the rectangular geometric-border upper bound with squared
log-log overhead in Uznański's December preprint. The new extraction
is below. It combines a shared-bank observation with opposed helpers,
then applies them to a *rectangular multiplication* auxiliary, not
only to grouped one-slice dots.

## 1. Two opposed shared helpers transfer any auxiliary certificate

Suppose T and U both have geometric border-rank certificates of
length at most r. Let the first two physical dimensions of T be a,b,
and let the third dimension of U be p. Then

    T ⊕ U  is a degeneration of
    D_r ⊕ ⟨p,b,1⟩ ⊕ ⟨1,a,p⟩.                            (2)

Here D_r is the diagonal tensor. The two helpers share opposite
physical banks within their own sums. The first is
∑_(α,j) A_{αj} B_j C_α, the second
∑_(k,α) A'_k B'_{kα} C'_α. The symbols a,b,p denote
their dimensions matched to T's first two bases and U's third basis,
not three dimensions of either target alone.

Work first over a field of certificate coefficients, padding both
lists to r. Write the lists as

    T_λ = ∑_i a_i b_i c_i,      U_λ = ∑_i x_i y_i z_i,
    z_i = ∑_α d_{αi} z'_α .

The T and U modes are separate. Write X_k,Y_j for the respective
first and second physical bases of T, and use (a_i)_k,(b_i)_j for
their scalar coordinates. Put M_α=∑_i d_{αi} a_i b_i.

For a new parameter ε apply the diagonal leg maps giving

    ∑_i (a_i+ε x_i)(b_i+ε y_i)(c_i+ε^(−2) z_i).          (3)

Map the first helper to contribute

    − ∑_(α,j) [ (M_α)_{:,j}
                    + ε∑_i d_{αi}(b_i)_j x_i ] Y_j ε^(−2) z'_α.

The same physical Y_j is used at every α. Map the second to

    − ∑_(k,α) X_k [ ε ∑_i d_{αi}(a_i)_k y_i ] ε^(−2) z'_α.

The same physical X_k is used at every α. Both are linear maps
on the three respective helper factors. The first helper exactly
cancels the order −2 term of (3) and the x_i b_i part at order −1.
The second cancels the a_i y_i part at order −1. Order zero is
exactly T_λ⊕U_λ; the only remaining terms are order +1 or +2,
and contain the c_i rather than z_i. The cancellations are
integer identities and do not require avoiding characteristic two.

For geometric border rank, work over the algebraic closure of the
original field. Choose the usual one-parameter certificate for
each tensor, allowing Laurent coefficients over the fraction field
at a specialization, so T_λ=T+O(λ), U_λ=U+O(λ). Both can use a
common parameter after the usual reparameterization. After making
the stated cancellation over that function field, substitute
ε=λ^L for L larger than every remaining coefficient pole. Thus all
ε-positive terms vanish in the limit, even when both input
certificates have poles. Equivalently truncate each Laurent
coefficient after the finite order needed. This is the same
two-parameter specialization used in Alman–Li, Corollary 18.
It proves (2) for the geometric model. No input algorithm is
obtained from an inequality in the opposite direction.

Specializing U to independent dot products on disjoint blocks of
the r slots yields full returned widths r_α, with no per-block
dimension loss. Those widths use both helpers, unlike the
one-helper variant with a nullspace loss. The more important
choice here is unrestricted U: the coefficient list d_{αi}
need not be block diagonal or sparse.

## 2. The square spectral maximizer has three equal wire weights

Strassen duality gives a normalized character φ attaining
N^(9/4) on M_N, over the algebraic closure. Its three wire
weights θ_i are nonnegative and add to 9/4. By multiplicativity,
the value on ⟨u,v,w⟩ is u^θ1 v^θ2 w^θ3. To identify this
maximizer's weights, only the rectangular upper bound near the
square is needed, not a rectangular lower bound. In the region
where the inverse-side triangle inequalities hold, that upper
bound is

    Ω(A,B,C) = (A+B+C)/2 + (AB/C + AC/B + BC/A)/4.

Thus θ·(A,B,C) ≤ Ω(A,B,C) for positive exponent triples in a
neighborhood of (1,1,1); this follows by applying φ to the
published all-shape border bound, dividing by the log side scale
and taking the limit. Integer rounding does not change it.
Equality holds at (1,1,1). Vary each coordinate in both
directions. Since Ω is differentiable there, each θ_i equals its
corresponding derivative, namely 3/4.

With r=B_N, take φ of (2) for T=M_N. Its helpers each have
φ-value (N²p)^(3/4). So for any U with third dimension p and
border rank at most B_N,

    B_N ≥ N^(9/4) + φ(U) − 2(N²p)^(3/4).                 (3a)

## 3. Rectangular auxiliary with slack and a quantified finite gap

Set δ₀=3√2−4>0, so δ₀+δ₀²/8=1/4. Let
ε=K(1+log log N)^2/log N, for a sufficiently large absolute K.
Use logs in one fixed base. For all sufficiently large N put

    γ=2+ε,       δ=δ₀−2ε>0,
    t=floor(N^γ),  s=floor(N^δ), U=⟨s,t,s⟩,  p=s².

The reciprocal triangle condition holds for (γ,δ,δ). Its
rectangular upper exponent is γ+δ+δ²/(4γ), which is at most
9/4−ε since 0<δ≤δ₀ and γ≥2. Uznański's all-shapes border
theorem is uniform and adds only O((log log N)^2) in log rank
to this bound at scale N. Rounding down t,s is safe by padding
to the nearest enclosing dyadic dimensions; their log changes
are O(1) and Ω has bounded derivatives on the relevant compact
neighborhood. Consequently U has geometric border rank at most
N^(9/4), for K large enough. The known baseline B_N≥N^(9/4)
therefore supplies the certificate budget in (2).

By the previous section φ(U)=(ts²)^(3/4). Its ratio to the
helper total in (3a) is (t/N²)^(3/4)/2, which grows without
bound, since t≥N^(2+ε)/2. In particular the helper total is
at most half the auxiliary value at sufficiently large N.
So the extra lower bound is at least a fixed constant times

    N^((3/4)(2+2δ₀−3ε))
      = N^((9/2)(√2−1)) · 2^(−O((log log N)^2)).

This proves (1), without assuming actual finite square rank is
close to its asymptotic floor. Using exact rather than border
certificates for U would pay the larger known log-interpolation
overhead; keeping U a degeneration matters.

## 4. Scope, provenance, and replay

The standard-library checker constructs both source helper banks
as literal separated maps and verifies every order-zero tensor
coefficient and the full negatives over Z and F₂,₃,₅,₇. Auxiliary
third-factor vectors are dense and oblique; singleton group
assignments do not suffice for the tested generality. Some
fixtures include two Laurent parameters and genuine poles.
The checker is not a computational verification of the spectral
duality theorem or an explicit huge square algorithm.

Primary-source recheck, 2026-12-21:

* [OpenAI, The matrix multiplication exponent is nine fourths,
  November 24, Theorem 1.1 and Corollary 1.2](https://github.com/openai/math/tree/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026)
  is used for the exponent and its finite baseline N^(9/4).
  We do not reprove that result, nor depend on whether one also
  compares unrestricted function-on-points circuits.
* [Uznański, Thin Matrix Multiplication in O(N²) Time, December 16,
  Border rank for all shapes](https://github.com/izulin/thinmatmul)
  is used for the geometric auxiliary bound, not the less sharp
  exact-work overhead or the endpoint constant-two result.
  The statement and proof are in the author's
  [TeX source](https://raw.githubusercontent.com/izulin/thinmatmul/main/main.tex).
  See also [Amanov, van den Berg and Zuiddam](https://arxiv.org/abs/2610.30054)
  for the all-field asymptotic rectangular upper formula.
* [Alman and Li, Asymptotic Rank Speedup Theorems, Revisited,
  CCC 2026, Corollary 18 and Theorems 26, 29 and 42](https://drops.dagstuhl.de/storage/00lipics/lipics-vol383-ccc2026/html/LIPIcs.CCC.2026.36/LIPIcs.CCC.2026.36.html)
  is the free-lunch speedup antecedent. Theorem 29 uses
  independent helper dots and extracts one-slice groups;
  Theorem 42 has an outer-product target with specific structured
  slack. The present arbitrary-auxiliary extraction uses opposite
  shared banks and makes no claim to the free-lunch principle.
  Their grouped result, together with the later 9/4 theorem,
  already gives an Ω(N^(7/4)) finite additive lower bound.
* The primary [December Euclidean prices preprint](https://hexagonmath.org/2612.00226v3),
  the [current Lean speedup tree](https://github.com/thomasahle/matrix-multiplication),
  and the [uniform exponent theorem](https://hexagonmath.org/2611.00972v1)
  were checked for scope. The latter improves an asymptotic
  upper bound for arbitrary local-dimension-bounded tensors,
  not a finite lower bound for the ordinary square tensor.

This comparison uses 2025–26 arXiv, GitHub and recent primary
preprints and records the closest located antecedents. It does
not prove priority over unindexed or unpublished work.
