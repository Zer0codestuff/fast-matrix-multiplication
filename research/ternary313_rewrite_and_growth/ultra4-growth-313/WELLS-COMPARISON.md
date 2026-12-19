# A certified 12.446-fold separation in an error-bound coefficient at rank 313

Both algorithms multiply 7×7 by 7×9 matrices using 313 bilinear products.
For the original released Wells factors, even positive diagonal changes of
basis chosen independently at every product **cannot** drive the asymptotic
worst-output coefficient-growth base below **7871.81653**. Our explicitly
specified ternary 313 factors and 63-state rule give a base at most
**253432147/400726 < 632.43251**. The first divided by the second is
greater than **12.446**. Even the unmodified A255 stationary ternary
scheme, with base 2151, already separates these families. The switched rule
widens the separation without increasing the number of products.

This is not a statement about twelvefold observed error, speed, a new rank,
or optimality among all 313-product algorithms. Dense nondiagonal basis
changes or replacing summands of the Wells decomposition are not covered by
its lower bound. The original paper did not claim a numerical stability
record. The classical dot product was more accurate than either variant of
our ternary kernel on the finite test panel (see README.md).

## Which factors were compared?

All 313 terms of the local FMMQ1 control matched the [original pinned public
JSON](https://github.com/paradigma-inc/matmul/blob/64a363965b91d48f08ff06a4f8d22a6feb3768c1/7x7x9_m313_Q.json)
as rational rank-one tensors, allowing multiplication of a term's individual
factors by constants whose product is one, and permuting whole terms.
The raw public JSON hash is
`4bdc625fef884f2482ab077787e9ebb4f5cba2eee77f1631fd43a18e9d92ef9a`.
The uncompressed local FMMQ1 hash is
`606ea0f00bdaec7a7bf354400c0620f97fc38c4595143d8625382ab61cc14491`.
The full rational tensor independently satisfies all 194,481 coefficient
identities. The different ternary 313 decomposition here descends from the
local exact A255; its factor moves and identity were replayed as well.

## The continuous global comparison

For each product r let U,V,W denote its factor matrices in cyclic trace order
and use the entrywise 1-norm. The total mass is

    F = Σ_r ||U_r||₁ ||V_r||₁ ||W_r||₁.

For a fixed kernel, F/63 is the mean output weight, hence a lower bound on
the worst output. Under positive diagonal coordinate changes x,y,z the
three factors acquire ratios x_i/y_j, y_j/z_k, z_k/x_i, respectively.
The absolute signs of diagonal changes and permutations do not affect
the total mass except for relabeling these variables. Nor does rescaling
the three factors of a term with total scale 1. Fix x₀=y₀=z₀=1, without
loss: multiplying *all* entries in any one coordinate frame by a constant
cancels termwise in F. The remaining twenty natural logarithms θ give

    F(θ) = Σ_a c_a exp(a·θ),    c_a ≥ 0.

A single distinguished occurrence of each pure positive and negative
coordinate exponent suffices to control curvature globally: if their full
coefficients are c₊ and c₋, their Hessian contribution in coordinate i is
c₊ exp(θᵢ)+c₋ exp(−θᵢ) ≥ 2√(c₊c₋). Every other exponent contributes a
positive semidefinite matrix. In the actual replay all pure pairs have
positive weights. With mᵢ=2⌊√(c₊c₋)⌋, the global Hessian dominates diag(mᵢ).

Select any positive rational gauges (Newton iteration was used only to
choose them). F and its log-gradient g at these gauges are rational and can
be evaluated exactly, despite the logarithmic optimization coordinates. The
global quadratic tangent minorant then gives

    F − ½ Σᵢ gᵢ²/mᵢ  ≤  inf_θ F(θ)  ≤  F.

The Wells replay multiplies the third factor of each term by 9 to use integer
coefficients in the monomial expansion, then divides the resulting certificate
by 9 and the 63 output positions. Intervals below are rounded outwards:

| Fixed factors | Minimum mean over all positive real diagonal basis changes |
|---|---:|
| Original Wells 313 | [7871.81653, 7871.81662] |
| Mean-optimized local 313 | [581.23167, 581.23169] |
| Mean-optimized reference 314 | [536.29393, 536.29395] |

The continuous optimum for the 313 ternary starting factors is **not** the
coefficient base of the concrete ternary 63-state rule (≤632.43251).
Its rational diagonal candidate does not in general retain ternary entries.
wells.py also verifies the maximum single weight at the specific rational
witness lies below the certified mean lower bound; the analogous checks
hold for the other two witnesses.

## Why changing the Wells scaling at every level does not remove the lower bound

Let G(w) be the total positive coefficient weight for an output-digit word.
At a node, G(iw)=Σ_r c(i,r)G_r(w). If every allowable base has mean at least
b, induction gives average_w G_r(w)≥b^h at every child of height h. Averaging
the node over the first digit and the remaining h digits therefore yields
at least b^(h+1), independent of how each child's gauge is selected. The
maximum output weight is at least this mean, at every depth. Signed coordinate
permutations, output relabeling and summand rescalings preserve the class.
This argument assumes ordinary independent product occurrences with compatible
basis relabelings at each node, not an unrestricted persistent alternative
basis across node boundaries.

## Reproduce

    python3 -B wells.py --verify wells313.json
    python3 -B audit_wells_orbit.py
    python3 -B gauge.py --verify gauge313.json
    python3 -B gauge.py --verify gauge314.json
    python3 -B envelope.py --verify envelope313.json

The first calculation expands signed index differences into a dictionary of
monomials. The independent audit instead contracts the three factor matrices
directly, computes each gradient component from their row/column portions,
and counts each pure curvature coefficient by a matched two-index triangle.
They agree on every exact gradient coordinate, all 20 curvature constants,
and the lower bound. To repeat the optional term-by-term upstream check, supply
the pinned public JSON to `python3 -B wells.py --provenance FILE.json`.
No download is needed for the quantitative checks.

## Measured binary32 comparison at depth two

A supplementary experiment tested the same 48 pairs of 49×49 and 49×81
matrices as the ternary panel, not a new random sample. It uses the literal
published coefficients for Wells (rounded to binary32 at loading) and
nearest-binary32 scalar multiplication, balanced signed sums and no FMA.
The Wells control has its own separately searched 63-state permutation
schedule, using the same state construction and search budget. A second
control also uses the exact rational diagonal witness nearly minimizing its
mean, with the scaled factor entries rounded once to binary32. The original
and scaled native coefficient representations are each kept fixed, not
chosen case-by-case.

The ternary 313 controller had smaller peak absolute error on 48/48 cases
against both Wells controls. For the near-minimum-mean, separately switched
Wells control, the family medians of the paired error ratio
(ternary/Wells) were 0.00600, 0.00520, 0.11108, 0.00634 (in panel order).
All-input paired median: 0.00696. Classical binary32 sequential dot products
still had smaller peak error than the ternary kernel on every one of these
inputs. The figures apply to this finite panel and these evaluators only,
not to all inputs or to an optimally rounded implementation. The repeated
bounds comparison above is independent of these empirical numbers.

    c++ -O3 -std=c++17 -ffp-contract=off -fno-fast-math -DGENERAL_REAL float32.cpp -o float32-general
    python3 -B wells_trials.py /path/to/pinned/7x7x9_m313_Q.json wells_trials_phase.json --verify

The verification uses the saved child shifts directly rather than rerunning
a stochastic search. All classical gold answers use exact signed 64-bit
integer arithmetic on natively binary32-exact integer inputs.

## What happens beyond diagonal gauges?

The restriction really matters. Eleven explicitly recorded *non-diagonal*
integer shears of the three coordinate frames move the Wells factors to a
different diagonal orbit. The minimum mean in that orbit is now in
**[1723.58107,1723.58109]**, not above 7871. This is a counterexample to
extending the 12.446-fold factor to all dense changes of basis. An additional
dyadic-shear probe gives another exact Wells representative, not a global
minimum. On the finite binary32 panel, the integer-sheared, diagonally
adjusted Wells control was also given its own 63-state permutation schedule.
Our ternary 313 was more accurate on all 48 samples, with family median
paired peak-error ratios from 0.06017 to 0.08313; this is a finite empirical
comparison to this particular dense control.

A different theorem does cover **every orthogonal change of basis**, including
arbitrary dense real rotations independently chosen at each recursive node.
For every matrix F the entrywise 1-norm dominates its nuclear norm, by the
triangle inequality applied to its coordinate matrix units. Left and right
orthogonal transformations preserve its singular values. Therefore each
term contributes at least ||U_r||_* ||V_r||_* ||W_r||_* to the mean numerator
in every orthogonal coordinate system. For every one of the 939 original
factor matrices, orthogonal.py supplies a rational dual contraction J/16384:
it checks (16384)^2 I−JJᵀ is positive definite by exact fraction-free
elimination and sums the resulting lower bounds
⟨F,J/16384⟩ ≤ ||F||_*. No singular value approximation is trusted by the
checker. The 313 summed products, normalized for the factor of 9 and the
63 outputs, give a rigorous lower bound **799.10068** for the per-level
coefficient-growth base throughout this class. Thus the same explicit ternary
rule is **over 1.263 times lower even than every orthogonal-coordinate Wells
schedule**, without asserting the 12.446 factor there. This lower bound also
holds for arbitrary node-by-node mixtures of purely orthogonal changes and
monomial changes because both classes have the stated lower bound. It does
not hold by this argument for arbitrary compositions of the two kinds
*at a single node*, which can generate unrestricted dense bases.

More generally, if the three invertible coordinate maps at a node have
spectral condition numbers κ₁,κ₂,κ₃, its mean is at least the certified
orthogonal lower bound divided by κ₁κ₂κ₃, since
||P X Q||_* ≥ σ_min(P)σ_min(Q)||X||_*. This is useful only for
well-conditioned frames and is not an unrestricted GL lower bound.

    python3 -B dense_probe.py --verify dense_wells313.json
    python3 -B dense_cont.py --verify dense_dyadic_wells.json
    python3 -B orthogonal.py --verify
    python3 -B wells_trials.py /path/to/pinned/7x7x9_m313_Q.json dense_wells_trials.json --verify --dense
