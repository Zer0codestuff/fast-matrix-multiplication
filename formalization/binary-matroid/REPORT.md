# Unconditional exponential lower bounds for binary matroids

## Result and scope

[BinaryMatroid.lean](BinaryMatroid.lean) removes both external mathematical hypotheses from `BinaryMatroid.binary_matroid_exponential`. Its remaining arguments are a real number `α₀` and the range conditions `1 ≤ α₀` and `α₀ < 2`. The conclusion is unchanged. The theorem `BinaryMatroid.binary_matroid_exact` specializes to exact extensions and has no parameters or hypotheses.

For every sufficiently large ground size `n`, one family of binary representations with exactly `n` labelled elements requires at least `exp (κ*n)` inequalities in any LP lift and at least that matrix order in any real PSD lift, for some fixed `κ > 0`. Both the independence and base polytopes are covered. [Formulations.lean](BinaryMatroid/Formulations.lean) defines a lift using an affine subspace with inequalities or a positive semidefinite matrix constraint and an affine image equal to the convex hull of feasible incidence vectors.

The stronger theorem covers zero-one maximization for every factor in `[1, α₀]` with the same exponent. For every fixed `β ≥ 1` the same family also gives an exponential lower bound for minimum-cost bases with costs in `{0,1}` and `{1,1+T}`. The exponent, threshold and positive integer `T` in this last statement may depend on `β`. These approximation claims use the project's definition of `Formulates`. The construction uses classical choice and proves existence. There is no verified runtime or executable generator claim.

## The code needed by the compiler

The original `GarciaStichtenoth` proposition packages an affine ring and a complete filtration of pole spaces, including dimensions after imposing arbitrary vanishing constraints. The new proof bypasses that package. [Supply.lean](BinaryMatroid/Supply.lean) asks for one linear code `D` at each scale over a single field of characteristic two. Its coordinatewise square `D²` means the **linear span** of all products of two words of `D`. For margin `δ` we require

* `dim D / m ≥ 1/2 - 17δ/4` at block length `m`,
* every nonzero word of `D²` has weight greater than `k` with `⌊k/2⌋ ≥ δm`,
* a constant `B` such that every sufficiently large `l` has a length `m ≤ l < Bm`.

[SquareCode.lean](BinaryMatroid/SquareCode.lean) sets `C = (D²)⊥` and `W = D⊥`. Then `C·D ⊆ W` by associativity inside the coordinate pairing. A failure of surjectivity of the restriction of `C` to at most `k` coordinates would give a nonzero word of `D²` supported there. Surjectivity gives the required uniform distributions for all translates of `C`.

Choose an inclusion-minimal set of coordinates that determines a word of `D`. Its indicator `s` makes the map `v ↦ s·v` injective on `D` and its image disjoint from `W`. Indeed, at each retained coordinate minimality gives a test word zero on all other retained coordinates and nonzero there. Pairing against each test word shows that `s·v ∈ W` forces `v = 0`. This supplies the compiler's full multiplication defect.

### Why ordinary distance estimates alone fall short

[Obstruction.lean](BinaryMatroid/Obstruction.lean) proves that a two-copy code `(x + eᵢ yᵢ, y)`, with `x,y ∈ D`, preserves rate and retains the original absolute primal and dual distance lower bounds at twice the length. At any coordinate where some word is nonzero, the new code has a product of weight one. Thus good primal and dual relative distance alone cannot certify the square condition. This argument leaves open other probabilistic constructions with additional product control.

## The fixed-field tower

[Tower.lean](BinaryMatroid/Tower.lean) chooses a power of two `R` with `1/(R-1) ≤ δ/8` and fixes the field of order `R²`. At level `e` the formal splitting-tuple count gives `m = R^(e+1)(R-1)` distinct rational places, separate from a rational pole `Q`. The proved genus formula gives `g ≤ R^(e+1) < δm/4`. The tuple-to-place injection, degrees, constant field and genus are all supplied by Lean proofs in the included [function-field sources](SOURCES.md).

[Goppa.lean](BinaryMatroid/Goppa.lean) evaluates the Riemann-Roch space of `bQ` with `b = ⌊(1/2 - 4δ)m⌋`. Its dimension is `b + 1 - g`. Multiplication of functions and the evaluation homomorphisms place the entire square in the evaluation code of `2bQ`, of designed distance at least `m - 2b`. Taking `a = ⌊4δm⌋` and `k = a - 2g + 1`, the integer estimates in `parameters` yield the required dimension and `k < m - 2b` with `⌊k/2⌋ ≥ δm` once `δm ≥ 2`. This proves `schur_supply` outright. The unused, stronger affine-ring interface remains available for comparison.

Consecutive lengths have ratio `R`. With fixed binary field dimension `h`, the physical construction uses `h m R²` columns before padding. The choice of level ensures `h m R² ≤ n < R h m R²` for every sufficiently large `n`. Thus the exponent remains linear in the final ground size. The supplementary growing-field Reed-Solomon theorem has a smaller exponent and is independent of this argument.

## Audit of the bounded-independence estimate

[Analytic.lean](BinaryMatroid/Analytic.lean) proves `pelleritiPokutta : PelleritiPokuttaThm31` with the original [RankEstimate](BinaryMatroid/LowerBound.lean) definition. This checks the precise estimate used here from [Pelleriti and Pokutta, Theorem 3.1](https://arxiv.org/html/2612.35578v1#S3.Thmtheorem1). The proof builds on the authors' [Lean development](SOURCES.md). This audit concerns the stated rank inequality and its application here, without assessing every other claim in the preprint.

For two finite uniform sources whose cube images are each `2d`-wise uniform, the matrix has entries `M(x,y) = f_y(φ(x)) ∈ [0,1]`, with each `f_y` of degree at most `d`. If the average of the noise operator with correlation `ρ²` applied to those functions at `ψ(y)` is at most `-δ`, then

```text
δ exp(c d (1-ρ)^(3/2)) ≤ 54 min(rank₊(M), rank_psd(M)²).
```

[Method/Printed.lean](Lemmata/BoundedIndependence/Method/Printed.lean) supplies the absolute positive constant `κ0` for `c`. Both rank estimates are proved with the project's factorization definitions. The conversion checks the following points.

1. [Walsh.uniform](BinaryMatroid/Walsh.lean) turns exact fiber counts into vanishing nonconstant low-order Walsh moments by a bit flip. Repeated source images are allowed.
2. `Walsh.degree` uses that each generating literal product reads at most `d` coordinates, then extends by linearity. `Walsh.noise_eq` proves equality of the two operators on all functions by character expansion. The squared correlation in the estimate is preserved.
3. `finite_ranks` exhibits factorizations for entrywise nonnegative matrices. This justifies converting the extended-natural ranks to natural numbers. The PSD bound uses the **square** of the rank. The affine factorization step allows the extra constant factor of size one. The lemma `absorb` turns the resulting bound involving `(q+1)²` into a positive linear exponent for `q` itself.

## Reproduction and verification

Follow [README.md](README.md) with the supplied manifest. The toolchain remains Lean 4.38.0-rc2. Mathlib and Batteries use the compatible Tau Ceti revisions listed in [SOURCES.md](SOURCES.md). All additional mathematical proofs are included as Lean sources. The original fifteen modules under `BinaryMatroid/` are unchanged.

[Audit.lean](Audit.lean) checks types separately from axioms. This matters because a theorem with an unproved proposition as a parameter could still have a clean axiom list. The original range conditions and conclusion were also compared directly with the baseline source. The conditional helper `binary_matroid_exponential_of_squares` is applied to `schur_supply` inside the proof of the headline theorem.
