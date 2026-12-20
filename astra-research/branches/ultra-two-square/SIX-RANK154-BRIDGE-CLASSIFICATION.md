# Local one-surplus bridge classification and exact six-square tests

No ordinary six-square record improved: 153 products remains the best
verified count. The comparison is the [Lille 153 coefficient
file](https://fmm.univ-lille.fr/6x6x6.html) and the [Leaps in Bounds
exact entry](https://leapsinbounds.org/constants/matmul-rank-6-6-6/).
The following concerns narrowly specified local bridges and diagonal
pencils, not the unrestricted rank of 6×6 multiplication. No historical
priority is asserted.

## Exact one-surplus rigidity for diagonal pencils

Let the native packet have tensor
`Σ_i ℓ_i ⊗ e_i ⊗ e_i`, with distinct projective nonzero `ℓ_i`.
Assume an active `n+1` term representation over an infinite field.
Every genuinely coupled change is confined to a single projective
collinear packet of native output rays; trivial splitting of one native
term is allowed. In particular with no three of the native output rays
collinear, one surplus product cannot mix three native labels in this
model. Over a finite field the same containment follows after extension
and applies to a native field representation as well.

**A correction with two nontrivial supports.** Remove a term
`c ⊗ uv^T` with each support of size at least two. The leftover tensor
has rank at most n and both paired margins still n. Indeed a common
left kernel x would imply `x_i ℓ_i=(x^T u)c v_i`; if `x^T u=0` then
x vanishes, and otherwise two nonzero v_i require two distinct native
rays to be proportional to c. The right proof is identical. Hence a
rank-n formula has paired factors forming bases and the corrected
pencil has a generic invertible slice.

Choose a reference slice avoiding the original and corrected
singularities, and with `a_0=c(ref)≠0`. Diagonal rescaling makes the
original reference I. Write the original other diagonal slices as
`D_h=diag(d_hi)`, the correction slice coefficients as a_h, `K=uv^T`,
`ρ=1−a_0 tr K`, and `W_h=a_0D_h−a_h I`. Then the right-normalized
corrected slices are exactly `D_h+W_h K/ρ`. They commute because the
n-term residual has a simultaneous paired diagonal decomposition.
In an entry (i,j) with `K_ij≠0`, divide the commutator by K_ij and
compare two j in the support of v. The two K-factor term is independent
of j and cancels. The remaining relation says the vector
`(W_h,ii)_h` is collinear with every difference of the corresponding
normalized native array columns d_j. Transpose gives the converse.
The normalized native arrays at distinct projective rays are distinct.
Thus both support sets, together with the normalized c, lie on the same
affine line. The correction is supported inside the corresponding native
projective collinear block.

Enlarge that block to *all* native rays on the line. The remaining
normal slices on the block are affine combinations of I and one fixed
matrix; their joint spectral tuples are on the same line. Outside
coordinates have distinct joint tuples off the line. A simultaneous
paired eigenbasis must therefore pin each outside coordinate. This
proves that an n+1 representation with a correction of the stated kind
cannot conceal a different off-line change in its other terms.

**Only row or column stars.** Otherwise each term has a paired factor
supported on one coordinate, so can contribute to at most one diagonal
cell. To cover n nonzero diagonal cells, the extra term either has no
diagonal cell (it is a row- or column-star at r), or shares home r with
one other term. Every unique home i has output ray ℓ_i. An offdiag
cell can receive contributions only from its row and column homes
and the spare. Two unique homes off r cannot cancel because their
output rays are distinct. If a spare with output c touches another
native home j, exact cancellation implies `ℓ_j∈span(ℓ_r,c)`; if the
spare shares home r, its two output vectors span a space of dimension
at most two containing ℓ_r, and every changed singleton neighbor lies
in that space. If the span is a line, only redundant splitting is
possible relative to distinct output blocks. This checks the degenerate
cases without an invertible-slice assumption on an individual star.

The proof was adversarially checked independently. The executable
replay covers small integral obstructions and exact rational positive
fixtures for the permitted open bridges.

## Exact local rank-154 tests on the six-square

For two old terms with independent factors in every bank, a 3-term
replacement has two basic forms. If a factor ray repeats, its opposite
slice either is a plain split or is a moving 2×2 pencil with a native
common ray. If no ray repeats in any bank, each paired dyad list is
independent and the factors stay in the native 2D marginal planes.
The paired span has dimension 3 and contains the paired diagonal.
Its one linear off-diagonal equation has both coefficients nonzero (else
three distinct lines on both sides are impossible). This synchronizes
the projective nodes of the new factors between banks. A node at 0 or
infinity would violate the two mixed moment equations with three active
terms, so the open family has finite nonzero nodes. The explicit code
uses three slopes with weighted first/second moments zero and with the
fixed zeroth/third moments, verifying the bridge exactly. Separate exact
boundary scouts handle a pure split and the 2D matrix packet when the
original two terms already share one factor.

* The normalized moving-pencil study covered 835,590 eligible ordered
  choices on 12 stocks. It found 972 literal one-contact cases, none with
  two disjoint immediate literal merges. Sixty coefficient artifacts
  at 153 were exported and passed independent Brent replay; they are
  ties, not faster algorithms. The synchronized open family saw 139,265
  eligible pairs and no candidate native two-factor contact.
* The exact two-bridge search tested 13,532 disjoint recipe pairs, without
  two simultaneous cross factor contacts. Its cross-refactor sample
  found no common factor between emitted atoms from disjoint recipes.
  The boundary scouts also tested 716 simple splits and 372 two-target
  split contact sets across 72 source files, without an improvement.
* The three-gate spectral bridge is exact when a `(2,3,3)` packet has
  three distinct native slopes. In normalized matrices, preset rational
  poles μ by choosing `u_i v_i=q(λ_i)/p'(λ_i)`, where `p=∏(x−λ_i)` and
  `q=∏(x−μ_i)`. The three spectral projectors of `D−uv^T`, plus the
  correction `uv^T`, produce four exact products. All 3,260 surveyed
  native pencils had no eligible literal two-ray anchor and zero overlap
  between their local paired corners and the retained global dictionary
  in every orientation. This rules out a single unchanged paired-bank
  repair within those local corners, not broader mixed encoder changes.
* In three unresolved compact patches, the exact mixed-encoder pencil
  pass tested 1,507 profiles. It closed 27,042 pencils by a rational
  linear relaxation and 84 by an exact polynomial minor test; the latter
  tests every rational parameter on its specified line. None completed
  a 152-term ordinary scheme.

## A trace-changing rank-154 construction

These bridges can leave the trace level of the 153-product starting
charts. Fix two spectral nodes and the correction left vector u. The
third node enters v linearly, so the individual product trace of the
correction can be set to zero with one exact rational equation. We retain
seeds for which its physical cyclic product is nilpotent. A graded Jordan
basis then gives a three-vertex involution making the correction purely
odd. The independently replayed `trace-zero-fast-0` file has one
zero-trace slot, physical cyclic product exactly zero there, and also a
negative trace of `−587/533`. All 46,656 Brent coefficients pass. It is
**154/Q**, not a trace-zero rank-153 algorithm, nor an improvement.
The separate phase and colored deletion runs continue from these seeds.

```sh
shasum -a 256 -c SIX-RANK154-BRIDGE-CLASSIFICATION.sha256
PYTHONDONTWRITEBYTECODE=1 ../neon-lita-omega/.venv/bin/python -B \
  six_bridge_rigidity_replay_rational.py --tag six-rank154-rigidity-audit
PYTHONDONTWRITEBYTECODE=1 python3 -B six_brent_dense_independent.py \
  6x6x6-r153-six-rank154-moving-pencils-canonical-*.fmm.gz \
  6x6x6-r154-six-rank154-trace-zero-fast-0.fmm.gz
```

All artifacts remain local. No original file was edited, pushed, or published.
