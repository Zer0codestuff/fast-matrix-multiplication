# Correctly rounded products impose the classical count for universal zero preservation

**Theorem.** Fix any exact real bilinear decomposition of multiplication
of m×n by n×p matrices, using r scalar products. Evaluate its left and right
linear forms exactly, correctly round each scalar product to a fixed radix
and precision, and decode exactly. Use the ideal floating-point format
with unbounded exponents. Then at least

    mp − floor(r/n)

of the output positions admit a spurious nonzero when the corresponding
row of the left input is entirely zero. The same count holds separately
for a zero column of the right input. In fact on the missing-row side
the left input can be a single unit entry **outside** that row, and on
the missing-column side the right input can be a single unit entry outside
that column. The other input may always be chosen with finite radix-adic
coordinates, given sufficient input storage precision.

In particular, preserving this structural zero for every input and output
requires at least mnp products. Ordinary classical multiplication attains
that count and preserves the stated zeros. This is a deterministic rounding
statement: it does not select independent or adversarial perturbations.
The conclusion holds at each chosen floating precision, including
round-to-nearest and either directed rounding rule with the homogeneity
specified below. It does not assert universal failure in a finite exponent
window or promise a witness when the inputs themselves must fit the same
precision as all product leaves.

For 7×7×9 at rank 313 the theorem forces at least **19** such outputs.
Exact binary16 replay below finds a single-entry-side witness at
**all 63 positions** for each of the tested rank-313 factor sets.

## 1. Separating right-factor directions from rounding jumps

Let the radix be β≥2, and let R(t) be the correctly rounded real number in
an ideal exponent-unbounded format with a fixed precision. Assume that

    R(βt)=βR(t),   R(0)=0,

and that for each sign, away from zero, R is a step function with locally
finite thresholds, preserves sign, and is bounded on compact intervals.
Ordinary correctly rounded operations in this ideal format have these
properties. The rule at exact thresholds may be any consistent rule; the
main impossibility only uses open cells off the thresholds.

For distinct projective directions b_α in the right input space, consider

    F(y)=Σ_α f_α(b_α·y),     f_α(t)=Σ_{s in α} w_s R(c_s t).

Here the c_s are fixed real numbers and some may be zero. If F vanishes
at every point outside its threshold hyperplanes, then every f_α has no
jumps on either side of zero. Indeed, each nonzero jump threshold t of
one f_α gives a hyperplane b_α·y=t. The threshold hyperplanes of the
other f's meet it in sets of lower dimension because their normals
are not parallel to b_α. Countably many such sets cannot cover the
hyperplane. At a point avoiding them, all the other terms are continuous;
the jump of F across this hyperplane equals the jump of f_α. Both sides
can be approached through points off all thresholds. Thus the jump
must be zero. The argument includes a one-dimensional right space:
then there is only one nonzero projective direction.

Local finiteness away from zero now implies that f_α is constant off
thresholds on each sign half-line. Homogeneity forces each constant
to be zero. In particular we may use the octave (radix interval)
integrals of f_α as zero. For any positive c,

    ∫₁^β R(c t) dt/t²
      = c ∫_c^(βc) R(s) ds/s²
      = c ∫₁^β R(s) ds/s².

The last equality follows because R(s)/s is periodic in log_β s and
ds/s is the corresponding translation-invariant measure. For c<0,
the same expression uses the integral of -R(-s) for its positive
constant. Use both +t and -t, subtracting the second integral from
the first. The resulting identity is

    0 = (μ_+ + μ_−) Σ_{s in α} w_s c_s,

where μ_+ and μ_− are the positive integrals of R(t) and -R(-t).
Consequently **every projective right-factor group has exact aggregate
linear slope zero**. This extraction argument avoids any assumption that
the actual rounding errors of different products can be varied separately.

The contrapositive has a useful constructive quantifier. If a grouped slope
is nonzero, at least one group has a jump. Isolate that group's hyperplane.
Some open chamber has a nonzero decoded output; it contains radix-adic input
vectors by density. One can avoid all thresholds when choosing the vector.

## 2. Rank lower bound and the single-entry-side result

Group all rank products by the direction of their right form. Absorb the
right scaling into each left form. For a fixed group α write its exact
contribution before rounding as

    (b_α·B) · [A viewed as a row vector] M_α.

The matrix M_α is a sum of r_α outer products of a left factor with
its output coefficients, so rank(M_α)≤r_α and Σ_α r_α=r.

Call output (i,k) **row-clean** if it is always zero in the stated
rounded implementation for **every** left basis matrix E_{i′j} with
i′≠i and every radix-adic B. Fix such a left basis matrix. The previous
step separates the groups; its hypotheses follow from the assumed
density of zero witnesses because away from the hyperplanes the decoded
rounded value is continuous. It implies the corresponding row of each
M_α has zero in column (i,k). Therefore every row-clean output column of
M_α is supported only in the same row of A as its output index.

Project M_α onto its row-clean output columns. The resulting matrix is
block diagonal according to the original row of A and the row label of
the output. Hence the sum of those block ranks is at most r_α. Factor each
block algebraically at its ordinary matrix rank. Together with b_α these
factors give exact local algorithms for computing each single row of A
times B, restricted to the row-clean columns in that row. This is an exact
regrouping proof, not a change to the original rounded computation.

If row i has k_i row-clean outputs, its algebraic tensor has B-mode
flattening rank n k_i: the n k_i relevant B coordinates correspond to
distinct pairs (left index j, selected output column), and no other B
coordinates occur. Thus at least n k_i products are required in that
row, even though B is shared by the separate row algorithms. Summing
over rows and groups gives n·Σ_i k_i ≤ r. All other output coordinates
are **not row-clean already on a left basis input**. Transpose the
multiplication to obtain the separate column statement.

This proof does not assume distinct factor vectors, minimal decompositions,
a particular sign pattern, or anything about the number or ordering of
exact encoder/decoder additions. It applies to arbitrary real factors.
Compensated products (a residual word in addition to the rounded product),
fused multiply-add on a summation, and data-dependent choice of decomposition
are different models and are not ruled out.

## Approximate decompositions and border rank

The same argument is robust to approximating, instead of exactly computing,
the tensor. Let T be the exact multiplication tensor and T̃ the coefficient
tensor of an arbitrary r-term real rule. If C output positions are row-clean
under the stated rounding, then

    ||T̃ − T||₁ ≥ nC − r,

where the norm is the sum of magnitudes of all coefficient differences.
Indeed, project onto the row-clean outputs and regroup by projective right
factors exactly as before. Let the resulting number of products for row i be
r_i, so Σ_i r_i≤r. The exact target's B-flattening for this row and these
k_i outputs has an identity submatrix of size n k_i: retain the relevant B
variables and the matching (A entry, output column) pairs. The approximate
flattening has rank at most r_i. Its entrywise ℓ₁ distance to this identity
is at least n k_i−r_i. To check the inequality, project onto the complement
of the approximate matrix's column space and take the trace of the residual
against this projection. Its trace is at least n k_i−r_i and every projection
entry has magnitude ≤1. Sum the disjoint restrictions across rows.

In particular, below global coefficient ℓ₁ error one the exact integer
clean-output count still holds. A rank-deficient border-rank degeneration
must therefore exhibit deterministic structural-zero failures as it
approaches the exact tensor, rather than evading the obstruction by using
more extreme linear coefficients. This is not a bound on border rank itself.

## 3. Exact algebraic cancellations: existence is classified by bilinear rank

For round-to-nearest with an odd symmetric tie rule, a single scalar bilinear
form of matrix rank at most two admits a decomposition preserving **all**
of its exact algebraic zeros, not just structural ones. For rank one this
is immediate. For rank two, exactly cancelling products are t and -t;
rounding them individually and adding exactly gives zero. Rank zero needs
no products.

For a real bilinear form of rank **at least three**, no finite exact
bilinear decomposition has this stronger property. Write the target as
Q(x,y). Fix generic x and consider the right hyperplane Q(x,y)=0. Its
normal is the image of x under a map of rank at least three. Apart from
a finite collection of proper linear subspaces of x, this normal is not
in the span of any two of the finitely many distinct right-factor
directions, nor parallel to any one of them. Thus the right directions
remain nonzero and projectively distinct when restricted to that
hyperplane. If the rounded rule always vanished there, the jump and
radix-integral argument would force the aggregate linear slope of every
direction group to vanish at this x. As the exact aggregate slopes are
linear forms in x, vanishing on this generic set means they vanish
identically. The target would then be zero, a contradiction.

For an ordinary output dot product of length n≥3, a dyadic (or generally
radix-adic) counterexample exists too. Fix one of its left dot coordinates
equal to one. The possible normal vectors in this affine slice still
linearly span the full n-dimensional dot image, so they are not confined
to any of the bad two-dimensional spans. Choose generic x in the slice
and a regular nonzero-output point on Q(x,y)=0. Approximate x and all but
the paired coordinate of y by radix-adic entries and solve that coordinate
using the dot equation; its coefficient is one, so the solution remains
radix-adic. Continuity away from discontinuities preserves the nonzero
rounded value. This stronger algebraic-zero statement does not distinguish
fast algorithms from the classical algorithm, which also fails for dot
length at least three.

## 4. Optional binary exact classification, including scale collisions

For binary p-bit round-to-nearest, one can replace the slope test by a
complete exact classification. Positive thresholds are M·2^e, with
2^p<M<2^(p+1) odd, and integer e. The normalized jump height
(jump divided by t) of R(c t) at t=M2^e/c, c>0, equals 2c/M.
A finite linear combination of scaled copies has all jumps zero
precisely when the coefficients c_s w_s sum to zero within each scale
class modulo powers of two. Here handle negative scales by oddness of R.

To see necessity, collect thresholds modulo powers of two. The finite
jump collection is a convolution of the signed scale-weight vector
(with inverse scales as the arguments) and the nonzero finite midpoint
vector with weights 2/M. Split into cosets of the positive rationals
modulo powers of two: only one coset contributes to each set of
thresholds. Inside any coset identify the rational quotient with the
free abelian group of prime exponents at the odd primes. Finite
convolution is multiplication of Laurent polynomials in finitely
many variables, an integral domain. It cannot annihilate the
nonzero midpoint vector unless the scale-weight vector is zero.
Sufficiency, including exact ties, follows from oddness and power-of-two
homogeneity of correctly rounded binary arithmetic.

For bilinear products restricted to any pair of coordinate subspaces,
first group their nonzero restricted left and right factors by
projective direction. Within a pair write each product as λ times the
two normalized forms. Then sum λ times the exact decoder coefficient
in each class modulo sign and power-of-two scale. The rounded output
is identically zero on those subspaces if and only if all these group
sums vanish. Necessity follows by fixing a generic left input in the
jump argument: two genuinely nonproportional left directions have
ratio avoiding every specified signed power-of-two ratio, a countable
union of proper hyperplanes. Thus they do not merge on a generic
left input. Sufficiency follows directly from RN homogeneity and
the algebraic group sums, including at midpoints.

Only this optional exact classifier uses the binary midpoint calculation.
The classical-count theorem and the rank-three algebraic-zero obstruction
hold for arbitrary radix using just Section 1.

## Mixed precision is a genuine boundary

For binary nearest-even rounding, the rank barrier also holds for
arbitrary mixtures of **two** product precisions if zero preservation
is required on **all real** inputs. The proof uses the two separate
rounding jumps to and from an exact midpoint. For **three** precisions,
a verified 28-term scalar identity vanishes at every real input after
rounding, including ties, despite a nonzero unrounded slope. A separate
two-precision example shows why the tie argument cannot be restricted
to dyadic inputs. See [the precise statements and fixed certificates](MIXED-PRECISION.md).

## 5. Real binary16 counterexamples

The following are exact replays on fixed reference algorithms. Each pair
of numbers denotes the count of output positions with a witness supported
on one A entry outside the selected row / one B entry outside the selected
column. The other input is allowed multiple entries. All stored inputs are
binary16-exact, and all nonzero scalar leaf products tested in the witnesses
lie in the normal finite range. For these larger kernels the
linear encoders and decoder are exact by design.

| Fixed factors | Products | Binary16 one-entry-side witnesses |
|---|---:|---:|
| Standard Strassen | 7 | 2/2 of 4 |
| Original published Wells 7×7×9 | 313 | 63/63 of 63 |
| Local A255 ternary 7×7×9 | 313 | 63/63 of 63 |
| Ternary 314 comparator | 314 | 63/63 of 63 |
| Ternary factors used by the local 63-state controller | 313 | 63/63 of 63 |

In the last column the notation 63/63 means 63 row witnesses and
63 column witnesses, not a ratio of success counts. These results
concern the fixed decompositions; there is no assertion that all
alternative 313-product decompositions fail at all 63 entries.

One standard Strassen example also survives the actual rounding of
both encoding and decoding sums. Take only

    A22 = 1038/1024,  B11 = 1025/1024,  B21 = 1062/1024.

Every other input entry is zero. Then C11 is structurally zero.
All seven linear encode forms on both sides are exactly binary16
representable. The three nonzero rounded products with their signs
in C11 are 1039/1024, 75/2048 and −1077/1024. Their exact decoded
sum is −1/2048. The three choices of which pair to add first with
rounded addition produce −1/1024, −1/2048 and −1/1024; no choice
returns zero. There is no underflow or overflow. This particular
three-input witness applies to the ordinary parentheses and not a
fused or compensated evaluator.

### All operations rounded in the 313-product kernels

A further exact replay does not give the summations extra precision.
It rounds **every** gate of the existing A255 1,473-addition shared DAG
and every scalar product to binary16. It also checks A255 and the phase-313
factors with literal balanced-tree signed sums, each addition rounded.
For each of those three actual arithmetic circuits, at **every** one
of the 63 output positions there is a reproducible one-sparse-side
binary16 witness with a missing A row, and separately with a missing
B column: 378 circuit/output/type tests in all. All operations in
those tests avoid overflow and subnormal *exact operation results*.
The one-sparse designation concerns the missing side only. No claim is made
about alternate addition graphs, FMA, or a typical random-data error rate.

    python3 -B full_binary16.py --verify

Reproduce:

    python3 -B verify_witnesses.py
    python3 -B check.py --verify

The first replays archived witnesses independently using exact bisection
among all finite binary16 numbers. It checks 508 one-entry-side and
508 further binary16 cases, plus all parenthesizations of the Strassen
example. The second regenerates the rational signature classifications
and independently reproduces the finite search; it uses a different
binade/integers rounding routine, cross-checking dyadic products also
against the host binary16 conversion. No numerical optimization,
network, or third-party packages are needed.

Related: [Miller (1975), computational complexity and stability](https://doi.org/10.1137/0204009);
[Goldberg (1991), exact rounding and power-of-two scaling](https://www.eecg.utoronto.ca/~moshovos/ECE243-07/00.practice/What%20Every%20Computer%20Scientist%20Should%20Know%20About%20Floating-Point%20Arithmetic.htm).
The deterministic separation proof differs from the older independent
relative-error model. No claim is made about publication priority.
