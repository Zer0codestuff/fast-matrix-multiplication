# Contextual matrix-product composition: an exact/border and field separation

Treat one multiplication of shape (a,b,c) as a fixed call. Encode A and B
by separate rectangular left and right maps, and allow each call any
linear decoder into the full output. This is general-purpose ordinary
matrix multiplication. A call-count lower bound in this model is not a
scalar tensor-rank lower bound.

## Main result

For (4,9,p) multiplication from uniform (1,2,p) calls, any p≥1:

| Coefficient model | Minimum number of calls |
|---|---:|
| Characteristic other than two, exact | **18** |
| Characteristic two, border | **18** |
| Characteristic two, exact, unrestricted contracted maps | **19 to 20** |
| Characteristic two, exact, contracted coordinate projections | **20** |

Over the integers, exact 18 is likewise impossible, and the coordinate
minimum is 20. The same separation holds for the tensor-powered shapes
(4^k,9^k,p) from (1,2^k,p) calls: **18^k** exact over every field of odd
characteristic and in characteristic zero, **18^k** border in characteristic
two, but no exact characteristic-two or integer construction at this
budget. The least worst denominator valuation among saturated normalized
outside projectors over Q is exactly k at the prime two.

This is not a scalar multiplication-count record: for p=1 the fully
expanded scalar rank is still classical. It demonstrates a strict
**fixed rectangular-resource exact versus border gap over the same field**,
and a field separation under extremely benign matrix-product maps.

## Why exact saturation forces product projections

Regroup the two outside input indices against the two output indices and
regroup the contracted input indices together. The target becomes identity
on H⊗V, dim H=mp, dim V=n. Every wrapped call reshuffles to K_i⊗Y_i;
K_i has image inside the product of the two outer encoding spaces and rank
at most ac, while Y_i has rank at most b. The output decoder may be fully
linear, so K_i itself need not factor along those outside dimensions.

If L·a·b·c=m·n·p, the product images must be complementary and every call
must attain its billed ranks. Since these maps sum to the identity, they
are the projections onto those images: they act as identity on their own
image and kill every other. The equation (K_i⊗Y_i)^2=K_i⊗Y_i forces each
nonzero factor to be a scalar multiple of a projection; rescale the two
factors inversely. Hence we can take K_i²=K_i, Y_i²=Y_i. This normalization
is valid in every field and all mixed products with distinct call indices
vanish.

Take the partial trace along V:

    b Σ_i K_i = n I_H.

If the characteristic divides b but not n, exact saturation is impossible.
Over Z, start before the projection rescaling. If K_i²=λK_i and
Y_i²=λ⁻¹Y_i, then λ, λ⁻¹ are rational eigenvalues of integral matrices,
hence both are integers. Thus λ=±1 and the normalized operators remain
integral; the partial trace requires b|n. More generally, over the rationals
with b=2^k,n=9^k, at least one normalized K entry has denominator valuation
at least k: otherwise their sum cannot have diagonal (9/2)^k. This is a
bound on the arithmetic of the *wrapper projections*, not every expansion
of the underlying scalar product algorithms.

For **coordinate** contracted projections in characteristic two, a rank-two
call has zero contracted trace; a padded rank-one call contributes only
outside rank at most p. The trace of the target has rank 4p, so there must
be ≥4 rank-one contracted calls. Hence total image dimension at L calls
is ≤(2L−4)p, which must be ≥36p, giving L≥20. The usual four row groups and
five (possibly padded) inner blocks attain 20. The same lower bound applies
to integer coordinate projections by reduction mod two. Arbitrary weighted
contracted maps with additional slack are not covered by this argument.

## Exact construction in odd characteristic

`context.py` enumerates 40 signed coordinate rays with entries 0, ±1 in
four dimensions and their 32 orthogonal bases. Binary elimination selects
nine bases containing each of 18 selected rays exactly twice. For ray i,
take the rational projection K_i onto it and the coordinate projection Y_i
onto the two bases that contain it. For each of the nine coordinates the
four projections of its basis sum to identity, giving Σ K_i⊗Y_i=I.
Inflate K_i with I_p along the untouched outside column coordinate. The
ray lengths have squared norms 1, 2, or 4, so the construction works over
every field of odd characteristic. The same design excludes a classical
coordinate box tiling: any individual physical row would need its nine
contracted indices tiled by pairs.

For a sharp denominator choose the D₄ basis (e0−e3,e1−e3,e2−e3,2e3) of the
integer vectors with even coordinate sum. For a norm-four ray u, the dot
product u·x is even on D₄, and 2K_i x=u(u·x)/2 stays in D₄. Norm-two and
norm-one rays obey the same preservation by direct calculation. Thus all
K_i entries in this basis have denominator at most two, and trace proves
some factor needs two. Tensoring the design k times gives denominator at
most 2^k, exactly the lower bound. Full factor checks cover the base and
its square: 1,296 and 1,679,616 exact coefficients, three noncommuting-block
tests each, final common denominators two and four.

## Independent characteristic-two border witness

In the D₄ coordinates write each outside projection as (w_i/2)u_i v_iᵀ
with integer u_i,v_i,w_i. For the half-integral calls deform the reduced
binary coefficients by

    t⁻¹ (u_i+t u'_i)(v_i+t v'_i)ᵀ ⊗ (A_i+t A'_i)(B_i+t B'_i),

with A_i and B_i the rectangular coordinate inclusion/projection on its
two contexts. Calls with even w_i are left constant using weight w_i/2.
The t⁻¹ terms cancel by the original D₄ integer identity reduced mod two.
`border_tangent.py` solves the exact linear constant-term conditions:
720 coordinates, tangent rank 493, no residual. Each rank-two contracted
tangent entry is realized by moving A_i or B_i, not by using a free matrix
that could increase rank over F₂(t).

`verify_border.py` imports neither the solver nor its arithmetic. It
multiplies the factored binary polynomials directly. It checks all 6,480
possible Laurent coefficients: powers (−1,0,1,2,3) have respectively
(0,36,58,16,0) nonzero entries. The constant coordinates are precisely
identity. Every call remains of the prescribed type over F₂(t), with
weight t⁻¹ allowed for degeneration. Hence border cost is at most 18,
and closed matrix-rank dimension rules out 17. Tensor powers give the
same assertion for 18^k: the tensor product of I+O(t) matrices is still
I+O(t). The exact trace obstruction applies over every characteristic-two
field, including extension fields.

## Companion rigidity and no-go ranges

**Half-width rigidity.** Suppose b=n/2 in a saturated uniform scheme.
Aggregate all outside projections paired with a given normalized Y=P into
A_P. They are pairwise annihilating within the group, so A_P is an idempotent
of rank equal to the sum of their outside ranks. Multiplying the exact sum
by A_P on both outside sides retains only P and Q=I−P: any other type
which survives must annihilate P in both directions, and two rank-n/2
projections which do so are complements. Comparing the Q coefficient yields
A_P A_Q A_P=A_P, and symmetrically A_Q A_P A_Q=A_Q. Thus matched types have
same aggregate rank, and the number of calls is even for uniform leaves.

Order all contracted half-dimensional subspaces. From each complementary
type pair choose P whose range is smaller than its kernel. If A_P A_R
is nonzero, the range of R equals the kernel of P, and is thus larger than
the range of P. The chosen outside spaces are independent: applying their
projections in descending order of range to a dependency eliminates one
chosen term at a time. Their dimensions sum to mp, so they give a saturated
two-axis cover using half as many leaves. Conversely any such outside cover
can be repeated on complementary coordinate half-slabs. Therefore at exact
saturation the half-width case reduces to the two-axis cover/pack decision;
it needs no special contracted-axis coding. With unequal outside leaves
the construction still selects independent product spaces of half the
total outside dimension, though the exact leaf inventory need not repeat.

**Forbidden open intervals.** No saturated uniform scheme exists when
n/2<b<n: the contracted images intersect pairwise, so all outside
projections annihilate one another. Isolating any outside summand in the
identity would force Y_i=I, contrary to b<n. Also none exists when
n/3<b<n/2. For the latter interval fix P=Y_i and let U=im P. Action on
im K_i⊗ker P can only involve j with Y_j P=0. All their Y_j descend to
rank-b projections on V/U (their images miss U). Two such projected images
must intersect because 2b>n−b, so the corresponding outside projections
are pairwise annihilating. Isolating any outside K_j that is nonzero on
im K_i would force Y_j to fix all of ker P, impossible since b<n−b.
Some such K_j must be nonzero to realize the identity. Both arguments are
field-independent and use complements only at exact saturation.

### Replay (from `ultra-two-nonslicing/`)

```
python3 -B biaxial/contextual/context.py
python3 -B biaxial/contextual/d4.py
python3 -B biaxial/contextual/border_tangent.py
python3 -B biaxial/contextual/verify_border.py
c++ -O3 -std=c++17 -Wall -Wextra -Werror biaxial/verify96.cpp -lz -o /tmp/fmm-check96
/tmp/fmm-check96 biaxial/contextual/4x9x1_m36_D4_Q.txt.gz biaxial/contextual/16x81x1_m1296_D4_Q.txt.gz
```

This classifies a real separation for a fixed composition resource, not
optimality or priority of an unrestricted matrix multiplication rank.
The fixed characteristic-two exact count within [19,20] with arbitrary
contracted maps remains open in this packet. No files were pushed.
