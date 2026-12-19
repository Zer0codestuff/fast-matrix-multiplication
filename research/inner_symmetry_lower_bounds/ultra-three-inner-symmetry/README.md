# A single inner-index rotation forbids every multiplication saving

Let MM(m,n,p) multiply an m×n matrix by an n×p matrix. Simultaneously
rotate the n columns of the first factor and the n rows of the second.
The output does not change.

**Theorem.** Over **every field**, the minimum product count among exact
decompositions whose **projective set of simple terms** is preserved by
this single rotation equals **mnp**, the naive count. No assumption on
scalar weights, independence of terms, field characteristic, or a Fourier
transform is necessary. The same count holds in the closure of rank-r
families with this symmetry, including when the characteristic divides n
and the rotation has nontrivial Jordan blocks. This is a lower bound for
**equivariant decompositions**, not for unrestricted tensor rank or border
rank. No literature priority is claimed.

In particular no 7×7×9 decomposition of length 313 (or even 440) can be
equivariant under a single full rotation at any one of the three indices,
in any choice of bases. Completing an arbitrary r-term support under a
rotation always produces at least mnp projective lines. It follows that
at least ceil((mnp−r)/(n−1)) lines must leave the set after one step.
For 313 this gives 22,16,22 for axes of lengths 7,9,7 respectively.

This is not the previous E01/E02 result about simultaneous conjugation
at all three indices: our generator changes just one inner index, and
its invariant optimum here is the *exact naive count*. See the companion
[note](companion.md) for a semisimple projector proof, an independent
modular proof under stronger symmetry, and the 313-term audit.

**Further results:** [one-sided bundle rigidity](bundles.md); [optimal exponent for transitive symmetry](transitive.md) and its [characteristic-zero extension](rational.md). The latter classifies liminf/limsup over transitive subgroups, not the unrestricted exponent.

## Proof in all characteristics

Extend scalars to an algebraic closure, preserving the given term
identities and their projective permutations. Write each term as
U(A)V(B)W, using an output vector W. Index the n shared coordinates
from 0. Package the coefficients of each row of U in a polynomial
u_i(x)=sum_j U_ij x^j in K[x]/(x^n−1). Choose the orientation of the
rotation so that a one-step cyclic translation of coefficients multiplies
each u_i by x. The output coordinate W is fixed by the group.

Consider one orbit O of projective simple-tensor lines, of length L.
After L shifts, the whole simple line returns. Nonzero simple tensors
determine each of their factor lines, hence all rows of U return with
**the same** scalar α ≠ 0:

    (x^L−α) u_i(x) = 0 modulo x^n−1, for every i.

Call a distinct root ζ of x^n−1 *active* for O if some u_i(ζ)≠0; the
answer is independent of the chosen representative. If ζ has multiplicity
h_ζ, any active ζ forces (x−ζ)^{h_ζ} to divide x^L−α: the factor u_i
is a unit at ζ. Distinct roots are coprime. Counting degrees gives

    sum_{ζ active for O} h_ζ ≤ L.                                      (*)

For each distinct root ζ perform the following specialization, using new
independent coordinates X_i and Y_k:

    A_ij = X_i ζ^j,                    B_jk = [j=0] Y_k.

Its product is precisely the m×p outer product XY^T; no division by n is
used. U projects to sum_i u_i(ζ)X_i, so an inactive orbit contributes
zero. Around an active orbit, this projected U line is unchanged since
translation multiplies its coefficients by ζ, and its W line is also
unchanged. The sum of **any weighted subset** of the terms in that orbit
therefore contributes at most one simple tensor: combine the remaining B
forms. The outer product needs mp terms since the output flattening has
rank mp. Thus at least mp distinct orbits are active at each ζ. Multiply
by h_ζ, sum over roots, and apply (*):

    nmp = sum_ζ h_ζ mp ≤ sum_O sum_{ζ active for O} h_ζ ≤ sum_O |O|.

The naive coordinate algorithm is literally permuted by the shift, proving
equality already over the original field. Notice that one repeated root
of multiplicity n in characteristic p can do as much work as n distinct
Fourier coordinates in characteristic zero.

**Boundary.** Apply the same linear specializations to arbitrary tensors
with a stable r-term decomposition, not just to the multiplication tensor.
The weighted sum of their output-flattening ranks is at most r, by (*).
This condition is closed: it is the finite union over bounded tuples of
nonnegative integers of intersections of determinantal rank loci with
weighted sum ≤r. Consequently it also holds on the Zariski closure of all
such tensors. Nothing is assumed about the limits of individual factors.
In particular, invariance of the *target tensor alone* does not imply the
bound for arbitrary approximating algorithms.

**Near symmetry.** Complete a noninvariant support by allowing zero weights
on its missing orbit lines. The proof uses any weighted subset of an
orbit, so the resulting closure has size at least nmp. Each orbit of a
cyclic n-step permutation that is only partially present has at least one
edge leaving the support and misses at most n−1 elements. This gives
the stated one-step defect bound for n>1. Here r may be taken to be the
number of distinct active projective lines after combining duplicates.

## General Jordan-column bound

Over an algebraically closed field, let D be **any invertible shared-index
operator**, acting on the two inputs in mutually dual ways with output
fixed. Denote by b_{ζ,h} the number of its Jordan blocks at eigenvalue ζ
of size at least h. If D permutes a finite projective term support then

    r ≥ sum_ζ sum_{h≥1, b_{ζ,h}>0} R(m,b_{ζ,h},p),                     (**)

where R denotes the ordinary tensor rank over this field. The border
version replaces each R by border rank. This is a restriction on a single
generator, not a simultaneous symmetry hypothesis at several indices.

Proof: take the coefficient-space transpose/similar copy of D acting on
the U rows; its Jordan block sizes are the same. In each Jordan block of
size ℓ at ζ, realize the coefficient module as K[x]/(x−ζ)^ℓ acted on by x.
For a projective orbit O of length L each of its U rows again satisfies
(x^L−α)u=0 modulo the appropriate block polynomial. For each pair (ζ,h),
restrict to blocks at ζ of size ≥h. In each surviving block evaluate U's
coefficient polynomial at ζ to obtain one independent input column; kill
the other blocks. More explicitly, on the underlying first input choose
one direction per block realizing this nonzero evaluation functional on
the coefficients. On the second input pick one dual direction pairing
to 1 in that block; distinct blocks pair to 0. This restricts the target
to MM(m,b_{ζ,h},p). Active orbits contribute at most one term because
the projected U always scales by ζ, while W is fixed. For one ζ an
orbit is active for at most the largest size ℓ of a block in which a row
evaluation is nonzero; that number is ≤the order of vanishing of x^L−α
at ζ. Summing over ζ costs at most L as in (*), proving (**). The same
finite-union closedness argument uses border-rank loci to handle limits.

For semisimple D each h=1, and separate optimal algorithms per
eigenspace give equality. Any cyclic D (one Jordan block at each distinct
eigenvalue) has right side nmp. When D consists of k disjoint copies of a
length-d rotation, the lower bound is exactly d·R(m,k,p) over a splitting
field, regardless of characteristic: every irreducible Jordan-block
length appears k times at each root of x^d−1. For the matching upper bound,
use the same k-inner-coordinate algorithm on each of d phases of the k
cycles and sum their outputs: the generator permutes those d subcalls.
Over a field not containing the requisite roots one still has the lower
bound over its algebraic closure and the upper bound d·R_K(m,k,p).

## Reproducible checks

`verify.py` reconstructs all 194,481 coefficients of the local ternary 313
algorithm and audits each index action. The companion note explains its
any-field nontrivial stabilizer exclusion and the stronger, quantitative
characteristic-zero displacement bounds (≥80, 41, 86 under any nonscalar
one-index transform). The three actual coordinate rotations each displace
all 313 lines. `orbit_test.py` independently enumerates every nonzero
pair of coefficient rows for 13 finite-field/order pairs, directly finds
its projective period, and checks (*) against root multiplicities by
polynomial division. `modular_test.py` independently exercises the
different local-ring minor proof discussed in the companion note.

Run from this directory:

    python3 -B verify.py | cmp - audit.json
    python3 -B orbit_test.py | cmp - orbit-audit.json
    python3 -B modular_test.py | cmp - modular-audit.json
    python3 -B bundle_test.py | cmp - bundle-audit.json
    python3 -B affine6_test.py | cmp - affine6-audit.json
    python3 -B affine12_test.py | cmp - affine12-audit.json
    shasum -a 256 -c SHA256SUMS

The finite computations check examples and the local witness; the general
conclusions follow from the proofs above, not from numerical extrapolation.
