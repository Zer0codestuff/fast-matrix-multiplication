# Two alternative proofs with stronger hypotheses; exact 313-term audit

The all-field projective-support result is proved in [README.md](README.md).
The arguments below are independent proof routes; their narrower hypotheses
are not needed by the main result.



## Semisimple proof, including block additivity

Write the trace tensor as a sum of simple terms U ⊗ V ⊗ W; separate scalar
weights are allowed. A shared-index operator acts as (U g, g^{-1}V, W)
on the factor arrays in a suitable coefficient convention. In an orbit
of projective lines W is unchanged projectively. Normalize every term
therefore to the same w in that orbit; the other two factors contribute
a matrix M of bilinear coefficients, of size mn by np. Its (i,k) block
is n by n, and transforms by conjugation (by g-transpose in this
convention). Combining duplicate projective lines can only reduce the
number of distinct lines; zero-weight lines may be retained when counting
orbits for the averaging argument.

First suppose g is diagonalizable over the field with multiplicities
b_i. The conjugation action on coefficient matrices is diagonalizable:
its eigenvalues are ratios of eigenvalues of g. Its projector P onto
eigenvalue 1 is a polynomial in that conjugation (Lagrange interpolation;
the distinct eigenvalues have nonzero differences). For each full
projective orbit O let M_O be the **projected** sum of its weighted
coefficient matrices. Its rank is at most |O|: every polynomial iterate
belongs to the span of the |O| original rank-one coefficient matrices
with that fixed w, even when weights vary. P fixes the target, so
summing M_O ⊗ w still gives multiplication. Each M_O commutes blockwise
with g-transpose. In an eigenbasis regroup by eigenvalue; M_O is a
direct sum of ordinary matrices M_O,i of sizes mb_i by pb_i and
rank(M_O)=Σ_i rank(M_O,i). The target on block i is **exactly**
multiplication (m,b_i,p), since its (row i',column k') output basis
coefficient contains the identity on the shared index. Splitting each
M_O,i into rank-one matrices yields an ordinary decomposition of that
block multiplication. Consequently

    Σ_i R(m,b_i,p) ≤ Σ_O Σ_i rank(M_O,i) ≤ Σ_O |O| ≤ original product count.

Conversely, evaluate one optimal algorithm per eigenblock and add the
outputs. Each of its products is individually projectively fixed. This
proves equality for a split semisimple operator. For a finite abelian
diagonal group use its weight-space decomposition and group averaging
in characteristic coprime to its order; the same proof works with common
characters. Over an infinite split torus the weight projection can
likewise be used when the character spaces separate.

The cyclic permutation matrix has n distinct eigenvalues after extending
scalars when char does not divide n. For b_i=1 each block is an outer
product: its output flattening has rank mp, attained by the naive mp
products. Lower bounds after extension apply to the original field; the
ordinary coordinate algorithm is invariant under the cyclic permutation,
so the upper bound mnp already works over the original field.

**Border scope.** Over a splitting field K, suppose a rank-r Laurent-series
family over K((t)) has a projectively invariant support there, and its
tensor is regular at t=0 with special fiber the target. Projecting
preserves the regularity of the **sum**, not necessarily of its summands.
Each eigenblock gives a Laurent-series rank decomposition with the indicated
rank cost and corresponding special fiber. This gives the analogous sum
of border ranks when border rank is defined by this degeneration convention;
propagating independent degenerations to separate blocks gives the reverse
inequality. In particular the outer-product bound mp still follows from
flattening minors and does not depend on a convention for general border
rank. No claim concerns decompositions symmetric only in their limit.

**Near symmetry.** Even if the scheme is not invariant, close its support
under the cyclic shift, giving new terms weight zero. The same lower bound
mnp applies to the size of this closure for char not dividing n. If S is
the set of r distinct term lines and b=|gS minus S|, each partial orbit
of size q dividing n has at least one outgoing boundary and is missing
at most q−1≤n−1 lines. Thus (n−1)b ≥ mnp−r, for n>1. A 313-product
7 by 7 by 9 algorithm must displace ≥22 distinct projective lines
in each 7-cycle orientation (≥16 in the 9-cycle orientation), even
after any change of basis. This is a general guarantee; the particular
local witness loses all 313 lines under each standard coordinate cycle.

## Modular proof without a Fourier transform

This part assumes literal invariance of weighted summands, not merely of
projective lines. Each orbit contribution M_O already commutes blockwise
with the cyclic matrix D and has ordinary rank at most its number of products.
The following actually requires only that the sums belonging to each fixed
output line commute, without assuming term permutations inside those sums.

The cyclic permutation makes the shared-index space the regular module of
R=K[x]/(x^n−1). Its commuting endomorphisms are exactly multiplication by
elements of R: the image of 1 determines an R-linear map. Consequently
each bilinear coefficient matrix M_O, reordered as m by p blocks, is an
R-linear matrix R^p → R^m. Factor x^n−1=∏ f^{e_f} over K, with f
distinct monic irreducibles. By CRT, R is a sum of local algebras
A_f=K[x]/f^{e_f}, of K-dimension d_f=e_f deg(f). Let s_Of be the rank
of M_O reduced mod f over k_f=K[x]/f. An s_Of-square minor has nonzero
residue determinant and so is invertible over A_f. Restricting the
domain to its columns and projecting to its rows shows

    rank_K(M_O) ≥ Σ_f d_f s_Of.

The (i,k) coefficient of the target is identity on the shared index, or
1 in every A_f. After reduction the family of matrices M_O mod f,
with the same outputs w, therefore gives an ordinary k_f outer-product
tensor. Its rank is mp, so Σ_O s_Of ≥ mp for every f. Weight by d_f,
whose sum is n. This proves mnp without any semisimplicity assumption.
The argument also applies to the companion matrix of any monic polynomial
with nonzero constant coefficient, since its module is cyclic; the naive
upper bound is invariant specifically for a coordinate permutation cycle.

If projective term lines in the support are linearly independent, then
the exact expansion of the tensor in those lines is unique. The transform
of the weighted expansion is the same tensor, forcing a literal permutation
of summands. A globally minimum-length decomposition always has independent
term lines: otherwise reweight along a dependence to remove a summand.
Over F2 even dependent nondoubled support has fixed weights automatically.

## Exact audit of the local ternary scheme

Reproduce on a standard Python 3 interpreter:

    python3 -B verify.py > replay.json
    cmp audit.json replay.json
    python3 -B modular_test.py > replay-modular.json
    cmp modular-audit.json replay-modular.json

The input hash is checked, and the script reconstructs all 194,481 tensor
coefficients using integer arithmetic. The following numbers count source
terms whose image has no matching projective term in the original scheme.
Axes are the role orders ABC, BCA, CAB in the input's trace representation.

| Shared dimension | standard cyclic shift: displaced / closure | any nondiagonal, any field: at least | any nondiagonal, char 0: at least | any nonscalar diagonal, char ≠2: exact min |
|---|---:|---:|---:|---:|
| 7 (ABC) | 313 / 2,191 | 37 | 80 | 131 |
| 9 (BCA) | 313 / 2,817 | 28 | 41 | 128 |
| 7 (CAB) | 313 / 2,191 | 45 | 86 | 155 |

**Any-field witness.** Projective W factors whose binary support is unique
cannot be exchanged over any field because all entries are ternary. For
each such term the entire U row family and V column family must be preserved
by the same right or left matrix up to scalars if the term matches. A row
proportional to a coordinate vector e_i forces matrix row i zero off
diagonal, and a column proportional to e_j forces matrix column j zero
off diagonal. For each ordered off-diagonal (i,j) count the terms incompatible
with its being nonzero and take the minimum; this produces column three.

**Characteristic zero.** A possible match must also have the same column
space of U and row space of V, as well as the same projective W. There
are 309/309/313 terms with unique joint keys. A coordinate line in the
row span of U or column span of V gives the same zero constraint as an
actual coordinate row or column. Both assertions are tested by canonical
integer elimination (rational row-echelon forms), producing column four.

**Diagonal transformations.** Write D_jj=λ_j. In characteristic other
than two, a ternary term which still matches must have all the λ values
used anywhere in its U support in one coset modulo {±1}, and likewise
in V. Within such a coset choose a representative t and write λ_j=tσ_j.
If there is more than one coset, choose a sign independently per coset
so the overall sign vector is nonconstant; if one coset, the signs are
already nonconstant. The resulting sign transform maps every previously
matched term to the same projective target, since new multipliers differ
from old ones only by a scalar on each of its two factor supports.
A worst-preserving nonscalar diagonal therefore exists among the finite
sign cuts. The script exhausts them modulo overall sign. In characteristic
two signs coincide; matching requires each U and V support to use one
λ value, hence matching means being fixed. Exhaust bipartitions of the
indices to obtain the same numerical minima in this example, provided
the field contains a nontrivial unit besides 1. F2 has no nonscalar
invertible diagonal matrix. None of these counts asserts that an arbitrary
simultaneous change at two or three different indices must displace terms.
