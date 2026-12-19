# Complete exponential spectrum for signed synchronization of the three frames

Let each vertex frame of ordinary square multiplication be chosen from
a finite list of independent GL_n(F_q) matrices, using either the
chosen matrix or its inverse transpose. Thus a partition of the three
vertices specifies which frames are tied, and each tie carries a
relative sign (direct or dual). Work on native F_q, q≥3, with
reduced **active projective support**. For fixed q and n→∞ the
sharp base-q exponential rates are

| Synchronization | log_q constrained rank |
|---|---:|
| Three independent frames | 6n+O(1) |
| One direct tie, one independent frame | 4n+O(1) |
| One opposite tie, one independent frame, odd characteristic | 6n+O(1) |
| One opposite tie, one independent frame, characteristic two | 5n+O(1) |
| All three tied, all relative signs direct | 4n+O(1) |
| All three tied, one vertex of the opposite sign | 4n+O(1) |

Flipping all signs of any one block only reparametrizes its GL group;
thus the table exhausts the possibilities. The constants can be
uniform in q≥3. For F2 and n≥4 there is no reduced invariant active
support in any of these cases. No row implies a change to an
unrestricted rank bound.

The previous cases are
[independent](independent-linear.md), [one direct tie](hybrid-linear.md),
[one opposite tie](contragredient.md), and [all direct](common-linear.md).
The new argument below fills the final mixed-sign all-tied case.

## All tied with one opposite vertex

Under this action the three coefficient factors can be identified as

    End(V),  V*⊗V*,  V⊗V.

The first factor has the conjugation action; the other two transform
by the two congruence actions. Rearrange the coefficient tensor as
three vector slots paired with three covector slots. The target is a
permutation tensor for the three shared physical indices. Put the
vector and covector slots belonging to End(V) both in position 1.
The target permutation does not fix that position. By swapping the
order of the remaining two covector slots if necessary, take the
target to be the 3-cycle τ, while retaining position 1 as the
End slot. Swapping the two slots inside a congruence factor commutes
with its group action.

### Upper bound

Add the transposition permutation tensor that fixes position 1.
The signs across the vector and covector exterior projections
cancel, so the sum belongs to the product of the two third
exterior kernels. The graph-plane interpolation of
[common-linear.md](common-linear.md) is insensitive to how the
slots are grouped into factors. It expresses this sum using
only common two-dimensional splittings V=P⊕Q, where all vector
slots lie in P and all covector slots annihilate Q. For each
splitting use every invertible-on-P projective End factor
and every projective local factor of the other two types. The
native nonzero-weight local filler applies to the End factor;
the other two local tensor spaces each have dimension four.
The invertible factor identifies its supporting splitting by
image and kernel. Thus all these terms have an invariant active
set of size at most q^(4n+O(1)).

The added transposition tensor has a scalar I in the End
slot and two ordinary pairings between the remaining factors.
The native full-support one-pair formulas from
[full-linear.md](full-linear.md) give an invariant active
tensor-product support for it of size q^(4n+O(1)).
Its scalar End factor distinguishes these lines from all
rank-two End factors, since n≥3. Subtraction is therefore
possible without deleting any active line. This proves the
upper bound in all q≥3.

### Lower bound

As in the common-direct case, let R,C be the spaces symmetric
in the three vector or three covector slots separately. Here
let S consist of tensors with scalar I in the unique End
slot. The target is not in R+C+S, even in characteristic three.
On any three distinct labels, a hypothetical expression has
r(π)+c(σ) away from the one scalar position. With
τ(x,y,z)=(y,z,x), the two derangements require

    r(π)+c(τπ)=1,      r(π)+c(τ²π)=0.

This is impossible outside characteristic three by cycling
three times. In characteristic three it makes c(τπ)=c(π)−1
and r(τπ)−r(π)=1. For ρ swapping positions 1 and 2, the
target and any scalar-in-position-1 tensor both vanish at
σ=ρπ. Yet the residual r(π)+c(ρπ) increases by two after
π→τπ, since ρτ=τ^(-1)ρ. It cannot be zero on both.
Thus some term lies outside R+C+S.

If its End matrix is not scalar plus rank one, the projective
conjugation centralizer bound in [common-linear.md](common-linear.md)
already gives an orbit of size q^(4n−O(1)). If either
congruence factor has rank at least four, its projective
congruence orbit gives the same lower bound by the four-row
stabilizer count in [contragredient.md](contragredient.md).
Otherwise subtract the scalar from the End matrix (which
changes the term only within S). The combined vector support
and combined covector support of the three remaining factors
each have dimension at most seven. Neither can have dimension
one: a single vector direction would put the remaining pure
tensor in R, or a single covector direction in C. Both
dimensions are therefore at least two. The orbit projects
onto the corresponding image/annihilator flag pair. The
Gaussian flag bound has exponent at least
(a+b)n−a²−b²−ab≥4n−147 for a,b≤7, so this orbit gives
the claimed lower rate.

For the native binary field use the embedded F4 transvection
family on four coordinates and restrict, after extending
scalars, to an invariant two-dimensional block and its dual.
Evaluate the twisted trace tensor with the End input I,
the vector-pair input e_1⊗e_1, and the covector-pair input
e_1^*⊗e_1^*. The target is one. A fixed covector bilinear
form must vanish at (e_1,e_1) because invariance under
e_2↦e_2+t e_1 forces this. A moving orbit's evaluation is
at most quadratic in t: the End trace and the covector
evaluation on e_1 are constant, and the vector-pair
evaluation is quadratic. Its F4 orbit sum vanishes. This
rules out literal symmetry and hence native reduced active
support at n≥4. The other binary entries of the table are
excluded by their corresponding transvection proofs.

## Replay

`signed_frames_test.py` checks the single-scalar chart
obstruction already at three labels in characteristics
two, three, five and seven. It verifies the local
exterior-kernel reduction in each field and the fully
nonzero native F3 pairing-tensor correction, with its
2,704 distinct terms and exact coefficient identity.
The exponential conclusions, and the absence of binary
supports, follow from the proofs rather than these fixtures.
