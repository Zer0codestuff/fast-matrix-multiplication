# A screened lower R≥72 for rational 6×2×8 with scalar Hessian rank at most two

This is **not** a global rank lower. It assumes that the generic scalar
Hessian obtained from the quadratic moments of F350, after evaluating the
output covector and perpendicular right input generically, has rank ≤2.
It is an optional additional filter on exact rational solutions. It does
not follow merely from output-moment rank ≤2. The source for the rank-two
balanced Gale classification is Cattani–Dickenstein, Prop. 4.17 and 4.22,
[primary paper](https://arxiv.org/abs/2105.00302).

## From scalar Hessians to Gale flags

Use active groups and `S_G(t)` from F377. At generic rational t, y and
output covector η, let `c_G=η S_G(t)y`; all active coefficients survive.
Write `v_G=c_G λ_G(t)`. These distinct rays sum to zero. The scalar Hessian
is `H(a)=Σ_G v_G λ_G(t)^T/(a·λ_G(t))`. The rank of the columns V spanned by
the v_G is the active span s. Up to rational change of coordinates and
uniform integer scaling the v_G are Gale rows of a homogeneous integral
configuration: take a rational matrix spanning their annihilator (whose
row span contains the vector of ones) and clear denominators. It is
non-pyramidal because no Gale row is zero and irreducible because the
active rays are projectively distinct.

For clarity, the maximal non-splitting flag length λ(B) from the primary
paper is at most the Hessian rank by a direct limiting calculation. Extend
a given nested flag to coordinate subspaces U_j with dim U_j=j; the flats
are exactly the v_G in each U_j. Put `a_j=u_j u_(j+1)…u_(s−1)` and
`a_s=1`. If λ_G has its last nonzero coordinate j, then its evaluation is
`(u_j…u_(s−1))` times a unit at the origin. Express the logarithmic
differential `Σ_G v_G d log(a·λ_G)=H(a) da` in the logarithmic variables
`du_l/u_l`. Its constant coefficient in column l is the sum v(F_l) of
the flat F_l inside U_l. Non-splitting means the successive sums on the
given ranks are independent. The actual rational differential therefore
has rank at least λ(B).

Proposition 4.17 (equivalently Prop. 4.22 for λ=2) gives s≤4 if the rank
is ≤2, using `λ(B)=s−1−θ(B)` and `θ(B)≤(s−2)/2`. When s=4, θ=1 is the
maximal-defect equality case, and the same result gives a partition of the
active Gale vectors into two balanced subsets, each spanning a rank-two
plane and with the two spans in direct sum. This is the Gale-side direct
sum of the two join factors (Prop. 4.7, Thm. 4.16).

## The balanced partition is an identity of the complete map

Every possible partition of the finite support is fixed in term labels.
Choose generic rational parameters away from the zero sets of every minor
and partial residue-sum polynomial that is not identically zero. This can
be done simultaneously since there are finitely many subsets. A balanced
subset `I_i` in the generic Gale partition then satisfies
`Σ_(G∈I_i) S_G(t) ⊗ λ_G(t)=0` identically in t, not just for the chosen
η,y. Expand this as
`Σ_(r∈I_i) W_r ⊗ (u_r+t v_r) ⊗ (b_(r,1)−t b_(r,0))=0`.
The coefficients of 1,t,t² show the complete contribution of this subset
has zero off-diagonal contracted slices and equal diagonal ones, i.e.
`I₂⊗S_i`. The same holds for all inactive groups together, yielding
`I₂⊗S`; these spend at least `2 rank S`, by the groupwise F350 argument.
In total `S+S_1+S_2=Id` on W≅Q⁶⊗Q⁸.

Choose the original generic t₀. Since the affine t term vanishes,
`S_i=Σ W_r ⊗ λ_r(t₀) ⊗ b_(r,0)` and has its left linear coefficient
support in the ith 2D plane. The planes are independent. Split the primal
left space as `X_0⊕X_1⊕X_2`, each of dimension two, so S_i is zero on
the X_j for j≠i. Then S is identity on X₀⊗Q⁸. Write `rank S=16+e`
and `δ_i=16−rank(S_i|X_i⊗Q⁸)`. Every kernel vector of S_i in its own
axis block is also fixed by S, since the other S_j is zero there. These
kernels are disjoint from one another and X₀⊗Q⁸, so δ₁+δ₂≤e. Also,
by the crude active output flattening used in F377, `R≥48+rank S=64+e`.

## Cost of a two-row balanced part

For a map S_i on 2×m input coordinates of rank `r=2m−δ`, the tensor
`I₂⊗S_i` has rank at least `3m−3δ`. To prove it, regard the first input
as an arbitrary matrix X of size 2×2. Its right-to-output map is
`Q(X⊗I_m)`, where Q is S_i onto its image of dimension r. Choose a
linear section L of Q and restrict the right input to im L. The left
identity slice becomes I_r and the other slices are `Q(X⊗I_m)L`.
For X=E₁₂ and X'=E₂₁, their commutator is Q[J⊗I]L (J=diag(1,−1)) plus
two terms each of rank ≤δ, from insertion of the rank-δ idempotent
`I−LQ`. The main term has rank at least r−δ because J is invertible.
Thus the commutator rank is ≥r−3δ=2m−4δ.

Any tensor with an identity slice of order r and a commutator of rank h
has rank at least r+h/2. Indeed at a generic invertible slice normalize
the r' product coefficients on that slice to one and write U V=I_r,
other slices U D_X V with diagonal D_X. The two diagonal matrices
commute, and introducing VU−I of rank r'−r bounds the commutator rank
by 2(r'−r). Extend the resulting rational matrix-minor identity to the
given identity slice. This gives r+(2m−4δ)/2=3m−3δ (if the displayed
commutator bound is negative the identity-slice bound suffices).

At m=8, the two active blocks together need at least
`48−3(δ₁+δ₂)` terms. Combined with `2 rank S` inactive terms,
`R≥80−e`. Together with `R≥64+e`, this forces R≥72.

If s≤3 instead of four, the crude F377 argument already gives
`R≥(2n−s)m≥72` here: S acts as identity on at least 3 left rows and
active terms must carry the complementary output flattening. Thus no
rational R≤71 can have generic scalar Hessian rank at most two.
