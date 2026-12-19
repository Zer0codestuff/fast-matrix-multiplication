# Row-closure aggregates after simultaneous mask projection

A complete common-single-leg compression replaces all terms with
one identical projective factor by an exact lower-rank factorization
of the weighted dyad on the other two legs. It is not limited to
identical pairs of factors. Select a sparse exact independent basis
on one leg, transfer all coordinate coefficients to the other, and
repeat on that other leg. Re-expand and check the whole dyad exactly.
`compress_projected_common_leg.py` does this in the three rotations.

## Uniform exterior C lower row aggregates

At each selected C lower row h, column packet slot5 uses a fixed B
factor e_X tensor beta_h, and C factor `l_h tensor lambda_j` for
real j≠h (plus its synthetic sum). If h is **outside B's wide band**
this B factor is retained, and if the C deadline matches h's own
lambda_h then the C projection kills the hypothetical diagonal.
The row-closure identity (synthetic weight −t, synthetic lambda
=sum(real lambda)/t) therefore gives an exact dependence among
all surviving C factors in this slot-five packet. When the A
projection is not used, every omitted packet term has zero C or
is irrelevant to the same relation. At least one real direction
and the synthetic sum remain when u<d, so one product is removed.
Different h use disjoint tagged packets. Inside the wide B band,
the entire slot-five packet was already dropped and must not be
credited here.

Thus under the relaxed no-A model, each matched exterior row
receives one extra saving. In its earlier price, both interior
and exterior matched rows now earn the same bonus u, with their
respective bases u or 2u. This is a uniform theorem, not an
a posteriori compression score. It predicts 4 extra at the
30×31×31 C-only leaf (12,587→12,583), 2 extra at 40×41×41
(27,976→27,974), and 0 at 44×45×45/36,116 (all matched rows
are inside B's strong band). These are exactly the observed
outcomes of the independent dyad compressor; the new leaf
archives are reverified over all masked coefficients.

## A diagonal-star analog

Slot4 has a fixed C factor e_X tensor beta_i and A factor
Z_A(i,j)=Y2_A(i,j)+Y3_A(i,j). A selected star bonus annihilates
rho_i tensor g_i = Z_A(i,i), so weighted row closure supplies
another exact dependence among the remaining A directions. It
gives one extra only when the C carrier survives and there is no
B masking that drops nonzero A summands (no B mask suffices).
If C's selected wide band uses independent upper and lower names,
beta_i is retained whenever its lower lambda_i is not in the
wide band. This is directionally complementary to the C row case.

On the exact d8 interleaved-mask fixture the generic compressor
found one (3→2) exterior slot5 packet (h=4) and two (8→7) slot4
packets (h=0,L), bringing 2,303→**2,300**. Direct all
21,381,376 masked coefficients and three noncommuting trials pass.
The previous best exact prefix gauge also has three reductions
(2,333→2,330) under the *same* compressor, so the 30-product
advantage remains unchanged. Results over the other prefix
controls are stored separately. No independent global minimum.
