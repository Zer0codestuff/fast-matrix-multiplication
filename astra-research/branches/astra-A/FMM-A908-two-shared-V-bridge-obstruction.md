# A908: the two exceptional products cannot have the same V line

If two exceptional products share a V line, their combined U/W
matrix Z has rank at most two. If rank ≤1, combine them and apply
A905 (rank zero leaves a colored formula). Otherwise all color
corrections have the form G_i=G_*+Z⊗z_i with rank(Z)=2. A
parameter occurs at most twice, by A905 and the noncoloring of
the common V factor. Support deficiencies are measured modulo
the two-dimensional column and row spaces of Z.

For distinct parameters, annihilator subspaces of the U side in
color i and the W side in color j are orthogonal with respect to
the nondegenerate pairing Z on the two quotient coordinate spaces.
Consequently δ_Ui+δ_Wj≤2. For equal parameters the two deficiencies
are identical. These constraints imply total D≤8: if every defect
is ≤1 this is immediate. If some U defect is 2, no different
parameter can have a W defect. If W also has a defect 2 at that
parameter then all other parameters have zero defects; its
multiplicity is at most two. If its W defect is 1, each other
parameter has U defect ≤1. If all W defects are zero the bound is
again immediate. Interchange U and W for the other case.

The A906 price census, with these partition constraints replacing
generic independence, is in fmm_a908_two_uncolored_collinear_profiles.py.
It leaves only seven profiles with possible sum of colored costs
≤57. Three are the previous 4×4 collective dimensions with
all intersections one-dimensional and individual costs ≤15.
The four additional possibilities have collective dimensions
u=4,w=5 (up to symmetry), all four U intersections one-dimensional,
W intersections (1,1,1,2), and deficiencies (0,1),(0,1),(1,2),(1,2)
in some order. Their individually allowable prices equal the
reported lower bounds, since their sum is exactly 57. In particular
if δ_Wi=2 and m_i=2 then the individual cap is 13; otherwise it is
at most 15.

For any nonzero U annihilator f of a color j, contraction of every
G_i gives (f Z)⊗(z_i−z_j), rank at most one. A nonzero f must hit
one of the four U intersection lines because these span S_U^+.
Project onto that U_i with identity there and correction image
in that line via f. After eliminating the W quotient pivots this
gives cost at least 15+d_Wi−1. For 4×4, d_Wi≥2 so cost≥16;
for 4×5 the same holds except when δ_Wi=m_i=2, in which
case d_Wi=1 so cost≥15 versus the cap 13. Contradiction.

Thus an exact 59-product formula with two noncolored atoms must
have distinct V lines, and at least one dependent pair of color
differences by A907. This does not exclude synchronized but
otherwise distinct V factors, more atoms, or outside helpers.
