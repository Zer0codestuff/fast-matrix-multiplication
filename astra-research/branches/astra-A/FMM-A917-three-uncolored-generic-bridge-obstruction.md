# A917: three generic uncolored atoms do not save rank

For the isolated A891 quartet, suppose a 59-product formula has
exactly three uncolored atoms. In their corrections G_i write the
three parameter differences z_ia−z_ja (a=1,2,3) for colors i≠j.
If those differences are linearly independent for every distinct
color pair, the formula is impossible. This leaves synchronized
three-exception configurations, four or more exceptions, and
out-of-quartet changes.

As in A912, project the exceptional factors onto the collective
correction supports, and evaluate the deficiency annihilator
spaces on the three exceptional factor directions. Evaluation is
injective, as all correction quotients modulo these directions are
constant. For each of the three coordinates, independence of the
differences implies that no U and W evaluation can be active in
distinct colors. Thus a coordinate may be exclusive to U or W
(with arbitrary color subset), or may be shared only inside one
color. Deficiency dimensions are bounded by the incidence counts
and total D≤12.

A 59-product scheme requires 56 or fewer colored products, hence
D≥8 and A903 gives 4λ+Δsum≤D−8, where λ counts the collective
dimensions not covered by the original intersections. A915
enumerates the 35 choices for each coordinate, all compatible
deficiency dimensions, and intersections obeying this restriction.
A916 independently builds the occupancy bounds by a three-step
capacity DP and reproduces all 23 final profiles. Both use the
A903 and A899 projected-correction lower prices. In all surviving
profiles at least three colors have both defects:

* 4×4 collective dimensions: both intersection families comprise
  four lines, each deficiency ≤2, all individual color caps 14.
* 4×5 collective dimensions (up to symmetry): the U intersections
  are four lines, at least three W deficiencies are 2, all U
  deficiencies ≤1. Each cap is ≤15, and whenever the W quotient
  pivot count is only one, its cap is ≤14.

An exclusive coordinate supported by a one-dimensional evaluation
space yields a single-coordinate annihilator. Such a functional
contracted against every other correction yields rank≤1, by the
difference formula and vanishing on its own correction.

In the 4×4 case at most one coordinate can be shared: if two were
shared, the remaining exclusive one would allow at most two colors
with both defects; if all three shared, D≤6. If one is shared,
the other two must be exclusive in opposite modes, giving a
single-coordinate annihilator at a color outside the shared
one that has both defects. If none are shared, one mode has
only one exclusive coordinate and has a nonzero deficiency,
again yielding such an annihilator. The four intersections
in its mode span the collective space, so it hits some line.
Project onto that line within the target color, and eliminate
the pivots in the opposite mode (at least one). Its cost is
≥15+1−1=15 contrary to the cap 14.

In the 4×5 case, three W deficiencies of size two force two
exclusive W coordinates: with only one, the other two coords
would both need to be shared and could raise the W deficiency
to two in at most two colors. The remaining coordinate must
be exclusive to U because three colors have both defects.
Its annihilator hits one of the four U lines and projects the
correction to rank at most one. W quotient pivot count is
at least one, yielding ≥15 if it is one, otherwise ≥16.
Both contradict the relevant caps.

The scope is the generic independence profile only. The complete
two-exception theorem A912 remains stronger in that narrower count.
