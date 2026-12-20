# A907: no tied-quartet saving with a generic pair of uncolored atoms

This extends A905. Suppose an attempted formula of length at most
59 for the tied quartet has exactly two uncolored atoms, indexed a=1,2.
In the parametrization of A905, normalize the four corrections as

  G_i = G_* + x_1⊗z_{i1}⊗y_1 + x_2⊗z_{i2}⊗y_2.

(The fourth parameter remains zero in both atoms.) Assume that for
every pair of distinct colors i,j, the two differences
z_{i1}−z_{j1}, z_{i2}−z_{j2} are linearly independent. Then no such
formula exists. This condition is sufficient, not necessary.

## Deficiency constraints

Write X=span(x_1,x_2), Y=span(y_1,y_2). Let S_U^+,S_W^+ be the
collective support spaces of dimensions u,w. Under the assumed
pairwise independence, they contain X,Y (contract one of the
G_i−G_j differences to isolate each dyad). All corrections have
the same quotient support modulo X,Y. Define δ_Ui,δ_Wi as the two
deficiencies in these collective spaces. Annihilator functionals
of the individual supports are represented injectively by their
evaluations on (x_1,x_2) or (y_1,y_2); their dims are the δs.
The support of this evaluation subspace is the set of coordinate
positions where it is nonzero for at least one functional.

For a functional f annihilating the U support of G_i and g
annihilating the W support of G_j, double contract G_i−G_j. If
i≠j, independence of the two differences says that
f(x_a)g(y_a)=0 for both a. Thus each coordinate can allow U and
W deficiencies only in the same single color, or can allow
deficiencies of just one of the two modes across arbitrary colors.
Counting coordinate incidences bounds D=Σ(δ_Ui+δ_Wi)≤8.

The same A905 price sum applied independently to each correction
must give ΣR(Y_i)≤57, so their collective-space slack must be zero,
and ΣΔ(l_i)+Δ(m_i)≤D−6≤2. In particular every l_i,m_i∈{0,1,2}
and at most one is 2. Also u=Σl_i,w=Σm_i.

## Small exact profile census

A906 enumerates the 35 coordinate-permission masks for each
of the two coordinates, allows every admissible dimension below
those incidence counts, and all 1,280 nonnegative intersection
profiles of total Δ at most two. It tests the two A903 slice
prices and additionally the independent projected-correction
prices a_i−l_i−a_i·m_i and b_i−m_i−b_i·l_i, where
a_i=u−δ_Ui and b_i=w−δ_Wi are actual correction mode dimensions.
These last inequalities follow from A899's choice of a
projection whose image on the correction lies in the actual
intersection. The census does not assume these bounds are tight.

Up to color and U/W swaps, three profiles can reach total
colored cost ≤57. All have u=w=4 and l_i=m_i=1 for all
colors. At least three colors have both defects (1,1); the
remaining pair of defects is (0,0), (0,1), or (1,1).
Each individual cost is at most 15 in any proposed length ≤59:
the other three lower prices are at least 14 each, and a
cost greater than 15 would make the sum exceed 57. In the first
two profiles the fourth cost lower bound is 15; in the last
all four lower bounds are 14.

## Why these profiles cannot occur

With at least three colors carrying both deficiencies, one
coordinate must be reserved exclusively for U-deficiencies
and the other exclusively for W-deficiencies. Indeed if a
coordinate serves both modes at all, it can do so only in one
color, and the other coordinate could not give both defects
to the other two colors. Interchange the two atoms if needed,
so the W-deficiency functionals all vanish at y_1. Choose any
color j with a W deficiency; a corresponding nonzero
annihilator g then has g(y_1)=0, g(y_2)≠0. With g fixed,
contract every correction G_i along W. Since G_j g=0, we get

  G_i g = g(y_2) x_2⊗(z_{i2}−z_{j2}),

which has matrix rank at most one.

The four one-dimensional intersections of W supports with
the original W_i form a direct basis of S_W^+. Thus g is
nonzero on the intersection line in some color i. This
restriction of g lets us project to W_i, identically on W_i,
while mapping supp_W(G_i) to its intersection line using g
normalized there. The projected correction has rank at most
one. Independently first eliminate the U quotient pivots;
there are a_i−l_i≥2 of them. The resulting color cost is at
least 15+2−1=16, contradiction.

Hence any successful two-uncolored formula has a genuinely
synchronized pair of color parameter differences (dependent
in the abstract Mat3 space). A907 does not exclude it,
more uncolored atoms, or out-of-quartet helpers.
