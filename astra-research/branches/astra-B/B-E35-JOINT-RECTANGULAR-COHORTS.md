# Compatible rectangular A and B cohorts on one-defect E35

Native dimensions (2d,2d+1,2d+1), with L=d−1 and X=2d. Besides
A's previous one-column cohort, there are d−1 nonexceptional
columns (all ordinary stars h except 3); column h's A factor has
right ray g_h=a_h+e_X with a_h=e_h+e_L for h<L and a_L=e_L.
In that column the known tagged edge 6 and 9 left rays are rho_i
and rho_i+rho_h respectively (up to signs; i≠h). Vertex 1,3
are copies of rho_h and the boundary 27 is in the full ordinary
rho span. Here rho_i are upper S directions, dual up to signs to
the a_h from T. These statements can be checked directly by
substituting the E35 one-defect rebasing and completion, or using
the exact tagged factor assertions in the materializer. The
exceptional h=3 has lost slot (2,3),9, so never use it as A star.

Ordinarily, mapping several g_h to unit coordinates costs the
pure e_X row required for the B strong cohort. Instead use the
common inner basis g_L=e_L+e_X and g_h−g_L=e_h for h<L.
Place g_L at physical X; all other columns can be ordinary
coordinate vectors. A's t-column suffix contains physical X and
t−1 other selected stars, so it contains every selected g_h
under its inverse. Each ordinary B left ray rho_h, h<L,
remains on its own physical row; L can be included if B's
narrower rectangle uses all d upper rows and physical X.
Thus no loss of the strong B row, and B's chosen s ordinary
row suffix can align jointly with A's selected columns. Both
are nested via the *same* label order. Choose initial labels
0,1,2,4,...,d−2, then append 3,L for ordinary rows. Use only
initial d−2 labels for B right rays so their extra edge cohort
is intact (the older standalone B proof can use L too).

Let A miss the rectangle of its last w_A short rows by its
last t inner columns (1≤t≤d−1), B its last long row over the
last w_B columns and its previous s rows over the nested last
u≤w_B columns (0≤s≤d), C its last long row over the last w_C
columns. The distinguished long coordinate is in the nested
B column suffix whenever the latter is nonempty. Use the same
short a/rho dual suffixes as before, with A selected star
labels first in the short ordering. Put a=min(w_A,d), m=min(u,d−2).
Then the two strong-column savings and the two independent
edge/vertex/boundary packet savings give:

    d(w_B+w_C)+d[w_C=2d]
    + t*a + a*min(t,a) + t[a=d]
    + m*s + s*min(m,s) + m[s=d].

For A, an unselected star gives a edge-6 terms; a selected
star gives 2(a−1)+2=2a, plus the synthetic term when a=d.
Arranging selected row names to overlap selected stars in
min(t,a) labels gives the A price. B is the same count from
edge slots 8,11 and vertex 0,5, with a different factor and
a disjoint set of term tags. The two strong cohorts sit in
disjoint column slots. On C the strong rays include the
extra dependent ray exactly when the full short width is zero.
No two of the four reductions are counted on the same tag.

At d8, A 8×4, B width8 and four extra rows at width5, C width8
remove 68+64+36+64=232 from 2,546 to **2,314**. Sparse physical
basis keeps the structured evaluator at **21,525** linear
operations, versus **2,522+22,243** with the same masks and
compiler in identity gauge. Both verify all 21,381,376 exact
masked coefficient constraints and three noncommuting blocks.
This does not compare the 2,314 scheme against a freely
optimized global minimum; it is a constructive masked bound
and a matched arithmetic comparison.

Reproduce `materialize_E35_one_defect_three_rectangles.py FILE
8 8 8 4 --ta=4 --wb-small=5 --sparse` and run the matching
masked arithmetic compiler on its certificate. Main ledger
`16x17x17_m2314_Q_B-E35-one-defect-three-rectangle-s4-A8x4-B8-C8-small5-sparse-matched-arithmetic.json`.
