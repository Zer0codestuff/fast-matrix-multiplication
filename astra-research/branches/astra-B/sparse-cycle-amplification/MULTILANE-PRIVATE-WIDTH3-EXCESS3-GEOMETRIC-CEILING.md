# Exact width three, excess three: at most four outputs, over every field

**Scope.** In the projected private matching-tape model (literal crossing
corrections excluded from the private count), an exact width-three tape with
\(r=k+3\) private products has \(k\le4\), over any field. This is not a
claim about ordinary tensor rank of a whole sparse multiplication operator or
its correction bank. In contrast the projected border count is \(k+2\) for
all \(k\). An exact \(k=4,r=7\) witness is replayed over both \(\mathbb F_3\)
and \(\mathbb F_5\), so the ceiling is not vacuous. The proof does not rely
on either census.

## 1. Three-dimensional feature configuration

Let the decoder \(W\in F^{k\times r}\) have full row rank, and choose a basis
for \(\ker W\) with feature columns \(x_j\in F^3\). For each output \(i\) let
\(R_{ij}\) be the actual \(3\times3\) dyad (possibly zero) contributed by gate
\(j\) in the \(i\)-th equal-position input block. Choose right-inverse
coefficient rows \(\alpha_i\); then, in any chosen linear gauge,
\[
 R_{ij}=\alpha_{ij}I+M_i(x_j).
\]
The classes of the \(\alpha_i\) modulo the three common feature rows are
linearly independent: the combined \(r\times r\) coefficient matrix is
invertible. Neither a zero feature nor proportional features are possible.
If \(x_j=0\), every \(R_{ij}=\alpha_{ij}I\) forces \(\alpha_{ij}=0\).
If \(x_h=t x_j\) with \(t\ne0\), \(R_{ih}-tR_{ij}\) is scalar \(I\) and has
rank at most two, forcing equal scaling also in all \(\alpha_i\).
Either case contradicts invertibility. Thus the \(r\) features are distinct
projective points \(X\subset\mathbf P^2(F)\).

Let \(\phi_i\) be \(M_i\) modulo the scalar matrix, of rank \(s_i\le3\), and
let \(L_i\subset\mathrm{Mat}_3(F)\) be the inverse image of
\(\operatorname{im}\phi_i\) under this quotient. The dyads \(R_{ij}\) span
\(L_i\): their projection spans the quotient, and their decoder combination
for output \(i\) gives \(I\). So select a basis of \(L_i\) from dyads.
An invertible matrix in the span ensures \(s_i+1\ge3\), and among the chosen
dyads some triple has independent left and right factors. Indeed apply
Cauchy–Binet to any expression of the invertible matrix as a weighted sum
of the basis dyads. By independent changes of left and right bases, those
three become \(E_{11},E_{22},E_{33}\). The original scalar direction becomes
an invertible matrix \(J\); projection here is along \(FJ\), not necessarily
the identity after this change of bases.

## 2. Classification of each lane lift

* If \(s_i=2\), \(L_i\) is diagonal in the displayed bases. Its rank-one locus
  consists of the three coordinate rays, and their projections are distinct
  (no two dyads differ by a nonzero multiple of \(J\)). Their inverse images
  are three lines in the feature plane through the center
  \(\mathbf P(\ker\phi_i)\). All features lie on these lines, and all three
  directions occur since \(I\) is in the span. On each line an adjusted
  \(\alpha_i\) is a homogeneous linear form, zero at the center; choose a
  matrix section of \(\phi_i\) that itself vanishes on the center. For fixed
  center and same three lines the space of such functions modulo global
  linear forms has dimension at most \(3-2=1\): a single slope per line and
  the two-dimensional space of forms vanishing at the center. A given
  center admits only one triple since all three directions must occur on
  \(X\). Call this a pencil row.

* If \(s_i=3\), \(L_i=\{\operatorname{diag}(a)+tuv^T\}\), with \(uv^T\)
  having a nonzero off-diagonal entry. For \(t=0\) the rank-one points
  are the three diagonals. At \(t\ne0\) set \(t=1\). Every rank-one
  completion now has the off-diagonal pattern
  \(O=(\operatorname{supp}u\times\operatorname{supp}v)\setminus\Delta\)
  with prescribed nonzero entries. The bipartite graph of \(O\) includes
  only incident vertices. If connected, multiplication along its edges
  fixes all incident left/right factors up to the single common reciprocal
  scaling. An optional nonincident row can only be the index of the unique
  incident column (otherwise adding it would create another off-diagonal),
  and the dual statement holds for an optional column. If both are possible,
  \(O\) is a single edge \(a,b\), and the optional row and column cannot
  both be used: they would create the reverse edge. The rank-one locus in
  that case is two lines in
  \(\langle E_{aa},E_{bb},E_{ab}\rangle\) plus the third diagonal point.
  If only one optional vertex is possible, the locus is one line (with its
  optional diagonal point) plus at most two isolated points; with no
  optional vertices it is at most four points.

  If the graph is disconnected, take incident vertices from two components.
  Every cross pair must be on the diagonal, so each component has one row
  and one column, and the two edges are reciprocal. A third component would
  violate the same cross-pair rule. The rank-one locus is then the nonsingular
  conic in the projective space of \(2\times2\) blocks with two
  proportional opposite off-diagonals, plus the third diagonal point.
  (The conic is \(ab=Ct^2\), \(C\ne0\), nonsingular even in characteristic
  two.) No optional vertices are possible in this case.

  In each positive-dimensional case the indicated containing plane
  (respectively the indicated line in the one-line case) has no invertible
  matrices: it is supported in two rows/columns, or in one row/column for
  the single projective line. Its projection along \(J\) is therefore
  injective, and the rank-one lift on the projected indicated set is
  linear. In particular \(\alpha_i\) agrees with a global feature-linear
  form on the conic, on the one line, or on the union of both lines,
  respectively.

## 3. Incidence ceiling if \(|X|\ge8\)

If a conic row exists, at least \(|X|-1\ge7\) feature points lie on its
conic. No three lines can cover those points, and the other line types cannot
meet them in seven points even with their exceptional points. A different
conic row would have at least \(|X|-2\ge6\) points in common, contrary to
Bézout for distinct nonsingular conics over the algebraic closure. All rows
are therefore linear on the same conic, up to changing their global
feature-linear form, and their quotient span has dimension at most one.

If a one-line row exists, that line contains at least \(|X|-2\ge6\) points.
Every other admissible row must contain this line in its linear set: a pencil
not containing it meets it at most three times, a two-line row without it at
most twice plus its exceptional point, and another one-line row without it
at most once plus two. Conics were handled separately. Then all adjusted
rows are supported on the at most two features outside this line.

It remains to consider pencils and two-line-plus-point rows alone. If
two distinct pencil centers admit a common line, the two pencils cover
at most four common points off that line (their other two lines
intersect in at most four points). This line contains at least four
features, so all pencils and all two-line rows contain it (the latter
otherwise meet it in at most three features including the isolated
point). Thus every adjusted row is supported on at most four features.
One independent global linear form vanishing on the line but nonzero on
its complement still lies inside this support space, so the quotient span
has dimension at most three. The complement is nonempty because \(X\)
spans the feature plane.

If there are two pencil centers with no common line, their intersection is
a grid of nine pairwise intersections, at least eight of which belong to
\(X\). All nine pairwise intersections are distinct: a repetition occurs
only when a line of one pencil contains the center of the other pencil,
in which case three intersections coincide and at most seven distinct
points remain. Every other line has at most three grid points, and no
two-line-plus-point row is possible (at most seven features). Any new
center's pencil cannot use a grid row: after removing that row, one other
row still has three features, whereas two new lines other than grid rows
can hit it only twice. Using two grid rows would force the old center.
The same holds for grid columns. A new center cannot belong to \(X\),
since three lines each meeting \(X\) at most three times could then cover
at most \(1+3(3-1)=7\) points. Its lines therefore partition \(X\) into
parts of sizes \(3,3,3\) or \(3,3,2\). Each line determines a permutation
of the three grid columns across the three grid rows, uniquely even in
the part of size two. In the eight-point case the full-size triples avoid
the one missing cell; the remaining two cells and that missing cell
necessarily complete a permutation, since the two disjoint full-size
permutations leave a third permutation. Thus in either case a new pencil
determines a partition of the \(3\times3\) grid into three permutation
transversals. There are exactly two such partitions (the even and the odd
permutations), each specifying at most one center. Including the two
original pencils, there are at most four centers, so the quotient span
has dimension at most four.

Finally suppose at most one pencil center exists. Any two distinct covers
by two lines must share a line: otherwise the union intersection has at
most four points, plus at most two exceptions, not eight. A pairwise
intersecting family of two-element sets either has a universal member or
is the three pairs on three members. In the latter case each line has at
most one point outside the union of the others, and there are at most
three intersection points. If a point outside all lines exists, it uses
up the exceptional allowance of every cover and there are no exclusive
points on the lines. Thus these three pairs never cover eight features.
In the universal-line case, if at least four features are off the common
line, any two distinct second lines each have to cover all but one of
them, and so intersect on at least two of these features, impossible. In
consequence either every cover is the same, yielding at most one quotient
dimension (the linear lift on their union), or at most three features are
off the universal line, yielding at most two quotient dimensions. Adding
the optional pencil center's at most one gives at most three.

Every case limits the independent quotient rows to at most four.
But \(|X|\ge8\) in the given excess is \(k\ge5\); contradiction.

## 4. Replay and scope

The brute F3 census (\(339^3=38{,}958{,}219\) triples) and a separate
similarity-orbit replay (25,425 triples) give identical quotient-rank
histograms for seven, eight and nine features. F5 uses 980,475 orbit
triples. Both fields have a seven-product tape. The artifacts
\(\texttt{PRIVATE-WIDTH3-EXCESS3-F3-EXACT-WITNESS.json}\) and
\(\texttt{PRIVATE-WIDTH3-EXCESS3-F5-ORBIT-WITNESS.json}\) each store
all 144 desired coefficient checks, with literal crossing coefficient
lists. Negative census results are consistency checks only; Sections 1–3
give the negative theorem over every field, including algebraic closures.
