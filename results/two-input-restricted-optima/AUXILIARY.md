# Two auxiliary facts for the border optimum

For the ordinary product, (F) below is any field and all geometric
border-rank arguments can be made over its algebraic closure. These are
the only separate ingredients of the border lower beyond the case analysis.
The exact-rank theorem is independently proved in the main note.

## Coordinate specialization of the two input spaces

Give each contracted coordinate a different integer weight, with opposite
signs in the two input modes. Give the left and right exterior coordinates
independent weights. Choose their scales as distinct powers of a sufficiently
large base, so all physical coordinates in either input have distinct
weights. Multiplication then transports the two diagonal inputs to the
induced diagonal output: the contracted weights cancel term by term.

Choose a row-echelon basis of each prescribed subspace with respect to the
order of its coordinate weights. Apply the diagonal action by powers of
a parameter t to both bases and divide each basis vector by the power at
its pivot. The bases are regular at t=0 and specialize to linearly
independent coordinate vectors. Thus the original restricted tensor, up
to invertible basis changes for t≠0, specializes to the corresponding
coordinate-mask product. Border rank does not increase under this operation
because its sublevel sets are Zariski closed. This argument makes no
semicontinuity assertion for exact tensor rank.

## Disjoint outer and opposite dot

A 3-by-n outer product together with a disjoint dot of length 2n has
geometric border rank at least 3n+3. Here n≥120 suffices. This is the
needed specialization of the all-shape disjoint bound; the proof is
included to keep the packet standalone.

Write the three tensor spaces as A_s⊕U, B_s⊕V, C_s⊕Fz. The dimensions
of A_s,B_s,C_s are 3,n,3n, and the dot pairs U,V of dimension 2n.
Suppose border rank at most r=3n+2. Set d=n+2 and take a generic
projection π:C→S of dimension d. The Koszul flattening from
B*⊗Λ²S to A⊗Λ³S contributes at most H=binom(d−1,2) per term.
Its rank is exactly rH on a nonempty open set of projections. For a
witness, identify S with polynomials of degree <d, project the outer
output basis c_(i,j) to x^(i+j) for 0≤i<3,0≤j<n, and project z to
any nonzero vector. In the dual exterior map of the outer product,
fix the wedge of two distinct evaluation covectors. Append a third
different evaluation and take the short polynomial that vanishes at
the old two points but not at the third. Only the third contraction
survives. Evaluation covectors span the long polynomial dual and
wedges of distinct evaluations span Λ²S*, by Vandermonde. The outer
flattening is therefore injective, of rank n·binom(d,2)=dH; the dot
adds 2nH in disjoint rows and columns. Exchanging the two input modes
and using wedge degree n−1 gives the analogous saturation, with the
degree <n short-polynomial role replaced accordingly.

Take simultaneous limiting r-planes F_AB, F_AC, F_BC of the pair spans
of a generic rank-r degeneration. Their three-way intersection inside
A⊗B⊗C contains a limiting r-plane spanned on the generic fiber by the
three-factor simple terms. This follows by the projective Grassmann
incidence closure; generic pair independence holds in these dimensions.
All three pair spaces contain the respective slice spaces.

At saturation, the images of the r individual wedge maps span exactly
the image of their sum, since each rank is at most H and the total rank
is rH. Closed graph incidence at the limiting full rank implies that
(id_A⊗π)(F_AC), wedged against Λ²S, is contained in the image of the
outer-plus-dot wedge map. This holds for the same limiting pair plane
and every fixed π in the open set. In a U row the image is exactly
π(z)∧Λ²S. Therefore for a row w of F_AC in U, π(w) is proportional
to π(z), by projecting away π(z) and using 2≤d−2. If w,z had been
independent, another generic π would preserve their independence.
Thus each U row of F_AC lies on z. The exchanged saturation similarly
puts every V row of F_BC on z. Since the original dot slices are
already contained in the two planes, each is a direct sum of its
short rows and the exact U⊗z or V⊗z block. Its short-row dimension
is r−2n=n+2.

Let X be the three-way intersection. Its projection outside the short
A_s⊗B_s rows is supported on z. This projection has dimension at
most r−3n, because F_AB already contains the full short A_s⊗B_s.
Within the short rows, quotient by the original short AC slice space,
tensored with B_s. This loses at most 2n dimensions: the original
short AC slices have dimension n and the enlargement has two extra
directions. The kernel consists of I_3⊗Y with Y an endomorphism of
the n-dimensional long factor, using C_s=A_s*⊗B_s*. The short BC
condition forces the image A_s*⊗Y inside the short BC plane. Modulo
its original A_s*⊗F I_n, each independent class of Y contributes
three independent directions. There are only n−1 extra directions,
so this kernel has dimension at most 1+floor((n−1)/3). Consequently
dim X≤r−3n+2n+1+floor((n−1)/3)<r. This is the contradiction.
The construction with shared variable is handled by unmerging one
input coordinate in the main companion, not by assuming border-rank
additivity.

Sources for the standard ingredients: [Landsberg–Ottaviani](https://toc.ilab.sztaki.hu/articles/v011a011/v011a011.pdf)
for the exterior projection, [Conner–Harper–Landsberg](https://arxiv.org/abs/1911.07981)
for the three-pair method, and [Schönhage](https://doi.org/10.1137/0210032)
for the classical outer/dot construction. This lemma is the proved
specialization of the independently checked all-shape source
(5c3a2b68…d1a86), not a new claim of priority for the standard ingredients.
