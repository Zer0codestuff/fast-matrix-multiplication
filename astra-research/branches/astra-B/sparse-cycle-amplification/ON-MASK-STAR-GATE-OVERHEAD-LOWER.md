# On-mask star products cannot attain the incidence leading coefficient

Let E be the edge set of a finite C4-free simple bipartite graph
with M edges. Given independent row and column vectors of width w,
compute the ordered dot products on those M edges.
Over a field, restrict to bilinear formulas in which **each
individual product** has support entirely inside E at the level
of physical row–column pairs. Its output decoder may be completely
unrestricted, and arbitrary overlaps/cancellations on E are allowed.
Then the total products obey
\[
                        R\ \ge\ {2w\over w+1}M.
\]
At growing width this is \( (2-o(1))M\). This differs from a dense
rectangle-cover obstruction (the decoder here may mix every
product into many outputs). It is not a rank lower bound for
unrestricted formulas, and does not apply to a gate merely because
its off-mask contributions cancel globally.

## Proof

Write \(V\) for the M-dimensional desired subspace in the ordered
pair coefficient space \(A^*\otimes B^*\), with basis
\(T_{xy}=\sum_p A_{xp}^*\otimes B_{yp}^*\) for \((x,y)\in E\).
The independence follows from disjoint physical pair supports.
A shortest formula in the on-mask class has independent product
dyads: if one dyad is a linear combination of the others, absorb
its output vector into the corresponding remaining output vectors
and remove that product, without changing any input factors.
Let \(U\supseteq V\) span these R dyads, so
\(\dim U/V=R-M=d\).

The product support of nonzero row and column factors is the
Cartesian product of their physical row and column support sets;
over a field, a nonzero scalar pair never multiplies to zero.
Since E is C4-free, every such nonempty rectangle has a singleton
side. Assign the corresponding dyad to its unique row star or
its unique column star, choosing arbitrarily if both sides are
singletons. Count \(R_\mathrm{row}\) and \(R_\mathrm{col}\).

For a row x let \(U_x\) be the span of dyads assigned to that row,
\(r_x=\dim U_x\) their count, and \(\ell_x=\dim(U_x\cap V)\).
Every vector of the intersection is a combination of \(T_{xy}\)
over neighbors y of x, because all other physical row blocks
are disjoint. The possible column combination vectors form an
\(\ell_x\)-dimensional space \(L_x\) in the physical column index.
Contracting an arbitrary element of the intersection in the
A-factor with all w row-lane vectors produces exactly the direct
sum of w copies of \(L_x\) in \(B^*\): selecting lane p yields
the coefficient combination entirely in lane p. Thus the linear
B-support of the intersection has dimension \(w\ell_x\).
It is contained in the span of the \(r_x\) column forms in U_x;
hence \(r_x\ge w\ell_x\).

Because \(V\) decomposes by physical row, the projections of all
\(U_x\) in the quotient by V are in disjoint direct summands;
equivalently, if their sum belongs to V then each row block
already belongs to V. They sit inside \(U/V\), so
\[
 d\ge\sum_x(r_x-\ell_x)\ge (1-1/w)R_\mathrm{row}.
\]
Transposing the two support roles gives
\(d\ge(1-1/w)R_\mathrm{col}\). Add, and substitute \(d=R-M\),
to obtain the bound. Width w=1 is just the flattening lower
bound R≥M. Zero gates can always be removed.

On the affine plane mask \(M=Q^3\), C4-freeness follows since any
two distinct lines share at most one point. The RR/inverse-graph
algorithm may genuinely use off-mask correction products; its
leading coefficient 1 at polynomial widths is outside this
support-restricted model.
