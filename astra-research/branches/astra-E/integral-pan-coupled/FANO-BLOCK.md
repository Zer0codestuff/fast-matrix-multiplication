# Oriented Pan macrotriangle: exact Fano block and broad repair obstruction

For each distinct unordered macro triple, the original 16 aggregate
slots split into two 8-slot sets. In all three legs each set spans 7
dimensions and has a single relation with all coefficients ±1. The
two spans sum directly in each leg. After independently multiplying
the factors by those three signs the atom weights of each block
are constant. This is checked by the literal 24-coordinate template,
not by a numerical search. The block is therefore a restriction of
the 8-point diagonal tensor to three copies of its coordinate-sum
hyperplane. Kruskal's theorem applies to each isolated block
(7+7+7≥2·8+2), but the following statement does not require uniqueness.

The projection of an oriented 7-space onto one macro-edge's entries,
with all other entries set to zero in the support sense, is a single
head line. Its factor is a sum of four of the normalized eight vectors
both in A, B and C. For the edge (0,1), the three partitions of the
eight slots into four and four are the three binary coordinates of
a bijection with F_2³. On the other two edges the partitions rotate
cyclically. Hence in Walsh coordinates over any field of characteristic
not two, the tensor is (up to a nonzero scalar) the Fano tensor
T=Σ_(a,b≠0,a≠b) e_a⊗e_b⊗e_(a+b), with 7 nonzero binary characters.
The combined head space in each leg is exactly the span of the
three basis characters of F_2³. Individual edge heads give their
cyclically rotated tuple. No Walsh transform is asserted to be
strict ternary after projection on physical matrix coordinates.
This section is about a tensor isomorphism in odd characteristic.

## No seven-product sector even modulo arbitrary two-head-leg repairs

Let H denote the three coordinate characters, V their complement,
and z the sum of all three head characters, in V. Let E be any tensor
supported on positions with at least two of the three legs in H.
This allows arbitrary corrections in the 3×3×3 corner and all
two-head pencils, including different edges, not just one same-edge
diagonal correction.

Consider the A_z slice M_z of the repaired tensor. Its row and column z
are zero: the Fano rule forbids z+z=0, and a repair with A=z private
could only modify the H×H block. On the complementary six directions
the slice has invertible antidiagonal blocks, pairing each h∈H with
z+h in V\\{z}. Arbitrary H×H changes do not affect its invertibility.
Thus det M_z=0, rank M_z=6 and adj(M_z) is a nonzero scalar times
e_z e_z^T. For s=z+h in V\\{z}, column z and row z of M_s are
e_h and e_h^T, respectively, unaltered by any allowed repair.

The Strassen polynomial condition for geometric border rank≤7 is
M_s adj(M_z) M_t = M_t adj(M_z) M_s. One can use the possibly singular
slice M_z: the identity holds for any slice triple in any ordinary
rank≤7 representation (on the dense full-rank factors/invertible-slice
chart by diagonal multiplication, hence as a polynomial identity;
then close the rank locus). Taking two distinct s=z+h and t=z+h'
gives nonzero scalar times e_h e_h'^T versus e_h' e_h^T, a contradiction.
So every repaired tensor has geometric border and ordinary rank at
least 8. This argument needs no genericity or rationality of the repair
and no bounded coefficient assumption; it applies over algebraic
closures of odd characteristics. The Fano isomorphism itself was
not made in characteristic 2.

This rules out a specific natural strategy for reducing the cubic
coefficient: replace every orientation by 7 products and repair only
by globally aggregateable two-head transfers. It does not rule out
compositions whose individual atoms have private factors on multiple
triangles, nor edits in one-head or no-head slots. In particular it
does not lower bound unrestricted dense matrix multiplication.

Primary background for the polynomial condition: [Landsberg–Michałek,
Abelian tensors](https://doi.org/10.1016/j.matpur.2016.11.004) connects
this condition to abelian matrix spaces. Standard corresponding small
Coppersmith–Winograd ranks are treated in [Conner, Gesmundo, Landsberg,
Ventura](https://arxiv.org/abs/1909.04785). The claim here is about
the explicit Pan template and its specified repairs, not a new
general Strassen commutation bound.
