# Saturated Yang chart: only multi-poles can be base points of the moving product space

Conditional rational 6×2×8, hypothetical minimal R=68, l=6 and skew rank26. This covers both rho5/6 H26 profiles of F432, not H25 and not a new unconditional lower. Work over an algebraic closure, at generic fixed t, for the algebraic geometry; the hypotheses (in particular the earlier scalar rank5 constraint where used) may be established for rational coefficients.

Set K=ker W (dim20), J_a=f_a(U), P_t=span(f_a(U):a in the physical left row space D) (dim14), where f_a(t)y = D(a,0;t) B_perp(t)y using the simultaneous rotating column frame. The first-column pencil is lambda_r(t)=u_r+t v_r, and B_perp(t)=B_1−tB_0. Then the second-column Yang map at pivot a is exactly f'_a(t), including the derivative of both factors. In particular its projection modulo P_t is the contraction sigma_t(a) of the infinitesimal motion sigma_t:P_t→K/P_t with f_a. This differentiation is well-defined: any linear moving relation in a locally constant-rank generating family of P_t differentiates to a relation modulo P_t. The projection of the saturated Phi onto its last five K/P_t coordinates proves sigma_t(a):U→K/P_t is onto for every ordinary (nonpolar) pivot. Its target has dimension6 and its domain dimension8.

## A capacity inequality at an arbitrary nonzero pivot

A pole group G is a set of slots with a common projective first-column evaluation lambda_G(t). Let S be the union of groups with lambda_G(a)=0; put W_S=span{W_r:r in S}. Let V be the cross product row space of F464 and V(a) the image of its first prolongation under evaluation at a. Set delta(a)=14−dim V(a).

Even when D(a,0) is singular, f_a is injective by strong normalization, so the usual Yang target dimension is still 6+5*12=66. The same prolongation count as in F464, now with no surjectivity assumption at a, gives rank H_a = 26−delta(a): the evaluation kernel is the skew annihilator and dim V^(1)=18. All corresponding V rows outside S are attained by prolonging each pure coordinate row and evaluating its square at a; consequently delta(a) is at most the dimension lost on omitting the pure row spaces in S.

In the proof of Yang Lemma 10 the cancellation is multiplication by D(a,0) of an unnormalized vector. Its unnormalized residual is now supported on S rather than necessarily zero. After applying W and using exactness, the physical output sum of the five nonreference rows lies in a⊗U+W_S. Projection of the kernel of Phi to its physical input tuples therefore has dimension at most dim((a⊗U+W_S)/(a⊗U)); the kernel on skew inputs alone still equals ker H_a. Thus rank Phi≥66−delta(a)−dim((a⊗U+W_S)/(a⊗U)).

On the other hand, let k=6−rank sigma_t(a). Projection of the last five output components onto K/P_t loses exactly 5k dimensions. Hence
```
  5 k ≤ delta(a) + dim((a⊗U+W_S)/(a⊗U)).
```
There is a useful exact simplification. The pure rows outside S identify the projection of P_t to the coordinates outside S, so the pure-row loss is dim(P_t∩k^S). Since P_t⊂ker W, this is at most |S|−dim W_S. Thus for every nonzero a, single or multiple poles,
```
  5 k ≤ |S| − dim(W_S ∩ (a⊗U)).
```
This is a count of **physical term slots**, not just the number of pole groups. No joint row redundancy needs to be assumed.

## Every one-pole pivot is still onto

For a rank-two left pencil, all full left factors in G are proportional. Minimality means its right and output factors are each independent, since otherwise the fixed-left packet is a smaller-rank matrix. The generic right-perpendicular evaluation span within G is at most2 by the hyperplane growth argument (F424 with l=6). Evaluating a linear pencil at any two generic t spans all full physical right forms after placing the two evaluation spaces in direct sum, so there are at most4 independent right forms, hence |G|≤4.

For a fixed (physically rank-one) left ray its right fibre dimension is one by F424. A right-perpendicular family spanning a line generically either consists of proportional full physical rank2 right pencils, or all lies along one constant right ray. Thus the full right support has dimension ≤2, while the full left support within G has dimension ≤2. A length-minimal packet of this tensor costs at most4 products by expanding in these two-by-two input coordinates, so again |G|≤4.

On each isolated pole the RHS is at most four, and sigma_t(a) is onto there as well as off the arrangement. This is stronger than generic saturation, without any nonpolar assumption at the one group.

## A concrete incidence obstruction

The projective maximal-minor locus of the 6×8 linear matrix sigma_t(a) is nonempty and has a component of dimension at least2. One elementary proof intersects the projective image of a generic 4-dimensional vector slice of the a-space with the codimension3 determinantal variety in P^47; if the linear map on this slice has any kernel it already supplies a rank-drop point. For the dimension statement, either the linear map is injective and projective dimension gives >=2, or its kernel gives a vertex; if the image has dimension >=4, join the intersection to the vertex giving the same estimate, and if the image has dimension <=3 the projective kernel itself has dimension >=2.

At a generic point of such a component, the vanishing pole vectors span a linear space of dimension at most3 (the corresponding common projective flat has dimension at least2). They must cover at least five physical term slots, by the simplified inequality. Thus every saturated chart contains a projective plane of left covectors with total slot multiplicity at least five, necessarily including two or more distinct pole rays. This excludes every singleton chart with no five coplanar rays, even if it is not flag-sparse in F468. Conversely, dense planes or repeated rays are not covered. A rank defect k requires at least 5k incident terms and additionally one for each dimension of W_S contained in the reference output row.

Primary definitions: Yang v3, https://arxiv.org/html/2609.14393v3, §4 and Lemma 10. Arguments beyond that generic cancellation are local.
