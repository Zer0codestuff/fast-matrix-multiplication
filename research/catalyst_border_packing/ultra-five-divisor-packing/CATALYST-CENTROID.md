# A sharp three-mode centroid bound

For a concise tensor C of dimensions d₁,d₂,d₃, its **centroid** is the space of triples of endomorphisms whose actions on C in the three separate modes all agree. Then over any field

    dim Centroid(C) ≤ sqrt(d₁ d₂ d₃).

There is an explicit symmetric-support family of dimensions d=r²+r in each mode whose centroid and all three pair commutants have the same dimension r³+1. The bound is asymptotically attained. The example is highly nonsemisimple: all non-scalar centroid elements may be chosen in a square-zero ideal.

For the [strict-spectral catalyst lower-bound family](CATALYST-RADICAL.md), this gives a stronger **conditional** bound: if each pair commutant of the catalyst equals its centroid (i.e. every pair action extends to the third mode), then its dimension product is at least n⁴ and its largest mode is at least n^(4/3). The universal bound without this assumption remains [2n in each mode](CATALYST-COMMUTING.md). No conversion is claimed for the centroid examples.

## Linear Loomis–Whitney bound

Map a triple in the centroid to its common image tensor. This is injective by concision. Let H be the subspace of these images. For the pair of modes complementary to i, the pair-span of H is contained in the pair-span of C, of dimension d_i: compute each common image by acting on mode i alone.

For any tensor subspace H, choose a fixed mixed-radix ordering of basis triples and a row-echelon basis. The leading support L has cardinality dim H. Project a leading triple to any two modes by contracting its echelon vector against the dual basis vector of the omitted coordinate. The projected leading pair is still leading because the mixed-radix order restricts consistently on each fixed coordinate. It therefore belongs to the leading support of the corresponding pair-span. Thus each pair projection of L is at most the dimension of that pair-span. The ordinary finite-set Loomis–Whitney inequality yields the result. For completeness, the cardinality of a finite triple set is bounded by the sum of the product of its three pair indicator functions. This sum is a matrix inner product of one indicator with a product of the other two, and two applications of Cauchy–Schwarz bound it by the product of their Frobenius norms. Squaring gives precisely the product of pair-projection cardinalities. The linear argument does not assume any property of the coefficient field.

## Asymptotically sharp cyclic tensors

In each mode use r **leg** coordinates and r² **head** coordinates. Take the support and all unit coefficients of

    C_r = sum_(j,k) X^H_(j,k) Y_j Z_k
        + sum_(k,i) X_i Y^H_(k,i) Z_k
        + sum_(i,j) X_i Y_j Z^H_(i,j).

For each i,j,k, an operator takes the head coordinate (j,k) to leg i in the first factor, (k,i) to leg j in the second, and (i,j) to leg k in the third, vanishing on other coordinates. Each of the three actions separately sends C_r to the common tensor X_i Y_j Z_k. The identity and these r³ square-zero matrix-unit triples are independent.

There are no extra pair actions. In the first two modes take the third head slices first. They are all r-by-r matrix units between the two leg spaces, and force a prospective pair to have equal scalar λ on those leg blocks, vanishing off-diagonal blocks on the incompatible sides, and undetermined blocks on the head spaces. The third leg slice k has only the projection from head coordinates (j,k) to leg j and the injection from leg i into head coordinates (k,i). Commuting with these slices forces the two head diagonal blocks also to be λ I. The two remaining off-diagonal blocks are transposed across the three labels in the sense that their (i,j,k) entries correspond one-to-one, leaving exactly r³ free values. Thus this pair commutant has dimension r³+1 and coincides with the centroid in its faithful representation. The other two cases follow cyclically.

Replay: `python3 -B catalyst_centroid.py | cmp - catalyst_centroid.json`. This solves the literal pair commutant equations by independent equality-class elimination through r=12, checks every displayed central action, and verifies the leading-monomial shadow argument on small finite-field spaces. The equality-class calculations use only equality and zero constraints, so are valid in every characteristic.
