# A one-direct-mode criterion for arbitrary partial-packet germs of D1046

Start at the integral Eisenstein-vertex D1046 formula, or any of its
already separated exact states with 7 products per native leaf. Select
**arbitrary subsets** of the products from its occupied leaves, not
necessarily whole leaves. Suppose the native factor planes of those
occupied leaves are direct in any one of the three modes. Then the
ordinary, unrestricted Brent germ for the selected products with the
exterior held fixed is smooth and splits into the product of its
one-leaf partial germs. Each selected leaf retains its exact subtotal
on the entire irreducible component through this point. No complete
product in that component can vanish at a finite point.

This theorem has no packet-size cutoff or native ray constraint on the
variables. Directness of one of three modes is essential to this proof;
it cannot apply to the full 48-leaf formula (each plane is dimension
four, in dimension 64). It concerns the identified local component,
not nonlocal moves jumping to other components. Characteristic zero.

## Universal full-plane double quotient

For any home leaf i and any opposite modes B,C, the natural map

```
sum_{j≠i} B_j⊗C_j  →  (B/B_i)⊗(C/C_i)
```

is injective on the entire 752-dimensional native sum. Indeed in each
D1121 sector pair, the quotient sends the j ray to the class of
b_j⊗c_j, with b_i,c_i killed. Those 47 images are independent because
exterior multiplication by b_i and c_i embeds the two quotients and
sends the images to the 47 **verified independent** compound columns
(b_i∧b_j)⊗(c_i∧c_j). The direct sector split descends by rank. This is
stronger than D1063's check for the specific 329 Strassen pair products
and remains valid under arbitrary changes of the individual leaf
Strassen coordinates.

## Separate all infinitesimal visitors

Use directness in A and a complement to the selected native A planes.
Project the tangent equation onto a home A_i and take both of the
above quotients. The home derivatives vanish; the remaining terms
come only from visitors changing their A factor, and their opposite
pair factors are independent in those quotients. Within each other
leaf the actual selected opposite pair factors are independent because
they extend to a rank-minimal seven-product decomposition. Across
leaves use the uniform double quotient. Thus no first-order change of other A factors survives into A_i. Projection
onto the common A complement, now using directness of the entire
native opposite pair span, kills changes outside all the selected
A planes too. With A visitors gone, project to A_i and B/B_i to
force every change of a B factor to stay in B_i: the original A-C
dyads of the selected leaf are independent. Similarly for C.
The remaining tangent spaces are exactly the intrinsic tangents
of the individual selected one-leaf subtotals.

## The intrinsic partial germs are smooth

Any exact completion of a selected partial leaf with no more products
extends, by adding its frozen complement, to a minimal seven-term
MM₂ formula. Near the ordinary ordered Strassen tuple, de Groote
classification realizes the full solution by physical/reciprocal gauge
and finitely many label choices. D795 shows that its full Jacobian
tangent is exactly the physical/reciprocal orbit tangent (dimension
23 in one digit). The tangent of the partial equations is therefore
exactly the subspace of the full tangent which fixes each frozen
product's three displayed factors. This equals the tangent to the
physical/reciprocal stabilizer orbit of those frozen factors. Both
group and orbit are smooth in characteristic zero. The smooth exact
orbit with this tangent dimension supplies the matching lower
dimension, proving the partial Brent germ is itself smooth. (A
nonreduced tangent thickening would increase its tangent dimension
or violate the local regular dimension equality.)

Taking the product of these intrinsic smooth families supplies the
matching total tangent dimension, so the ambient selected-packet
Brent germ is smooth and has exactly that one component. The
support conditions therefore hold on its irreducible closure.
Native A directness then fixes each selected subtotal by projecting
there, and minimality within its original seven-term leaf forbids
any finite zero product across the component.

A useful reference table of intrinsic tangent dimensions was checked
on all 127 nonempty labeled Strassen subsets against the physical
line-stabilizer count, JSON
`verify-D1126-Strassen-partial-leaf-local-germ-dimensions.json`.
