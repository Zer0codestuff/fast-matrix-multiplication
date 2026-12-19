# Complete two-mode-saturated transport, for arbitrary rectangular matrix products

The aspect-ratio assumption can be removed entirely. Take a source direct sum of arbitrary `MM(a_i,b_i,c_i)` and a target direct sum of arbitrary `MM(u_j,v_j,w_j)`, with no conditions on the ratios of the two widths. Suppose the two outside variable modes are saturated:

    sum_i a_i b_i = sum_j u_j v_j,        sum_i a_i c_i = sum_j u_j w_j.

Then over every field the following are equivalent:

1. There is a border restriction (even after extending scalars to the algebraic closure).
2. There is an exact restriction over the original field.
3. There is a nonnegative integer matrix `E` satisfying

       sum_j e_ij v_j=b_i,    sum_j e_ij w_j=c_i,    sum_i a_i e_ij=u_j.

All three linear maps may mix all source and target summands. In particular any successful degeneration in this class can be replaced by an explicit construction using only repeated rectangular diagonal blocks and reshaped rows. This resolves the general saturated mixed-aspect case left open by the earlier [dimension/semisimplicity test](MIXED.md). If either outside mode has slack the equivalence is not asserted. This is a fixed-resource theorem, not a scalar-product bound.

## The exact rule

Fix the target's independent scalar slice variables. A target is a tuple `W` of matrices from a space `U` of dimension `sum u_j v_j` to a space `V` of dimension `sum u_j w_j`. In block `j` its matrices are all the units of shape `w_j × v_j`, repeated `u_j` times, and zero on other blocks. Its commutant

    B = {(P,Q) in End(U) × End(V): QW_l=W_l P for all l}

is `product_j Mat_(u_j)`, acting by the same multiplicity matrix tensored with the appropriate identity on each side. Distinct block labels have disjoint arrow variables, so a commuting pair has no off-block entries. The unit equations force the above form in each block. See [the unit-by-unit derivation and independent replay](MIXED.md).

For an exact restriction, choose arbitrary pencils in each source middle factor using the target slice variables. Every such source tuple commutes with `A=product_i Mat_(a_i)`, acting on the two external multiplicity indices. The two outside changes of coordinates are invertible by concision and dimension saturation. Thus the commutant of the restricted tuple contains a conjugated copy of `A`, unital in both outside representation spaces.

If such a copy lies in `B` over any extension field, the ordinary matrix units give integers `e_ij`: the `u_j`-dimensional target multiplicity space is a direct sum of `e_ij` standard `Mat_(a_i)` modules for each `i`. This is elementary: the diagonal primitive idempotents of one source summand have equal image dimension thanks to the reciprocal off-diagonal units, and the central summand idempotents add to the identity. This gives the column equations for `u_j`. A fixed primitive diagonal source idempotent has ambient rank `b_i` on `U`, `c_i` on `V`. Its target description gives ranks `sum e_ij v_j` and `sum e_ij w_j`. These are the row equations.

Conversely, an integral solution describes an exact restriction. Split source axes `b_i,c_i` into `e_ij` ordered pairs of intervals of widths `v_j,w_j`, one pair per slot. Put target middle matrix `j` in each of its matching diagonal blocks. Give every such slot its own stretch of `a_i` target rows; there are exactly `u_j` rows in total. Outside variables are merely rearranged. The full trace identity is termwise.

## The point needed on the border

A limit of conjugated matrix algebras can be nonsemisimple. Simply taking a Grassmannian limit and checking its dimension is insufficient. Instead choose a formal change of bases that makes the commutant of the nearby tuple a subalgebra **of the original, constant commutant**. The argument below proves this fact directly; it does not use a characteristic-zero reductivity or averaging assumption.

Work over an algebraically closed field `K`. Use the algebraic curve criterion for membership in the closure of the restriction image, tracking coefficients of the maps on a generically lifting curve, and if necessary pass to a finite field/ramified parameter extension and completion. Equivalently, compactify the graph of the map from the parameter space, choose a curve through a point over the target with generic point in the graph, and take its normalizing completed discrete valuation ring. We obtain a tuple `M(t)` over the resulting equal-characteristic complete DVR, specializing to `W`, whose generic fiber is an actual restriction over the fraction field. Base scalars can be enlarged throughout. The outside maps of this generic restriction are invertible, since the special tuple is concise there, the dimensions agree, and concision is open.

Let `C⁰=End(U) ⊕ End(V)`, `C¹=Hom(U,V)^r` with `r` the number of slice variables. Define the linear map

    δ_W(H)_l = H_V W_l − W_l H_U.

Its kernel is `B`. Give these spaces their natural `B`-bimodule structures, acting on an arrow by `a_V Z_l b_U`. The map `δ_W` is a bimodule map because the elements of `B` commute with the arrows `W_l`. The algebra `B ⊗ B^op` is a product of split matrix algebras over any characteristic, so its modules are semisimple. Choose bimodule complements

    C⁰ = B ⊕ L₀,        C¹ = im(δ_W) ⊕ L₁.

The restriction `δ_W:L₀→im(δ_W)` is an isomorphism. Starting at the first positive order in the uniformizer, conjugate the two outside spaces by independent near-identity matrices. At order `h`, the change
`M ← (I−t^h H_V) M (I−t^h H_U)^(-1)`
subtracts `δ_W(H)` from the coefficient at order `h` and leaves lower orders unchanged. Choose `H∈L₀` to kill precisely its image component. The infinite product converges in the complete ring. The normalized tuple is `W+Z` with `Z∈t L₁[[t]]`.

Now work over the fraction field, allowing any Laurent coefficients in an endomorphism `H=H_B+H_L`. If it commutes with `W+Z`, then

    0 = δ_W(H_L) + δ_Z(H_L) + δ_Z(H_B).

The last term lies in `L₁` because `L₁` is a `B`-bimodule. Project onto `im(δ_W)`. The resulting operator on `L₀` is `δ_W + projection·δ_Z`, an isomorphism already over the DVR: its reduction is `δ_W|L₀`. Thus `H_L=0`. We have proved that **every generic endomorphism of the normalized tuple lies in the constant algebra `B` over the fraction field**.

In particular the generic conjugated source algebra `A` lies there, with the original ambient primitive-idempotent ranks unaffected by any outside change of bases. The exact integer transport argument now applies over the fraction field, giving a matrix of ordinary nonnegative integers. The resulting constructive exact map needs no extension field. ∎

## Checks

The independent earlier test solves the literal matrix-unit commutation equations for 378 small rectangular configurations. `slice.py` additionally builds the two bimodule complements blockwise, deliberately scrambles known structured or fully random perturbations by independent formal outside changes, and normalizes them through degree four over the prime fields of characteristics 2, 3 and 7. It verifies at each degree that the image component is zero and that commutators with every target multiplicity unit remain in the complement. For structured perturbations the scrambled full multiplicity algebra is recovered inside the constant algebra. These finite computations exercise the formal argument; the proof establishes all orders.

    python3 -B slice.py | cmp - slice.json
    shasum -a 256 -c FULL-TRANSPORT.sha256
