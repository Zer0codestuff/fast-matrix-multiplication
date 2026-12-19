# Catalyst lower bounds beyond matrix-product direct sums

Consider the [order-m catalyst construction](CATALYST-ORDER.md), using prime ℓ, residue c of order m, and two-mode-saturated S,T. A catalyst is now an **arbitrary three-way tensor** C, not assumed to be a matrix product or a direct sum of such products. Work after scalar extension to an algebraically closed field and trim unused outside variables. Let E be its two-mode commutant: the algebra of pairs of endomorphisms commuting across every middle-mode slice.

- If `S⊗C → T⊗C` is an **exact restriction**, the semisimple quotient of E must have at least m simple factors.
- The same bound holds for **border restrictions** whenever E itself is semisimple.
- In both statements each of the two outside dimensions of C is at least the minimum, over nonzero residue orbits of multiplication by c modulo ℓ, of the sum of their least positive representatives. If c generates all nonzero residues, the lower bound is exactly `ℓ(ℓ−1)/2`; the earlier explicit matrix-product catalyst attains it. Thus this dimension is optimal even among arbitrary tensors used for exact conversion.

No bound for border restrictions with nonsemisimple catalyst commutants is claimed.

## Commutant of a packet tensored with C

Write the slices of C as matrices `Z_l:U→V`. Concision means their images span V and their common kernel is zero. In `MM(a,v,w)⊗C`, a middle slice is a matrix unit of shape w by v tensored with an `I_a⊗Z_l`. For a prospective commuting pair, simultaneously block its domain and range maps by the v and w unit coordinates. Testing each individual matrix unit forces the off-diagonal blocks to vanish: they annihilate the span of the images, or take values in the common kernel. Its diagonal equations are then

    Q_tt (I_a ⊗ Z_l) = (I_a ⊗ Z_l) P_ss   for all t,s,l.

Concision makes all P_ss identical and all Q_tt identical. Decomposing the surviving pair by its a multiplicity coordinates makes each of its entries a pair in E. This identifies the commutant with `Mat_a(E)`. Separate direct-sum packets with independent middle variables have the product of these companion algebras.

Let the semisimple quotient of E be the product of `Mat_(d_h)`. Lift its matrix units inside E to a semisimple unital subalgebra H; this is the usual split semisimple complement to a finite-dimensional algebra's nilpotent radical. An elementary lifting argument is the one in [the earlier note](MIXED.md), now with the nilpotent ideal in place of the parameter ideal, so the Newton and inverse corrections terminate. On U and V the primitive diagonal unit of factor h has positive ranks `v_h,z_h`; positivity follows because zero action on one side implies zero on the other by concision. Thus `dim U=sum d_h v_h` and `dim V=sum d_h z_h`.

## Exact conversion

Concision and saturation make the two outside maps invertible. The semisimple subalgebra obtained by inserting H in each source packet's companion algebra survives unital in the target commutant. Projecting it to the target's semisimple quotient is still injective, since any kernel would be a semisimple ideal contained in a nilpotent ideal. The paired ranks of its primitive idempotent images are unchanged when computed using the corresponding target semisimple model: filter each outside module by powers of the target commutant radical. The rank of an idempotent is the sum of its ranks on the induced filtration quotients, since its image and complementary kernel split the filtration. On each quotient its action depends only on its image in the semisimple algebra. This works over every characteristic.

The target semisimple quotient is the product over target labels and h of full matrix algebras of sizes `b d_h`. The two outside ranks of a primitive matrix unit for a target packet of width u are `u v_h,u z_h`, respectively; for a source packet they are `b v_h,b z_h`. Therefore the assumed exact conversion gives the same integral equations as a formal matrix-product catalyst with packets `(d_h,v_h,z_h)`. The minimum-valuation argument from [the order proof](CATALYST-ORDER.md) applies as written.

## Border conversion with semisimple E

The target commutant itself is then split semisimple. The [formal-slice normalization](FULL-TRANSPORT.md) applies to these arbitrary target arrow tuples: after a formal change of outside bases, its generic commutant embeds in the constant target commutant. The conjugated source subalgebra is present in that generic commutant, with unchanged primitive idempotent ranks. This gives exactly the same transport equations without requiring the catalyst's tensor itself to be a matrix product.

## Dimension bound

For the first width, choose the minimal ℓ-adic valuation among the `v_h`. The normalized residues of the minimal labels contain an entire orbit under c. Every normalized positive width is at least its least positive representative, and each occurs with positive multiplicity `d_h`. Their sum, hence dim U, is at least the smallest such orbit sum. Using `z_h` instead gives the identical lower bound for dim V. If c has full order ℓ−1, the unique orbit consists of 1,…,ℓ−1, giving sum ℓ(ℓ−1)/2. The catalyst consisting of all `MM(1,v,v)` at these v achieves both equalities. For the m=3 example ℓ=7,c=2, the two orbit sums are 7 and 14; the same reasoning shows catalyst dimensions at least 7 on both sides, achieved by widths 1,2,4.

Replay: `python3 -B catalyst_commutant.py | cmp - catalyst_commutant.json`. The program independently assembles and row-reduces the commutation equations for 45 companion systems over characteristics 2, 3 and 7, including a nonsemisimple Jordan commutant. It also checks the stated full-orbit dimension arithmetic. The exact/border distinction follows from the proof, not sampling.
