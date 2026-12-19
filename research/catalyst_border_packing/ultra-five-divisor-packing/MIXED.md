# Unequal aspect ratios: two saturated modes and a matrix-unit test

The determinant classification in [TRANSPORT.md](TRANSPORT.md) assumes square slice matrices, or one common aspect ratio after a blow-up. Here all source and target aspect ratios may differ. Write the source as a direct sum of `MM(a_i,b_i,c_i)` and the target as a direct sum of `MM(u_j,v_j,w_j)`. Assume the two outside modes have equal dimensions:

    sum a_i b_i = sum u_j v_j,       sum a_i c_i = sum u_j w_j.

**Exact restriction:** necessary and sufficient is a nonnegative integer matrix `E` satisfying

    sum_j e_ij v_j=b_i,    sum_j e_ij w_j=c_i,    sum_i a_i e_ij=u_j.

For **border restrictions**, without any aspect assumption:

- Always `sum_i a_i² ≤ sum_j u_j²`.
- If these two sums agree, the packets must be identical up to permutation, including their two ordered widths. Conversely equality of packets gives an exact map.
- If every `u_j=1`, the full exact transport criterion remains necessary even on the border. In particular all `a_i` must also equal one.

These are not a full decision rule for the general border case when the target commutant is larger and noncommutative.

## Why ordinary intertwiners are useful

Think of the chosen-mode slices as a family of matrices `M(x):U→V`. Its two-mode endomorphism algebra is

    End(M) = {(P,Q): Q M(x)=M(x)P for every x}

with componentwise multiplication. A generic square or rectangular block with independent variables is a family of all matrix units. Between distinct target blocks a commuting pair has zero off-diagonal entries: arrows supported on one individual block annihilate the other one, and their images span the first block's codomain; their kernels have zero common intersection in its domain. Within a block the equations on all matrix units force the pair to have form `(H ⊗ I_v, H ⊗ I_w)`, with arbitrary `H∈Mat_u`. Thus the full algebra of the target identifies with `product_j Mat_(u_j)`.

After choosing arbitrary linear slice pencils in each source summand, its matrices still commute with the embedded algebra `A=product_i Mat_(a_i)` acting on the free multiplicity coordinates of both spaces. Concision of the target and dimension saturation make the two outside maps invertible in any actual restriction. Their change of bases therefore embeds `A` unitally in the target commutant. Matrix units decompose each target multiplicity space as a sum of the standard `Mat_(a_i)` modules with multiplicities `e_ij`: the diagonal units project onto equal-sized spaces and the off-diagonal units give their inverse pairs of maps. This gives the column equation for `u_j`. A fixed primitive diagonal unit of source group `i` has rank `b_i` on its domain and `c_i` on its codomain, measured after transport as `sum e_ij v_j` and `sum e_ij w_j`. This yields the other two equations. Conversely, split both axes into these matching rectangular blocks and repeat each target middle matrix in the corresponding diagonal blocks. This gives the exact construction over the original field.

## Limits

Work over an algebraic closure for border impossibility. Concision in the two full modes is an open condition. In a one-parameter border family it therefore holds generically, so both outside maps are generically invertible. Track the conjugated image of `A` as a subspace of the fixed ambient `End(U) × End(V)`. The Grassmannian is projective, so along a limiting curve it has a limit `A_0` of the same dimension. Containing the identity, being closed under multiplication, and commuting with the slices are closed incidence conditions. Hence `A_0` is a unital subalgebra of the target commutant. This immediately proves the dimension inequality.

If the dimensions are equal, `A_0` equals the whole target commutant and is a product of full matrix algebras. If all `u_j=1`, `A_0` is a unital subalgebra of a product of copies of the ground field; it is finite-dimensional, reduced and commutative, hence is itself a product of fields over the algebraic closure. In either case `A_0` is semisimple and matrix units lift, as detailed next. Thus it has the generic matrix-algebra type and the same two ambient primitive-idempotent ranks. The exact transport conditions again follow. In the equal-dimension case the integer equations force a one-to-one pairing: every source and target occurs, and `sum_j (sum_i a_i e_ij)²≥sum_i a_i²` has equality only for a permutation with values 1. In the all-diagonal case semisimplicity and the inherited commutativity require all source multiplicities one.

### Elementary matrix-unit lifting detail

Use the usual curve criterion for a Zariski closure and pass to a completed discrete valuation ring `R` with uniformizer `t` along the curve (after scalar extension if required). The limiting Grassmannian subbundle is a finite free `R`-algebra `B`, with special fiber `A_0` and generic fiber the conjugated source algebra. A complete family of orthogonal primitive diagonal idempotents of the semisimple special fiber lifts: correct an approximate idempotent by Newton's step `z←z−(z²−z)(2z−1)⁻¹` until it converges, and lift the remaining idempotents inside the complementary corner. The inverse exists since its reduction squares to 1; the formula works in characteristic 2 as well. Choose the last idempotent as the remaining complement.

For each simple block lift off-diagonal units `x_h,y_h` in the opposite corners connecting a fixed first index to index `h`. The corner element `y_h x_h` is the identity modulo `t` and so is invertible there. Normalize to `y_h x_h=e_1`. Then `x_h y_h` is an idempotent equal to its corner identity modulo `t`, hence invertible and equal to that identity. All products `x_h y_l` within each block give exact matrix units. They reduce to a basis of `A_0` and hence form an `R`-basis of `B`. Its generic fiber has exactly this simple block type. A lifted primitive idempotent acts on `U_R,V_R` by projectors onto free direct summands, of unchanged ranks at the two fibers. These facts give the required equalities without characteristic-zero trace arguments.

## Examples and replay

- `MM(4,7,7)` cannot border-produce `MM(2,2,12) ⊕ MM(2,12,2)`. Outside dimensions equal 28; the other target space has dimension 48 versus 49 available. Endomorphism dimensions are 16 versus only 8.
- `MM(5,11,10)` cannot border-produce `MM(3,5,10) ⊕ MM(4,10,5)`. Outside modes are both saturated, and the third mode fits. Both endomorphism algebras have dimension 25, but one is `Mat_5` and the other `Mat_3 × Mat_4`.
- `MM(2,11,11)` cannot border-produce two copies each of `MM(1,2,8)` and `MM(1,8,2)` plus `MM(1,2,2)`. The larger five-dimensional target commutant is diagonal; it cannot contain a semisimple limit of the source `Mat_2`.
- `MM(2,7,9)` does produce `MM(4,2,1) ⊕ MM(2,3,7)`, using two slots for the first target and one for the second.

Run `python3 -B mixed.py | cmp - mixed.json` and `shasum -a 256 -c MIXED.sha256`. The replay solves the literal two-mode commutation equations on the named configurations and 378 independent small rectangular two-summand systems. Its elementary difference/equal-zero constraints are valid in every characteristic. The proof, not sampling, establishes the limiting statements.
