# Exact rank 17 over the universal three-slope exceptional Laurent ring

Let (R=mathbb Z[r_0^{\pm1},r_1^{\pm1},r_2^{\pm1}]). Form the D956 exceptional trace-one exterior array with the three *independent* slope units. The tensor (T_R) is native 4×4 cyclic matrix multiplication with those same 32 whole exterior atoms subtracted. Then
[
                                operatorname{R}_{R}(T_R)=17 .
]
This covers the exceptional divisor, not the full six-parameter nondegenerate exterior tori. More generally the explicit 17 products specialize over any commutative coefficient ring with the slopes units, and over any characteristic-zero or finite ring admitting a quotient to (mathbf F_2) by which the slopes map to one, this product count is sharp. In particular every arbitrary unit-slope triple over Z₂ or (mathbb Z/2^kmathbb Z) has exact core rank17. The asserted lower uses the specific binary point, not generic rank over (mathbb Q(r)).

## Independent exact Laurent certificate

Reconstruct the 17-slot F428 Newton chart from 27 exact rational points (r_ain{1,-1,3}). Interpolate each Laurent coefficient in exponents (-1,0,1) on each parameter independently. All **433 nonzero Laurent coefficients** of the resulting factor entries are integers. The subsequent verifier treats these functions as literal polynomials with integral exponents and checks all 4,096 full Laurent identities against the added-back D956 exterior projectors, using sparse dictionary multiplication, without making any interpolation or genericity assumption of its own. Specialization to r=(1,1,1) and reduction exactly recovers D961 and the F424 lower17, proving minimality over the universal ring. Every map to a coefficient ring that has such a binary quotient yields the same lower by reduction. The search and Hensel steps merely discover the certificate.

## Local ordered 49-call companion extension

On rewriting its factors, only seven mode-2 factors depend on their nonincident variable (r_1), and in each such factor this is a single common monomial (r_1^{-1}). Move it reciprocally into mode 0. Every factor of every core slot then depends only on its two incident vertex variables. Factor each of the 96 original rank-one local exterior projectors at a unit monomial pivot, and regroup adjacent vertices into the 32 exterior slots. The independent localization replay checks **all 4,096** Laurent identities again using the 49 fully factored slots and confirms a pure unit monomial entry in every factor of every slot.

Consequently, for any three invertible companions (R_0,R_1,R_2) of dimensions (a,b,c) over an arbitrary associative unital ring, this is a 49-call exact ordered scheme for format (4a	imes4b	imes4c), using inner calls of format (a	imes b	imes c). In mode 0 act on an input block by (R_0^p X_{ij}R_1^q) for the term (r_0^p r_1^q), and in mode 1 by (R_1^u Y_{jk}R_2^v). In mode 2 a term (r_2^w r_0^z) applies to the output by left (R_0^z), right (R_2^w). Before coefficient collection the ordered word is exactly
[
 R_0^{p+z} X_{ij} R_1^{q+u} Y_{jk} R_2^{v+w}.
]
Only powers of the same invertible companion are combined; no power crosses an input block. The scalar symbolic coefficient identity for each exponent triple therefore proves the ordered identity even over noncommuting ring entries. The unit pivot in every factor makes each inner call a full native grain (surjective input maps and an injective readout block), so no single-call clipping improvement is claimed. In particular 49 is not an improvement over D1069's different 48-call construction.

Reproduce with `python3 f433-replay/verify_F433_universal_exceptional_17.py` and `python3 f433-replay/verify_F433_localized_all_ring49.py`, or start with the supplied Laurent factor payload and re-run the exact identity without recovering any p-adic samples. The only imported external artifact is the pinned D956 exceptional projector family; F424 supplies the rank lower, and all current work is local.
