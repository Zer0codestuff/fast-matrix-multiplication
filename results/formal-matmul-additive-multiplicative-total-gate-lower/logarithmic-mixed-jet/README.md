# Superquadratic additive complexity and joint gate lower bound for formal matrix multiplication

28 December 2026. **Theorem (all fields, arbitrary formal rational arithmetic circuits).** Suppose a scalar arithmetic circuit computes the product of two independent square n by n matrices as formal rational identities. Count binary scalar addition/subtraction gates A; allow multiplication by constants, arbitrary rational intermediates, divisions by nonzero rational functions, arbitrary sharing, and no depth/coefficient restriction. Separately count nonscalar multiplication/division gates M. Then

    A >= ceil(2^(omega_F/3) n^omega_F) - 3 n^2,
    M >= ceil(n^omega_F),
    A+M >= (1+2^(omega_F/3)) n^omega_F - 3 n^2.         (1)

Here omega_F is the actual square matrix multiplication exponent. Negative lower bounds are interpreted as vacuous. In particular with OpenAI's November 24, 2026 exponent theorem, this gives an addition lower with superquadratic exponent 9/4, leading constant 2^(3/4) = 1.68179..., and a total arithmetic lower with leading constant 1+2^(3/4) = 2.68179..., up to an explicit quadratic debit. The multiplication/division lower is the independently verified full-Hessian semidirect result in the [full mixed-Hessian proof](../full-mixed-hessian/README.md). No new exponent or upper algorithm is claimed.

The same gate bounds hold for batches of independent square products with n^omega replaced by the sum of n_j^omega and n^2 by the sum of n_j^2. They are valid even if all gates mix independent jobs. More generally the addition lower for any bilinear map T of input dimensions d1,d2 and output dimension d3 that is isomorphic to its input swap is

    A >= ceil(phi(D_2) phi(T)) - (d1+d2+d3)             (2)

for every spectral point phi in the appropriate field; D_2 is the matrix rank-two tensor on the two input legs with scalar output. Thus one may maximize the right side over the spectrum. In the general non-isomorphic case the same proof gives the lower measured by the spectral value of the full mixed tensor in §2, without an assertion that the flip-isomorphic numerical form applies.

The relations to actual asymptotic rank and actual omega use the standard spectrum and the named recent Li untwisting theorem; the numerical 9/4 uses the named November theorem. These are formal binary scalar arithmetic gates, not arbitrary fan-in linear-map instructions, bit queries, nondeterministic verification, or numerical/hardware error. Multiplication and division gates are free when estimating A; additions and scalar linear operations are free when estimating M. The bounds thus apply simultaneously to a common circuit. Known elementary bounds can still be stronger at small sizes.

## 0. Direct prior and independent provenance

* OpenAI, [The matrix multiplication exponent is nine fourths (Nov 24, 2026)](https://github.com/openai/math/tree/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026), Corollary 1.2 and Lemma 2.4: ceil(n^(9/4)/2) nonscalar gate lower, no separate superquadratic additive count in that statement. Its exponent theorem is the optional numerical input here.
* Li, [Semidirect sums of tensors and the matrix multiplication exponent, arXiv:2611.04175v1](https://arxiv.org/html/2611.04175v1), Theorem 2.1, explicitly permits summand isomorphisms acting nontrivially on the shared output. This is the exact prior untwisting theorem used here; Theorem 2.8 covers non-isomorphic semidirect lower bounds.
* Winograd's [On the Additive Complexity of Matrix Multiplication](https://doi.org/10.1137/0205016), classical additive lower/upper for structured bilinear algorithms; [Complexity problems in computational theory](https://www.mathnet.ru/links/6c84b25c36fdd69a1219aeefbfd9011f/rm3102_eng.pdf), p. 81 discusses the 4n^2-4 additive lower restricted to bilinear chains; the classical additive-complexity literature of Grigoriev/Karpinski ([Computing the Additive Complexity of Algebraic Circuits with Root Extracting](https://doi.org/10.1137/S0097539793258313)) counts additions while allowing rational multiplicative operations. Our normalized mixed-jet formula is an elementary logarithmic derivative identity, not a claim to have originated logarithmic differentiation.
* Sergeev, [Lower Bounds for Additive Complexity of Linear Operators and Bilinear Algorithms for Matrix and Polynomial Multiplication over GF(2)](https://www.mathnet.ru/eng/mzm14541), 2025, gives the (4−o(1))n² additive lower for bilinear matrix algorithms over GF(2), a distinct restricted model and quadratic scale.
* Raz, [On the Complexity of Matrix Product](https://doi.org/10.1137/S0097539702402147), size lower Omega(n^2 log n) for bounded-coefficient arithmetic circuits; different total-work and bounded-constant scope.
* Current 2025--26 direct additions research (e.g. [55 Additions Suffice for 3x3 Matrix Multiplication at Rank 23](https://arxiv.org/abs/2607.28676), and [51 Additions per Recursive Step for Rank-23 3x3 Matrix Multiplication](https://arxiv.org/abs/2611.12907)) concerns finite bilinear base schemes and fixed orientation/basis models, not arbitrary rational circuits.

Aggressive current arXiv/GitHub/2025--26 searches for matrix multiplication additive complexity superquadratic lower, logarithmic Hessian rank-additive gate bound, general rational arithmetic and November exponent follow-on did not locate an equal-scope lower. We therefore state the exact improvement over the named November and classical comparators, not an absolute historical priority claim beyond the bounded search. This is an independent companion to our full mixed Hessian multiplicative gate proof, with that proof unchanged. It uses no numerical rounding, sketching, matrix factorization or external sources beyond the cited mathematical ingredients.

## 1. A normalized mixed coefficient whose only new curvature comes from additions

Let F be arbitrary and x the d raw scalar variables of a circuit. Remove or replace each gate whose rational function is identically zero by a constant zero. An addition of a zero operand is then just the identity or sign; a product involving zero is zero, a division with zero numerator is zero, division by an identically zero denominator was never permitted. This conceptual simplification only reduces gate counts; no algorithm for testing identically zero gates is needed. It leaves all nonzero rational gate values and all nonzero raw variables well-defined and nonzero at some common point x0 in an algebraic closure, since finitely many nonzero numerators and denominators give a nonzero product polynomial. Its coordinates lie in a finite extension E/F.

As in the full-Hessian mixed-jet proof, evaluate every nonzero gate at x=x0+e u+f v in the ring with e^2=f^2=0, where u,v are independent copies of ALL physical input coordinates. Write

    z = z0 + e l_z(u) + f l_z(v) + ef H_z(u,v),

with z0 != 0, l_z linear and H_z bilinear. Set lambda_z=l_z/z0 and define the normalized mixed logarithmic jet, as a bilinear form,

    K_z = H_z/z0 - lambda_z tensor lambda_z.

This definition uses only field arithmetic and no actual logarithm, characteristic-dependent division, or factorial. On input coordinate i it is -(u_i v_i)/x0_i^2, a matrix of rank one. On a nonzero constant it is zero.

For z=ab, the product rule for the mixed coefficient and for the first-order linear form gives exactly

    lambda_z = lambda_a + lambda_b,
    H_z/z0 = H_a/a0 + H_b/b0
             + lambda_a tensor lambda_b + lambda_b tensor lambda_a,
    K_z = K_a + K_b.

In particular for z=a/b the product identity a=zb gives K_z=K_a-K_b. These are linear propagation of the K forms and create no new rank-one matrix. They apply also to arbitrary scalar coefficients and repeated multiplication.

For z=a±b with nonzero operand/output values at x0, write alpha=a0/z0, beta=±b0/z0 so alpha+beta=1. The ordinary first-order and mixed rules give lambda_z=alpha lambda_a+beta lambda_b and H_z/z0=alpha H_a/a0+beta H_b/b0. Subtraction of the outer product yields the exact relation

    K_z = alpha K_a + beta K_b
          + alpha beta (lambda_a-lambda_b) tensor (lambda_a-lambda_b).  (3)

The last term has matrix rank at most one. These identities are valid over characteristic two, where minus and plus coincide; in particular this is a full epsilon-eta coefficient, not an ordinary second derivative divided by two. They are identities of bilinear coefficient matrices on two full direction banks. If an operand was identically zero, use the simplified sign/identity/constant case discussed above, which contributes no new matrix.

Induct along the entire circuit. The space spanned by all normalized mixed jets lies in the span of at most d input rank-one matrices plus at most one fresh matrix per addition/subtraction. Their scalar coefficients can depend on the gate values (at this fixed point); they are constants with respect to the direction variables. For m nonzero output functions, recover the full mixed jet by H_z=z0(K_z+lambda_z tensor lambda_z), introducing at most m additional rank-one matrices. All zero outputs have zero mixed jet. Consequently, writing S for the three-tensor of the literal full mixed coefficient of all circuit outputs,

    rank_E(S) <= A + d + m.                              (4)

Indeed the decomposition uses the distinct source matrices with their vectors of linear propagation weights across outputs, and one last matrix per output. It does not merely bound the rank of each output separately. The bound is valid with arbitrary sharing and arbitrary multiplicative/division gates, because only their K propagation, not their ordinary H recurrence, matters here.

## 2. Spectral lower on the exact full mixed tensor

For a bilinear target T on U × V to W, take x=(a,b), u=(a1,b1), v=(a2,b2). The literal full mixed coefficient equals T(a1,b2)+T(a2,b1), independent of basepoint. Hence S is the semidirect sum of T and its input-swapped T^swap, sharing W, with disjoint banks in the first two modes. This is the same S as in the [full mixed-Hessian proof](../full-mixed-hessian/README.md).

For any spectral point phi over E, (4) and spectral monotonicity give

    A+d+m >= rank_E(S) >= phi(S).

If T^swap is isomorphic to T, Li Theorem 2.1 gives S asymptotically restricting to D_2 tensor T, with D_2 the two-dimensional matrix on precisely the first and second sites and a scalar output. Different isomorphisms on the shared W are explicitly allowed. Thus

    A >= phi(D_2) phi(T) - (d+m).

For a general T, the same statement with phi(S) instead of product holds, and Li's Theorem 2.8 gives its spectral mean lower when the associated wire exponent is positive. No claim that every T is swap-isomorphic.

A finite extension E/F preserves asymptotic rank of any base-field tensor: expand an E-decomposition of a power in a fixed F-basis and project to the coefficient of 1, incurring at most [E:F]^3 independent of the power. The reverse rank inequality is scalar extension. This also ensures the true matrix multiplication exponent is unchanged across this finite extension. Accordingly the generic-point choice introduces no numerical or characteristic restriction on the conclusion.

## 3. Square exponent and joint arithmetic count

Square matrix multiplication T_n is isomorphic to its input swap using input transposes and an output transpose. Put d=2n^2,m=n^2. For every spectral point the three pairwise EPR values determine its value on T_2. Take a maximizing spectral point for T_2, so phi(T_2)=2^omega_F. Square matrix multiplication is invariant under every permutation of the three legs up to local transposes/identifications, so we may permute that same spectral functional while preserving its maximizing value. The three pair values on binary EPRs multiply to 2^omega_F, since T_2 is their grouped tensor product. We may choose the first-to-second pair to be the largest, hence phi(D_2)>=2^(omega_F/3). This uses no numerical uniqueness of maximizing spectral points.

For this fixed phi, padding to adjacent dyadic powers and multiplicativity on square MM show phi(T_n)=n^omega_F for every n: take powers T_n^k, bound by dyadic square products, divide the logarithms by k and let k grow. Thus the same field-independent relation (2) gives the addition lower in (1). For independent square products, a single spectral functional simultaneously realizes their values, and their direct sum is also input-swap-isomorphic componentwise, so (2) gives the asserted additive batch lower. This is not a reduction to separate circuits.

The separate full-Hessian semidirect proof writes the full ordinary mixed tensor S as a sum of M matrices of rank at most two tensor one output vector, giving phi(S)<=M phi(D_2), and Li gives the opposite inequality phi(S)>=phi(D_2) phi(T). Thus M>=phi(T) for any swap-isomorphic T, in particular M>=n^omega_F. This recurrence and exact test are in the [full mixed-Hessian proof](../full-mixed-hessian/README.md) and no changes were made to it. Adding the simultaneous bounds gives total gate count (1), since all counted additions and nonscalar multiplicative operations are different gates. Extra scalar multiplications can only increase total work. The exact integer ceilings apply separately to M and A. Inserting the named Nov24 theorem gives the numerical leading constant without claiming exponent change or actual hardware performance.

## 4. General additive lower outside matrix multiplication

Equation (4) is a direct exact ordinary tensor-rank lower on additions, for the full mixed tensor of ANY vector rational map at a point where the chosen expression is defined and nonzero intermediate values exist. After generic choice it applies to any formal rational circuit, not just bilinear maps. What is special for square multiplication is a large *spectral* value of its structured full mixed tensor, obtained without claiming ordinary tensor rank additivity. The unconditional bound A>=rank(S)-d-m holds for the actual mixed tensor at the point, over the point's field. This is a general derivative-based additive complexity method; it does not assert a superlinear scalar-polynomial bound beyond known dimension limitations.

## Reproduction

Run bash replay.sh. The Python checker implements GF(4) and GF(8) directly as binary polynomial quotient fields, plus F_3,F_5,F_101. It checks full two-direction ordinary jets by literal evaluation of the square-zero ring, independently checks normalized logarithmic jets through all four operations, rank-one fresh-addition source and global coefficient propagation, zero/generic-chart separation and conversion to actual mixed outputs, and literal square/symmetric-exterior product Hessians. Nonzero additions in characteristic two are exercised over GF(4),GF(8), not vacuously skipped. Exact controls validate identities and dimensions; the symbolic proof applies every input as a formal identity.
