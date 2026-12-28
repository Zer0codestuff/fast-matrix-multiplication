# Full asymptotic-rank lower bound for general formal multiplication circuits

28 December 2026. **Theorem.** Let F be any field, and let T encode a bilinear map from U × V to W. Suppose swapping the two input legs yields an isomorphic three-tensor (the isomorphism may act nontrivially on W). Every formal scalar arithmetic circuit computing the map, with arbitrary additions, subtractions, multiplications and divisions by nonzero rational functions, has at least **the ceiling of the asymptotic tensor rank of T** nonscalar multiplication/division gates. Additions and scalar linear operations are free. The argument does not assume a bilinear circuit, division-free circuit, bounded depth, coefficient magnitude, or disjoint intermediate input banks.

In particular, for multiplying square n by n matrices, this is the exact finite-size lower

    s >= ceil(n^(omega_F)),

where omega_F is the genuine (unknown if the cited exponent theorem is not assumed) square arithmetic exponent. With OpenAI's November 24, 2026 exponent theorem, this becomes **ceil(n^(9/4))** nonscalar gates, eliminating the factor two in its Corollary 1.2 for arbitrary formal arithmetic circuits. The bilinear-rank lower of that paper is unchanged. This is a stronger leading constant at every size, not a new exponent. The same holds for symmetric-exterior rectangular products and arbitrary batches of independent transpose-isomorphic maps, even if a single circuit mixes their gates. For a batch of square sizes n_j the lower is ceil(sum_j n_j^omega_F), conditionally ceil(sum_j n_j^(9/4)).

The proof in terms of actual asymptotic rank uses the stated recent algebraic untwisting theorem; the numerical 9/4 and exact rectangular exponents use the named late-2026 preprints. It does not assert integral finite rank equals asymptotic rank, or compute an algorithm matching the lower at fixed size. Scope is formal rational arithmetic identities over F, not pointwise arbitrary finite-field functions, comparisons, certificates, numerical approximation, or hardware.

## 0. Direct prior and technical scope

* OpenAI, [The matrix multiplication exponent is nine fourths (Nov 24, 2026)](https://github.com/openai/math/tree/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026), Corollary 1.2 and Lemma 2.4: lower ceil(n^(9/4)/2) on nonscalar multiplication or division gates and exact asymptotic-rank exponent. The conventional bilinearization estimates rank <= 2s by taking a cross-input mixed coefficient.
* Li, [Semidirect sums of tensors and the matrix multiplication exponent, arXiv:2611.04175v1](https://arxiv.org/html/2611.04175v1), Theorem 2.1: q isomorphic summands supported on disjoint first and second banks sharing third asymptotically restrict to the fixed tensor times a q-dimensional EPR between the first two banks. Crucially, the isomorphisms may act differently on the common third bank. For general summands use Theorem 2.8 (spectral semi-superadditivity). We use its exact asymptotic restriction, not a finite untwisting assertion. Its proof uses the truncated polynomial algebra and isometric factor alignment; it applies over arbitrary fields (and here we may already work over an algebraic closure).
* Bläser, [Fast Matrix Multiplication](https://theoryofcomputing.org/articles/gs005/), Theorem 4.7: general bilinear rank/multiplicative complexity factor two, including divisions. The classical Winograd commutative schemes and [On the Complexity of Bilinear Forms with Commutativity](https://doi.org/10.1137/0209056) distinguish ordinary tensor rank from multiplicative complexity, so there is no assertion of equality with ordinary rank. The present comparison is with **asymptotic** rank for flip-isomorphic tensors.
* Vassilevska Williams [The exponents for rectangular matrix multiplication are also tight](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf), Theorem 1: the late-2026 optional numerical formula for symmetric-exterior rectangles.
* Strassen duality and finite-extension invariance are standard; see Wigderson--Zuiddam [Asymptotic Spectra](https://www.math.ias.edu/~avi/PUBLICATIONS/Wigderson_Zuiddam_2025.pdf).

Direct current arXiv, GitHub, 2025--26 searches for full Hessian semidirect multiplicative complexity, removal of the square exponent lower factor two, symmetric tensor general formal arithmetic and Li untwisting lower did not find an equal-scope result. Direct Nov24 and Li source equations reviewed again before this claim. This is a bounded novelty check.

## 1. Exact full mixed jet through arbitrary rational circuits

Choose a point x0 where all rational intermediate values are defined and every denominator used is nonzero. This is possible in an algebraic closure: finitely many nonzero polynomial denominators, and their product nonzero, cannot vanish everywhere over an infinite field. The finitely many coordinates lie in a finite extension E/F. For infinite F a point in F suffices. Work over E with two independent formal scalar parameters e,f, satisfying e^2=f^2=0, and evaluate each gate at

    x = x0 + e u + f v

where u,v are independent copies of ALL physical inputs, not just one bank each. Its value has the unique expansion

    z0 + e l_z(u) + f l_z(v) + ef H_z(u,v).

Here l_z is a linear form and H_z a bilinear form. This follows by the gate recurrence below; in particular this is a divided-free mixed coefficient, not half a Hessian or a derivative that would require characteristic different from two. Initially H_z=0; additions/subtractions propagate previous H linearly. For a product of scalar gate functions z=ab,

    H_z = a0 H_b + b0 H_a + l_a(u) l_b(v) + l_b(u) l_a(v).

For a division z=a/b the denominator has b0 !=0, so using a=zb in this ring gives

    H_z = (H_a-z0 H_b)/b0
          - (l_z(u)l_b(v)+l_b(u)l_z(v))/b0.

The first-order division l_z=(l_a-z0 l_b)/b0 is a linear form already determined by constant/linear jets. In both operations the new bilinear form is the sum of at most two products of linear forms, i.e. a matrix of rank at most two when u and v are its two modes. All coefficients in front of earlier H are basepoint scalars in E. Constant multiplication or division by a constant is linear and has zero new contribution. A nonlinear division of a constant by a variable is included if counted; the stated expression remains valid also when the local bilinear form vanishes in characteristic two. Thus the vector of final full mixed coefficients has a three-tensor expression

    S = sum_(g=1)^s B_g tensor w_g,

where B_g is a rank-at-most-two matrix between the two full direction banks, and w_g is a vector in the output coefficient space (the scalar-output propagation of its fresh bilinear form). This is an exact representation, allowing arbitrary reuse of intermediates and cancellation across gates.

For a bilinear map with x=(a,b), u=(a_1,b_1), v=(a_2,b_2), its full mixed output is

    T(a_1,b_2) + T(a_2,b_1).

It is independent of x0. Hence S is the sum of two blocks T and its input swap T^swap. The first direction bank is U⊕V and the second is U⊕V. The two summands occupy disjoint subspaces on both of these banks (U in first/V in second versus V in first/U in second), and they share precisely the original output space W: **S = T boxplus_3 T^swap**. The zeros in both same-input blocks follow from formal bilinearity, even if individual nonlinear gates had arbitrary same-input quadratic terms. We neither set those terms to zero prematurely nor assume the final output is a quadratic polynomial at an intermediate gate.

## 2. Cancel the rank-two charge using the shared-output untwisting theorem

Let phi be any spectral point over E, and let D_2 denote the rank-two matrix on the first two modes with a scalar third mode (MM(1,2,1) in Li's convention). Put t=phi(D_2), so t>=1 by scalar restriction.

Every summand B_g tensor w_g is a restriction of D_2 (also if B_g has rank zero or one). Spectral subadditivity on ordinary sums follows because such a sum is a restriction of the direct sum, using addition on each corresponding physical bank. Thus

    phi(S) <= sum_g phi(B_g tensor w_g) <= s t.

For the other direction, the two summands in S are isomorphic by the theorem hypothesis. Li Theorem 2.1 applies exactly: first and second spaces are disjoint, the third is shared, and isomorphisms may act nontrivially on the shared space. It gives S asymptotically restricting to D_2 tensor T. Monotonicity and multiplicativity of spectral points give

    phi(S) >= t phi(T).

Cancel t>0: s>=phi(T) for every spectral point. Duality gives s>= asymptotic rank over E of T. This proof uses neither a rank-additive flattening nor exact rank additivity of a semidirect sum. It uses no numerical perturbation, and no "half" operation on the Hessian.

For clarity, asymptotic rank of a tensor defined over F does not change under finite extension E/F: each E-rank decomposition of a power is expanded in a fixed F-basis of E containing 1, and its coefficient of 1 is projected out. This costs a factor at most [E:F]^3 independent of the power. The reverse inequality is scalar extension. Taking roots gives equality. Therefore the E-basepoint argument proves the same asymptotic-rank bound over the original F. The gate count is integral, giving the ceiling.

## 3. Square, symmetric-exterior, and batched products

In the square case transposing both inputs sends the reversed input order to the transpose of the original output: (B A)^T = A^T B^T with the positions swapped accordingly. More formally, the reversed block on (b_1,a_2) maps b_1 -> b_1^T, a_2 -> a_2^T, output -> output transpose, so a_2 b_1 maps to b_1^T a_2^T. These are invertible linear identifications in every field. This same argument holds for a by b times b by a, where the output is a by a and the two input dimensions agree. Therefore the theorem applies to all symmetric-exterior sizes, with the exact rank exponent from the cited VVW theorem if desired. No claim for an arbitrary rectangle with unequal exterior sides that its input-swapped tensor is isomorphic.

For square n, the identity AR_F(T_n)=n^omega_F is standard: rank is submultiplicative by Kronecker products, and the rank-exponent identity follows by block recursion/padding (or the explicit Nov24 statement). Applying the theorem gives the unconditional relation s>=n^omega_F. Inserting the November exponent theorem gives the stated numerical factor-two improvement. Previous classical finite-size MM bounds may still be stronger at particular small n. For independent products with transpose-isomorphic component maps, the direct sum is itself input-swap-isomorphic by the componentwise swap. A single mixed circuit has s>=AR_F(direct sum). For square products, one spectral point simultaneously attains phi(T_n)=n^omega_F at all n: take a maximizer for T_2 and use padding between powers of 2 to force the same exponent at every n. Spectral additivity gives the sum of n_j^omega_F, and the reverse upper on AR follows from duality (each phi(T_n)<=AR(T_n)). This is a joint lower even if the circuit mixes all independent inputs.

For general T not necessarily input-swap-isomorphic, Li Thm2.8 gives the auxiliary unconditional spectral version: if t=2^theta with theta>0, then

    s >= ((phi(T)^(1/theta) + phi(T^swap)^(1/theta))/2)^theta.

This follows from the same upper s t and the semi-superadditivity inequality. For theta=0, either summand is a restriction of S and each new term has price at most one, so s>=max(phi(T),phi(T^swap)). The theorem's transpose-isomorphic case is sharper and requires only Thm2.1. No assertion for unrelated tensors that this mean always reaches their asymptotic rank.

## Reproduction

Run bash replay.sh (Python 3 only). The checks reproduce full square-zero jet evaluation independently of symbolic gradient/Hessian recurrences, rank<=2 of every new nonlinear contribution, exact propagation from those contributions, mixed Winograd blocks and rational intermediate computations, actual separate-direction block tensors for square/symmetric-exterior MM and their shared-output transpose isomorphism. Finite fields include characteristic two. The symbolic proof, not sampling, establishes the all-input all-circuit theorem.
