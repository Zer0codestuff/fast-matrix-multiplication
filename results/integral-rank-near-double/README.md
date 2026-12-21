# A finite integral bilinear-rank gap approaching two

Let d≥2, r=2d−1, and L=(2d−2)!. Choose an integer s>1 with s≡1 mod L. Let

    f(t) = ∏_(i=0)^(d−1) (t−s i),
    M = { b∈Q[t], deg b<d : b(0),…,b(d−1)∈Z }.

Use the binomial basis binom(t,j), 0≤j<d, of M. Write C for multiplication by t followed by remainder modulo f. The tensor T has the d square matrix slices I and s C^j, 1≤j<d. In particular the two-operand map is a restricted ordinary matrix–vector product. It takes x∈Z^d and b∈M to rem_f((x_0+s∑_(j=1)^(d−1)x_j t^j)b). There is no claim about the rank of an unrestricted square matrix product.

**Theorem.** T has tensor rank d over every field, including Q. Over a localization of Z, its rank is d if s is a unit and 2d−1 otherwise. Hence the unrestricted integer rank of T is exactly 2d−1. Any nonempty finite set of primes greater than 2d−2 can be its bad primes for localization: given their product P, take s=P^e with e the multiplicative order of P modulo L. For a single easily computed example in any dimension, pick a prime p>2d−2, and solve s≡1 mod L and s≡p mod p² with s>1. The localization theorem does not use a coefficient-size claim for the prescribed-prime choice.

For a prime p dividing s, the rank over Z/p^e is d up to e=v_p(s), and jumps to its exact native value 2d−1 at e=v_p(s)+1. At a prime not dividing s the rank stays d at all precisions.

There is also a fixed 2×2×2 tensor for each prime p whose grouped q-th power needs exactly 2^q products over every field and at least 2^(q+1)−1 over Z. The lower bound already holds modulo a specific p-power. A matching native upper is not asserted for these grouped powers. Sheshadri's Corollary 4.21 fixes the asymptotic rank at two; the result concerns finite counts. No unrestricted square multiplication rank or exponent improves here.

## 1. Integral upper bound and all field ranks

M is free with the specified basis because the first d evaluation rows of the binomial basis form a lower unitriangular matrix. All binomials are integer-valued at all integer nodes, so evaluation on the r nodes 0,…,r−1 defines an integral map E from M to Z^r.

Let L_l(t) be the r-node Lagrange polynomial at node l. Its denominator ±l!(r−1−l)! divides L. Put f_0(t)=∏_(i=0)^(d−1)(t−i). The degree-<d polynomial rem_(f_0)L_l takes the same values as L_l at the first d nodes, hence lies in M. Polynomial division by a monic polynomial is subtraction and multiplication of its coefficient entries. Since f≡f_0 mod L, the two monic remainders of L·L_l differ coefficientwise by multiples of L. Thus rem_f L_l differs from rem_(f_0)L_l by an ordinary integer polynomial and is in M as well. Define D:Z^r→M by D e_l=rem_f L_l.

For a(t)=x_0+s∑_(j=1)^(d−1)x_j t^j and b∈M, ordinary interpolation of a(t)b(t) on 0,…,r−1 is exact because deg(ab)≤2d−2. Evaluating a and b, multiplying their r values in the given order, and applying D proves the r-product claim. Taking a=t by the same argument (including the unscaled polynomial for this auxiliary argument) also proves that C preserves M. These are integral coefficient identities, so the tape works over any unital ring with the indicated order of its two factors.

For the lower count d over every base, the identity slice has ordinary matrix rank d after scalar extension to the field of fractions or a residue field.

Let G be evaluation of the binomial basis at s·0,…,s(d−1). It has integer entries and determinant s^{d(d−1)/2}. Indeed, change from the binomial basis to monomials has determinant 1/∏j!, and the Vandermonde determinant at those nodes is s^{d(d−1)/2}∏j!. The exact intertwining relation is G C = diag(s·i) G. Whenever s is a unit, G gives an exact d-product diagonal formula. This holds even in small characteristic, where some diagonal entries may coincide. In any field where s is zero, the only nonzero slice is I, which again gives d products. No argument here requires mod-p distinct roots when s is a unit.

## 2. A common-kernel bound for a scaled multiplication slice

Let O=Z_(p), k=F_p, and p^b a nonzero uniformizer power. Consider a d×d matrix slice family containing I and slices p^b X_1,…,p^b X_m. Suppose the span of the reductions of the X_j, together with I, is the regular multiplication representation of a d-dimensional commutative k-algebra A. Identify the input and output modules modulo p with the vector space of A.

Suppose a tape of length d+e works modulo p^{b+1}. Lift its coefficients to O. Cauchy–Binet on the reference slice I supplies d pivots J with invertible U_J, V_J and first coefficients ell_i(I) that are units. Adjust V_J by a multiple of p^{b+1} to make the reference I exact: subtract diag(ell_j(I))⁻¹ U_J⁻¹ times its current error. The adjustment does not change any slice modulo p^{b+1}. On every lifted slice Y the computation now gives a matrix differing by a rank-at-most-e update from

    U_J diag(ell_i(Y)/ell_i(I): i∈J) U_J⁻¹.

More specifically, the update factors through the same e extra right rows V_{J^c}, by subtracting that diagonal reference times the equality for I. Let K be the kernel of these extra rows over O. It is saturated because their image is torsion-free, so K/pK injects into k^d and has dimension at least d−e.

Write f_i for row i of U_J⁻¹. For a supplied slice p^b X_j, write λ_ij for its i-th diagonal coefficient in that reference. Also include the scaled identity p^b I, with X_0=I and λ_i0=p^b. On x∈K, exact equality with the diagonal model and the modular promise imply

    λ_ij f_i(x) ≡ p^b f_i(X_j x) mod p^{b+1}.

Take μ_i=min_j(v_p(λ_ij),b). Then f_i(K)⊆p^{b−μ_i}O, by applying the congruence at a j achieving the minimum if μ_i<b. Define the O-linear functional g_i(x)=p^{−(b−μ_i)} f_i(x) on K. Division of the congruence by p^b and reduction give, on the common space K/pK,

    bar(f_i)(bar(X_j) bar(x)) = bar(λ_ij / p^{μ_i}) · bar(g_i)(bar(x)).

The right factor depends on i but not on j. Hence for every i the pairing (a,x)↦bar(f_i)(ax) on A×(K/pK) has rank at most one. This assertion uses only that the listed reduced slices span the multiplication representation; one can choose a basis from the list if it is redundant.

Suppose A is local with one-dimensional socle and every nonzero ideal contains that socle. These conditions hold for all algebras used below. Since the bar(f_i) form an output basis, at least one does not annihilate the socle. Its multiplication pairing on A×A has zero right kernel: if x≠0, the ideal Ax contains the socle, and some ax has nonzero f_i value. Thus its pairing against K/pK has rank dim(K/pK). We have proved d−e≤1 and e≥d−1. No Gauss variables, characteristic-zero determinants of the unknown CPD, or classification of all modular tapes are needed.

For A a product of h such algebras, choose a row nonzero on each component socle and restrict the left operand to that component. The projection of K/pK to each component has dimension at most one, so the same proof gives e≥d−h.

## 3. First precision of the integral interpolation example

For p|s take b=v_p(s) and apply §2 to the slices I and s C^j from §1. Over k the module is k[t]/t^d; the s/p^b unit does not change the span of the slices divided by p^b. Its socle is the line spanned by t^{d−1}; a nonzero polynomial generates an ideal containing that line by multiplying its lowest nonzero term up to degree d−1. The native globally valid 2d−1 tape supplies the matching upper at every precision. Thus

    rank over Z/p^a = d        for 1≤a≤v_p(s),
    rank over Z/p^a = 2d−1    for a>v_p(s).

This is an exact first detecting modulus, with d arbitrary. At a prime not dividing s the d-product formula from §1 works at every precision. The assertion also gives the exact rank over composite residue rings by the Chinese remainder theorem: rank over a finite direct product of rings is the maximum of the component ranks, padding short tapes with a zero slot before combining factors.

## 4. A near doubling on powers of one fixed tensor

For any fixed prime p and integer b≥1 let P be the 2×2×2 tensor with slices I₂ and p^b N_b, where

    N_b = [[0,1],[0,p^b]].

The two slices have rank-two decomposition over every field: in characteristic p the second is zero, and in every other characteristic N_b is diagonalizable because its eigenvalues 0 and p^b are distinct. The identity slice proves that the rank is exactly two. For its grouped q-th tensor power, with the q copies of each mode grouped into one mode, the count is therefore exactly d=2^q over every field.

Over Z the power has identity slice I_d and subset-indexed slices p^{b|S|} X_S, where X_S acts by N_b on positions in S and by identity elsewhere. Multiply each subset slice by p^{b(q−|S|)} as a native first-mode restriction, and keep the original I_d as the unscaled reference. Its scaled slices now have common factor p^{bq}. After removing that common factor and reducing modulo p, the X_S form the multiplication basis of

    k[t_1,…,t_q] / (t_1²,…,t_q²).

Use the reversed physical basis for each factor so that the mod-p N_b sends 1 to t_i and kills t_i. This algebra's socle is spanned by t_1⋯t_q. Indeed, for a nonzero element pick an inclusion-minimal squarefree monomial with nonzero coefficient and multiply by the complementary monomial. The result is a nonzero multiple of the socle. The same argument with a coefficient outside the top degree shows no other monomial combination is annihilated by all t_i.

Apply §2 with exponent bq to this restriction. The original grouped power needs at least 2^{q+1}−1 products over Z, and the same lower bound is already valid modulo p^{bq+1}. The ordinary field rank is still 2^q. No matching upper is asserted for the grouped powers, and the lower bound does not separate asymptotic rank exponents. In the language of tensor ranks, the result concerns the finite ratio of absolute ranks for one fixed tensor; it is not a relative simulation cost between two tensors.

## Exact replay and literature

From this directory, run:

    shasum -a 256 -c SHA256SUMS
    set -o pipefail
    python3 -B verify.py | cmp - verified.json
    python3 -B verify_first_precision.py | cmp - first-precision-verified.json

Both verifiers use only the Python standard library. The first checks the native tapes coefficient by coefficient, the split diagonal formula and the residue cases. The second checks the divided power slices and the multiplication pairings. The proof establishes the lower bounds for arbitrary tapes; the finite replay is not a search over all tapes. See [the dated primary-source comparison](PRIOR-ART-2026-12-21.md) for the distinction from the current literature.
