# Large explicit reciprocal-polynomial fibers sharpen the all-degrees mask

Separate extension of MULTI-DIAGONAL-ALL-LABEL-DEGREES.md. For fixed
prime p and all q=p^h, the width-two affine-incidence mask has
ordinary exact signed-ternary circuits with
```text
  q^3+O_pigl(q^3(log h)^2/higr)
```
ordered data products. This proof replaces norm asymptotics by
elementary factor choices and applies equally to p=2 label fields.
For square orders the Hermitian-direction leading-one proof still
has the stronger overhead O(q³ log h/h). No claim of data exponent.

Keep the coefficient reversal f, the symmetric label subspace V
of dimension d, and the margin-restricted polynomial directions
of the all-degrees theorem. In particular every allowed s satisfies
(f(lambda s)=lambda f(s)) for all λ∈V, and same-fiber directions
generate pairwise disjoint punctured sets up to sign.

## A. A uniform, constructive large fiber

Let h'=h−2(d−1), margin degree m=d−1. Choose odd L≥3, smallest
odd integer with p^L≥4h. For large h, there are at least
(p^L/(2L)) monic irreducibles of degree L over F_p: among
all p^L elements of F_(p^L), the elements in proper subfields
number at most L p^(L/2), and irreducibles of degree L account
for L elements each. These polynomials all have nonzero constant
coefficients (L>1). No odd-degree irreducible of degree>1 is similar
to its reciprocal. In fact if the inverse of a root is its
p^j-conjugate, the root lies in the fixed field of p^(2j), so
L divides 2j. Since L is odd, L divides j; then the root equals
its inverse, putting it in the prime field. Thus the distinct
degree-L irreducibles fall in two-element reciprocal classes.

Select
(ell=floor((h'-1)/L)) such classes. For each choose one
representative (P_i(t)) monic and define its (not necessarily monic)
reciprocal (tilde  P_i(t)=t^L P_i(t^{-1})). Independently choose
one of (P_i,tilde  P_i) for each i, and multiply them to give
(Z(t)=prod_i R_i(t)). The resulting (2^ell) polynomials are
pairwise nonproportional by unique factorization, and degree ℓL<h'.
Set (s=θ^m Z(θ)). All s are nonzero and no two are proportional
over F_p: the polynomials (t^m Z(t)) have degree <h and evaluation
is a vector-space isomorphism in that range. The Laurent norm
(Z(t)Z(t^{-1})) is *identical* for every choice because the reciprocal
swap introduces factors t^L and t^(−L) which cancel exactly.
Therefore (s f(s)=θ^{h-1}Z(θ)Z(θ^{-1})) has the same nonzero
value D0 on every one of these directions.

When d=O(log h), (ell=Θ_p(h/log h)); fix c_p>0 so
(2^ell≥exp(c_p h/log h)) for large h. Representatives as above
are distinct up to sign. Enumerating all degree-L monic candidates
takes polynomial time in h for fixed p; degree L=O(log_p h),
and the resulting (2^ell) directions are certainly polynomial
in q. No hard number-theoretic computation or actual factoring
of an unknown norm is used: irreducibility of known candidate
polynomials is checked by standard finite-field arithmetic.

## B. Cover every type, not just most

Choose S with Bernoulli density
(ρ=exp(-c_p h/[2(k-1)log h])).
For a type t each of the (2^ell) disjoint punctured sets has
probability (ρ^{k-1}) of lying in S. Failure probability is
at most (exp(-exp(c_p h/(2log h)))), hence union bound over
all q types tends to zero. Markov gives simultaneously |S|≤2ρq
and no failed type, for all sufficiently large h. A dyadic
conditional-expectation variant is exactly as in the main
square-order argument (choose ρ rounded up by less than a factor
two to make the probability calculations rational). The disjoint
sets are verified by the algebraic same-fiber proof, and a
deterministic search always finds a correct schedule.

Take k to be the greatest power of p not exceeding
(c_p h/(10(log h)^2)). Then d=O(log h), (ρ≤h^{-5}),
and the cross-offset set is contained in the same fixed
({D0(lambda'-lambda)lambda':lambda,lambda'∈V,lambda≠lambda'})
of size at most k². The k+1 private product count and two-pair bank
pool analysis give (R≤q³(1+1/k+4k²ρ)). This yields the stated
bound, with no residual outputs or data-ring restrictions. The
mask is still exactly the affine-incidence operator, with the
q³ output flattening lower over fields.
