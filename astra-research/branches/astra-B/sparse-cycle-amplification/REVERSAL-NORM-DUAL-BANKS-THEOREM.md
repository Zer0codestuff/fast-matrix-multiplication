# Separate extension: coefficient-reversal norm compression for every degree

This note is separate from the Hermitian square-order theorem and changes
neither its replay nor its comparator. Fix a prime p. As h→∞ and q=p^h,
the same width-two affine-incidence mask has ordinary exact signed-ternary
algorithms with

    (3/2) q³ + O_p(q³ / sqrt(h))

ordered products over any associative unital data ring. For square q
the stronger explicit Hermitian overhead O(q^(5/2)) remains preferable.

## 1. Quotient matching for any coordinate bijection

Let f:F_q→F_q be an arbitrary bijection from line slopes to point
abscissae. Declare (slope c, abscissa f(c)) central, one physical
incidence per line. Order the slope labels, and for each a<c and b,
take x=f(c), w=f(a) and the path at

    L=(a,b),        Q=(x, ax+b),
    C=(c, b+(a−c)x),
    P=(w, b+(a−c)x+c w).

Use the three private products and two shared banks of the exact
ordered tape in PRODUCT-IDENTITY-APPENDIX.md. Noncentral outer quotient
positions (a,f(c)) and (c,f(a)) occur once across all unordered slope
pairs; physical intercepts lift by translation or identity. Central
outputs are returned once from their shared two products. It is not
even necessary that P be nonincident with L for the algebraic
identity, but for the additive bijections below,
(P_y-(aw+b)=-(a-c)f(a-c)) is automatically nonzero.

For a fixed leaf L the remote abscissa is f(a), and the remote
ordinate minus b equals a f(c)+c f(a)−c f(c).
For additive f this is a f(a)−(a−c)f(a−c). Consequently all terminal
products require at most (2q²cdot|V_f|) gates, for
(V_f={z f(z):z∈F_q}). The central and private gate count jointly
is (3q³+q²)/2. No limit occurs in any data identity.

## 2. Additive reversal and the Laurent norm

Represent F_q as F_p[θ] via an irreducible degree-h polynomial, with
θ nonzero. For z represented by Z(t) of degree at most h−1, set
(f(z)=θ^{h-1} Z(θ^{-1})). This merely reverses the pad-to-h coefficient
vector, so f is additive and bijective, irrespective of how products
reduce in the field. The symmetric Laurent polynomial
(Z(t)Z(t^{-1})) is uniquely (Q_Z(s)), (s=t+t^{-1}), degree at most
h−1: the generators (t^k+t^{-k}) satisfy the standard Chebyshev
recurrence in s, and the leading Laurent powers certify uniqueness.
Then (z f(z)=θ^{h-1}Q_Z(θ+θ^{-1})); thus the size of V_f is at most
the number of possible polynomial norms (Q_Z), without any
injectivity assumption on the evaluation.

Let an inert monic prime P(s) be one for which
(t^{d}P(t+t^{-1})) is irreducible of degree 2d in F_p[t], d=deg P.
That irreducible is self-reciprocal. Its Laurent valuations in
Z(t) and Z(t^{-1}) are equal, and the valuation in (Q_Z(s)) at
P equals its Laurent valuation (substituted coprime factors are
coprime by Bézout). Every inert exponent in Q_Z is therefore even.

## 3. Uniform elementary norm count

Let A_n count monic degree-n polynomials in F_p[s] with all inert
prime exponents even. Work with the rational degree-two map (s=t+t^{-1}).
Over a root (alpha) of P in F_(p^d), solve
(t²-alpha t+1=0):
two distinct roots there give two distinct degree-d primes above P;
irreducible gives the inert single prime of degree 2d; a double root
gives one ramified prime of degree d. To see the split degrees, t
determines (alpha); hence neither root is in a proper subfield.
Their Frobenius orbits are different: if roots over one fixed alpha
were conjugate, it would be by a Frobenius power divisible by d, fixing
the roots already in F_(p^d). Ramified primes are s=±2 in odd
characteristic and s=0 in characteristic 2. Every monic prime of
F_p[t] other than t is accounted for once in this way (take any
nonzero root and compute s).

For formal u, write Z_sub(u)=(1−u)/(1−pu), the monic polynomial
counting product of F_p[t] with constant term nonzero. The Euler
products for A(u)=sum A_n u^n and Z_sub(u) give

    A(u)^2 / Z_sub(u)
      = product_(P inert) (1−u^(2deg P))^(−1)
        product_(P ramified) (1−u^deg P)^(−1).

Thus (A(u)=(1−pu)^{-1/2} H(u)), where

    H(u) = (1−u)^(-1/2) ∏_(P inert) (1−u^(2deg P))^(-1/2)  (p odd)
           ∏_(P inert) (1−u^(2deg P))^(-1/2)                 (p=2).

The coefficients H_j are nonnegative. The products converge at every
positive τ<p^(−1/2), since there are at most p^d degree-d primes;
choose τ strictly between 1/p and 1/sqrt(p). The coefficient
(b_k=[u^k](1−pu)^{-1/2}) is
(p^k binom{2k}{k}/4^k=O(p^k/sqrt{k+1})).
In (sum_{jle n}H_j b_{n-j}), for j≤n/2 bound by
(O(p^n H(1/p)/sqrt{n+1})), and use
(O(p^n(pτ)^{-n/2} H(τ))) on the tail. Hence
(A_n=O_p(p^n/sqrt{n+1})). Allow all (p−1) leading coefficients,
zero and degrees<h; geometric summation yields
(|V_f|=O_p(p^h/sqrt h)). The conclusion follows from §1; constants
depend on the fixed p only. No use of time-varying ε or uniformity
in growing p is made.

This proof is the elementary quadratic-extension Euler-product
argument for this particular rational norm map. Related prior art:
Bary–Soroker, Smilansky and Wolf, function-field Landau theorem
https://doi.org/10.1016/j.ffa.2016.01.012; their standard A²+TB²
norm is not asserted to be this exact norm map. The novel use scoped
here is an additive coordinate bijection whose small pointwise
product image pays for terminal corrections on exactly the original
output operator. The square-order theorem remains stronger whenever
it applies, as it gets a subfield-size product image.
