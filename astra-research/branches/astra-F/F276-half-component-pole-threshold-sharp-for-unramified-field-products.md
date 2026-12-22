# F276 — Half-component pole threshold is sharp for nontrivial field products and their powers

**Theorem.** Fix d≥2, an odd prime p≥4d−2, a positive integer L, and s=2m<p. Choose units u_1,…,u_m in Z whose residues are distinct up to sign, put c_i=p^L u_i, and choose a monic integer g(x) of degree d irreducible mod p. Define
    P(w)=∏_i (w²−c_i²),   A_Z=Z[x]/P(g(x)).
Let T be the integer monomial-basis multiplication tensor of A_Z. This is a glue-order construction; it is **not** claimed 0/1 or full MM. For h≥1 put b_h=s^h d^(h−1). Over Q_p the tensor power has exact rank r_h=(2d−1)b_h. In the original Z_p lattice:

1. At all costs r_h+t with **t<b_h/2** the minimum worst coefficient denominator depth is exactly h(s−1)L.
2. At cost r_h+b_h/2 there exists a tape of depth at most [h(s−1)−1]L. Thus the first possible slack to improve the pole depth is **exactly half the number of CRT field components**, even when their degree d≥3 is nontrivial and for every power. It is not necessarily half the rank. This is a threshold for any improvement; no claim that the improved value is optimal at that threshold.

For h=1 the upper tapes use rational coefficients, and both statements also hold over Q. At h>1 the constructed splitting only promises Q_p coefficients; no assertion of a rational descent. The unramified field-degree-d example is distinct from the *ramified folded* family F270–F272, where analogous sharpness remains unproved.

## 1. Integral unramified-base glue model

Write R=Z_p and B=R[w]/P(w). The algebra completion A=R[x]/P(g(x)) is isomorphic to B[x]/(g(x)−w) with w=g(x). B is p-adically complete and local: modulo p the relation is w^s, so the unique maximal ideal is (p,w). Similarly A is complete and local, since modulo p its relation is g(x)^s with g irreducible. At x in A we have g(x)=w in the maximal ideal and g′(x) is a unit (irreducible g over the finite residue field is separable). Hensel's lemma gives α∈A with g(α)=0 and α≡x in the residue field. If E is the degree-d unramified extension of Q_p with integer ring O_E=R[a]/g(a), the map
    O_E⊗_R B → A,  a↦α, w↦g(x)
is an isomorphism: both sides are free rank d over B, and modulo the maximal ideal of B the map is the identity on the common residue field via α≡x. Thus the determinant of its transition matrix over B is a unit. In particular this is an **integral isomorphism** and does not change term denominator depths.

Since O_E/R is unramified Galois, O_E^⊗h is a product of d^(h−1) copies of O_E by integral CRT (the reduced roots are distinct). Therefore A^⊗h is the product of those branches each containing O_E⊗B^⊗h, via integral identifications. Over the fraction field B^⊗h splits into s^h scalar components. Thus there are b_h degree-d fields, each E. Their rank over Q_p is 2d−1 by standard interpolation + one-input nonsingularity, and F262 yields the exact total lower as well as the componentwise upper.

## 2. Lower below threshold and rank-optimal attainment

At each of the s roots ±c_i, the derivative of P has valuation exactly (s−1)L, since all differences have valuation exactly L. Within every unramified O_E branch, Lagrange interpolation in each of the h copies of B hence gives the exact single-field-support lattice cutoff a_γ=h(s−1)L. To see the reverse implication as well, the one-variable interpolation numerator is monic, so its tensor product has highest coefficient exactly the reciprocal product of the derivatives; all other coefficients are integral multiples of that one. No ramified different penalty comes from the O_E branches, whose CRT is integral. Degrees are measured in the original monomial bases, equivalent through the displayed R-linear isomorphism.

By F272, at most 2t fields may fail its good-slice property. If t<b_h/2 at least one good field survives. Normalize the field test β_i to valuation in [0,1); E is unramified, so that valuation is precisely zero. The literal pure-output pole at a good component therefore has depth ≥a_γ, with **no** rounding loss. This proves the claimed lower for every tape. For attainment already at exact rank r_h, CRT all B variables into singleton roots and use a 2d−1 term integral tape for each field: interpolate degree 2d−2 products at 2d−2 distinct finite representatives and ∞. The required Vandermonde differences are units by the assumption on p. Reinserting the field via CRT incurs at most h(s−1)L.

## 3. Upper right at threshold

In one B axis split into pairs q_i(w)=w²−c_i² rather than singleton roots. Its complementary polynomial for pair i is even, constant modulo q_i, and takes the value
    ∏_{j≠i}(c_i²−c_j²),
of valuation (s−2)L. As in F274 this is an actual scalar inverse, not division by a nonscalar element in a ramified quotient. Treat the other h−1 B axes by singleton CRT. Every resulting pair block is O_E⊗B_i with B_i=R[w]/q_i, integrally isomorphic to the monogenic R[x]/(g(x)²−c_i²) of degree 2d. The latter is the base change of the isomorphism in §1 along B→B_i. Apply integral Toom interpolation for a monic degree-2d polynomial (4d−2 distinct finite representatives and ∞), costing 4d−1 products per pair block. There are b_h/2 blocks, for total cost (4d−1)b_h/2=r_h+b_h/2. All projection and interpolation is integral except CRT reinsertion, whose pole cap is (h−1)(s−1)L+(s−2)L. This beats the depth lower from §2 by L.

For h=1 all involved polynomials and interpolation matrices are rational, so no Hensel root is needed in the implementation. Each of the degree-d factors g(x)±c_i is also irreducible over Q by its mod-p reduction, so the starting rational exact rank is (2d−1)s. The local lower applies to its rational tapes; the rational paired upper realises the stated threshold.

## Exact replay and context

python3 f276-replay/check_unramified_glue.py checks 788 basis products for four monogenic orders of degrees 8,12,16,18, with d=2,3,4, using exact rational polynomial arithmetic. It checks the complementary base-change constant, output depth, and independently lifts g(α)=0 by Newton over Z/p³ then checks the α^i w^j change-of-basis matrix modulo p is invertible. Example p=13,d=3,s=6,L=2 at h=1: all tapes through length 32 need depth 10; length 33 suffices for depth 8. This sharpness proof rests on the F272 good-slice lemma and known Hensel/unramified facts. No publication or claim about the user benchmark on full matrix multiplication.
