# F274 — The half-slack threshold is sharp in split glue orders

**Theorem.** Fix an odd prime p and an integer m≥1 with 2m<p. Let s=2m and choose p-adic units u_1,…,u_m among the integers, distinct modulo p up to sign. For any L≥1 put c_i=p^L u_i and
    f(x)=∏_{i=1}^m (x²−c_i²),   A_Z=Z[x]/f.
Use the literal integer monomial-basis multiplication tensor T of A_Z. It is an explicit monic-order example; it is **not** claimed to have all coefficients 0/1 or to be ordinary full MM. Then at its h-th tensor power:

- Rational rank is N=s^h.
- Every rational tape of length N+t with t<N/2 has worst term depth **at least** h(s−1)L at p, and this value is already attainable with length N.
- At length 3N/2 there is a rational tape of worst depth exactly [h(s−1)−1]L. Thus the **first** possible rank slack at which one can improve the optimal-depth value at all is exactly N/2, in this family, for every h≥1. No optimality claim for the new depth value at that threshold.

This shows the fraction-1/2 threshold in F272 cannot be uniformly increased merely by sharpening its counting, even when the number of CRT components grows exponentially and the pole heights are large.

## Lower bound and attained depth at rank minimum

Over Q all roots ±c_i are distinct and split. Their pairwise differences have v_p exactly L by hypothesis. All simple fields in T^⊗h are scalar of degree 1, so rational rank is exactly N by flattening and the split diagonal. For each of its components γ the monic top-trace dual argument of F270 gives lattice cutoff a_γ=h(s−1)L exactly: f′ at every root is a product of s−1 differences, and the component trace pairing of Q_p has no different. This also follows directly by the product of h one-variable Lagrange basis polynomials, whose leading coefficient carries that valuation. Since e_γ=1 there is no rounding loss in the F272 good-slice bound (also F273): the normalized β_i can have valuation zero and the depth lower is floor(a_γ)=a_γ. With t<N/2 there is at least one good component. Conversely all N separated terms can be implemented with integral input evaluations on the original order at powers, and CRT output interpolation of worst depth exactly a_γ, so this is the optimum until the threshold.

## Upper construction at the exact threshold

In one factor CRT by the m quadratic polynomials q_i=x²−c_i², rather than by individual linear factors. Let H_i=f/q_i. It is an even polynomial in x and is constant modulo q_i, with value
    H_i(c_i)=∏_{j≠i}(c_i²−c_j²),
whose valuation is 2L(m−1)=(s−2)L. Hence the pair idempotent H_i/H_i(c_i) introduces depth only (s−2)L, and reduction of an input to residues modulo q_i is integral. Within the rank-two algebra Z[x]/q_i, use three **integral** products:
    p0=a0 b0, p1=a1 b1, p2=(a0+a1)(b0+b1);
    output=(p0+c_i² p1)+x(p2−p0−p1).
Reinsert via H_i/H_i(c_i). The coefficient of x^{s−1} in the p2 output filter equals 1/H_i(c_i), so this tape has exactly the asserted depth rather than just at most. It has 3m terms. Use this pair tactic on one of h factors, and the optimal singleton interpolation on the other h−1 factors. Depths add under tensor product because minimum valuations do, and slot counts multiply. This gives exactly 3N/2 slots with depth [h(s−1)−1]L. Pairing any j axes separately gives another explicit family of depths [h(s−1)−j]L at costs (3/2)^j N; this is only an upper schedule.

If the quadratic complements are not even, their inverse modulo a pair can introduce an extra L via its difference quotient and erase the whole gain. The symmetric ± construction avoids that failure literally, not by an average denominator estimate. This example verifies sharpness of the number-of-bad-components budget as a generic threshold; it does not assert that F272's half-component threshold is sharp for the ramified cubic F267/F272 family with genuinely higher-degree fields.

## Replay

python3 f274-replay/check_paired_split_glue.py checks 220 complete basis products in five p,m,L examples with full rational polynomial arithmetic; it inspects all output coefficients for equality of the claimed p-depth. Example p=11,s=10,L=6: rank 10 tapes through length 14 need depth 54, and an exact length 15 paired tape has depth 48. No external publication.
