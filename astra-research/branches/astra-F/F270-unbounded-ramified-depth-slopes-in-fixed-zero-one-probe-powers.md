# F270 — Unbounded p-adic denominator slopes in optimal powers of explicit 0/1 matrix-product probes

**Theorem.** Fix any odd prime p. For k≥1 put n=p^k and d=(n−1)/2. Let T be the d×d×d integer tensor of the folded endpoint-loop path probes from F254, with matrices P_0(L_d),…,P_{d−1}(L_d) on an ordinary d×1 by 1×d product; all entries are 0 or 1. Let D_h be the smallest possible worst p-adic denominator depth among **all rational bilinear tapes with the exact minimum rational rank** that compute T^⊗h. The depth of an individual rank-one term is max(0, minus the least v_p of its coefficients in the original integer tensor bases), so within-term rescalings cannot change it.

Put e_i=(p−1)p^(i−1)/2 and b_i=(p^i−1)/2, i=1,…,k, b_0=0. Then
    R_Q(T^⊗h)=2d^h−Σ_i (b_i^h−b_{i−1}^h)/e_i,
    lim_{h→∞} D_h/h = k−1/e_k.

More precisely, with A_i(h)=hk−i+1/(p−1)−(h−1/2)/e_i, and B_i=v_p((2e_i−3)!) if e_i≥2 and B_i=0 if e_i=1,
    max(0,max_i ceil A_i(h)) ≤ D_h ≤ max(0,max_i ceil[A_i(h)+B_i]).
These bounds hold for each h≥1. The slope grows without bound with k even at a **single fixed prime p** such as 7. Both the probe tensor and its coefficients are fixed before h grows. This is not a claim for arbitrary near-optimal or nonminimal tapes, for coefficient depth of a sum of terms, for arithmetic circuits with divisions, or for full matrix multiplication. It extends F269's exact depth for p=7,k=1.

## 1. The order and its field components

Use the usual monic P_0=1,P_1=x,P_{j+1}=xP_j−P_{j−1}. The characteristic/minimal polynomial of L_d is f_d=P_d−P_{d−1} by tridiagonal expansion and the unit-triangular Krylov basis at the loop-free endpoint. As in F267, identifying the path action with Z[u]/f_d and using a monic top-coefficient Frobenius pairing identifies the physical probe tensor with multiplication in that order by **unimodular** changes in all three modes. Their tensor powers are still unimodular, so the coefficient depth of each constituent tensor term is preserved, in both directions. The original probes are literal 0/1 by the path fold.

For z≠0,±1 and x=z+z⁻¹, the P_j root formula simplifies to
    f_d(x)=z^(−d)(z^n+1)/(z+1).
Thus the roots are α=−(ζ+ζ⁻¹) for the nontrivial p^k-th roots of unity ζ, taken once per inverse pair. For each i choose the subset with ζ of exact order p^i. Its field E_i is the real cyclotomic subfield of degree e_i over Q; the E_i are Galois and nested. At p they are single totally ramified local fields of the same degrees, still nested. This follows, for example, from the usual Eisenstein presentation of p-power cyclotomic extensions (shift Φ_(p^i) by 1), then take the fixed field of inversion. The element α+2=(1−ζ)(1−ζ⁻¹) has v_p=1/e_i, so it is a uniformizer in that fixed field. It also gives an integral power basis: the valuations of \(\sum_{j<e_i} c_j(\alpha+2)^j\), with c_j in Q_p, are the minimum of the distinct-mod-1 values v_p(c_j)+j/e_i, so the sum is integral iff every c_j is integral. Hence Z_p[α] is the full local maximal order O_i, including the trivial degree-one case.

In the h-th tensor power algebra, a word of levels (i_1,…,i_h) contributes components of field E_m for m=max_j i_j, with total dimension ∏_j e_{i_j}; multiplicity is that dimension divided by e_m. Indeed over the common Galois splitting field the word corresponds to ordered tuples of conjugates. The stabilizer of the tuple is the intersection of the stabilizers of its entries, which fixes the compositum E_m. This analysis gives the same component count over Q_p because each E_i remains a field there. Summing dimensions with maximum i gives b_i^h−b_{i−1}^h. Each component admits exact length 2e_i−1 by polynomial interpolation over the infinite fraction field. The elementary extraction lower of F262 gives the matching total. The strong equality argument F269 applies over Q_p to every rational tape of this exact length: each constituent is necessarily supported in a *single* localized CRT field, in all three modes. This is the reason no assumption of a CRT architecture is needed here.

## 2. Component lattice computed by perfect duality

Work over Z_p with A=Z_p[u]/f_d, L=A^⊗h. For any monic polynomial f of degree d, the coefficient of degree d−1 on the quotient gives a unimodular bilinear pairing \(\lambda(x y)\): its matrix on the monomial basis is anti-triangular with units on the first anti-diagonal. For separable f over the fraction field, ordinary Lagrange interpolation gives
    λ(x)=Σ_{α root} x(α)/f′(α).
Tensor h such pairings and group the sum over ordered tuples of roots by Galois orbit. The single-factor functional at a component γ with coordinate tuple (α_1,…,α_h) is therefore
    Tr_(E_m/Q_p)[c / ∏_j f′_d(α_j)].
Here c is the value of the element in that component. L is self-dual for this total functional by the perfect pairing. Furthermore projection L→O_m is **onto**: a variable at maximum level already projects to an integral generator of O_m, and all other coordinates are integral in O_m. Consequently the vector supported in this single component with value c belongs to L iff
    Tr[(c/∏_j f′_d(α_j)) · O_m]⊆Z_p.
Apply the one-variable pairing again to the monic minimal polynomial q_m of a local generator α of E_m. Its power basis is O_m, so the trace-dual lattice is exactly (q_m′(α))^(−1)O_m. The resulting membership condition is
    v_p(c) ≥ a_γ := Σ_j v_p(f′_d(α_j)) − v_p(q_m′(α)),
an exact equality of lattices, not an estimate of denominators from a chosen CRT formula.

## 3. Valuations on every level, including the reducible order

Differentiate the root expression f_d(z+z^−1)=z^(−d)(z^n+1)/(z+1) at a root. Since (z+z⁻¹)'=(z−1)(z+1)/z², one gets, up to a unit power of z,
    f′_d(α)= n · (unit) / [(z−1)(z+1)^2].
At z=−ζ, p odd implies z−1 is a unit and v_p(z+1)=1/(2e_i). Therefore v_p(f′_d(α_i))=k−1/e_i. For the degree-e_i factor q_i, write it as the quotient of total path polynomials for p^i and p^(i−1) (use constant 1 at i=1 for the latter). At a primitive level-i root the denominator polynomial value has valuation 1/(p−1)−1/(2e_i): its numerator is proportional to 1−ζ^(p^(i−1)), its denominator to 1−ζ. Thus
    v_p(q_i′(α_i)) = i − 1/(p−1) − 1/(2e_i).
For i=1 the subtracted valuation is zero, so the formula still applies. These computations keep the different of the component **distinct** from the derivative of the full reducible order polynomial.

For a fixed maximum m, a_γ is largest when all h levels equal m, since e_i increases with i. Substituting that word gives exactly A_m(h) in the theorem. There is at least one such component for every m. For each fixed k the top-level slope k−1/e_k strictly exceeds the others if k>1, hence eventually the top level gives the maximum; p=3,k=1 is the harmless zero-slope scalar edge case.

## 4. Every optimal tape meets the lower; an optimal tape attains it up to a bounded constant

For any separated term, normalize both component input forms to have minimum valuation zero on O_m and absorb the removed powers of p in the component output c. Their pullbacks stay primitive on L by surjectivity of projection. The valuation of the output vector in L is exactly floor(v_p(c)−a_γ), by applying the component membership criterion to all p^jL. Thus the original rank-one term's valuation is exactly this integer. In each component, evaluation at its two units must output 1; therefore for at least one term v_p(c ℓ(1)m(1))≤0, which implies v_p(c)≤0. Hence some term has depth at least ceil a_γ. Because §1 forces this separated structure for **every** optimal tape, this is a universal lower on optimal denominator depth.

For the upper, in each field use polynomial evaluation at 0,1,…,2e_i−3 and ∞ (one scalar call if e_i=1), with the monic polynomial basis for its integral generator. All input forms are integral. The leading product coefficient comes from ∞; subtract its contribution at the other nodes, then interpolate degree at most 2e_i−3. Every denominator divides (2e_i−3)! (its finite-node denominator is a signed a!·(2e_i−3−a)!). Reduction by a monic integral polynomial imposes no extra pole. Thus normalized output scalars have v_p(c)≥−B_i; normalization of an input form that was not primitive only improves this. These are rational evaluation filters. Combining each field's minimal tape with the rational CRT gives the upper formula and the exact minimal length asserted. This uses no cancellation of bad terms to reach the lower.

## Replay / scope

python3 f270-replay/check_folded_ramification.py independently reconstructs endpoint determinants, factors by exact polynomial division, checks shifted Eisenstein structure and both kinds of derivative valuation for 12 levels, verifies 33 explicit trace/top-coefficient identities, and computes 24 profile maxima by direct enumeration of level words. Example p=7,k=3 gives d=171, e_k=147 and optimal slope 440/147; taking k larger at the same prime gives arbitrarily large slopes. Established ingredients are monic trace duality, cyclotomic ramification, interpolation and strong CRT separation (an elementary proof and primary Bshouty citations in F269). No world-priority claim or external dissemination.
