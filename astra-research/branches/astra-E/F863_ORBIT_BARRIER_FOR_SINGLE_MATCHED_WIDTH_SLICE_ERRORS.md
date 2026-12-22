# F863. Exact orbit-limit test for single matched-slice errors; application to the two-ghost tape

Private, not a rank lower for arbitrary width-eight border decompositions. This gives a complete orbit-limit test for a natural family of residual errors from F858. Over an algebraic closure, consider the matrix pencil

    M_L(X) = X⊗I_t + x22 E22⊗L

as a 4×2t×2t tensor, with L any width endomorphism. It can degenerate to full M_t under arbitrary simultaneous linear changes of all THREE legs if and only if L has one eigenvalue λ with λ≠−1. (If L=λI it is just a short basis rescaling.) For a nonzero rank-one L and t≥2, the criterion becomes trace(L)=0. Thus the rank-one residual with trace −1 in F858's best two-coefficient case is not reparable by ANY invertible tensor gauge plus limit, not just by the diagonal width gauge in our scout.

## 1. Necessity from factor limits and a pair-of-quadrics invariant

Write X with entries a,b,c,d and q=ad−bc. The determinant of the 2t×2t matrix pencil is

    det M_L(X) = det( q I_t + ad L )
                = product_{i=1}^t ( (1+λ_i) ad−bc ),

where λ_i are the generalized eigenvalues of L, including multiplicity. First prove on the dense open a≠0 by Schur with upper-left aI, then polynomially everywhere. If a sequence of gauge-transformed tensors tends to native M_t, the determinant projective polynomial tends to [q^t], since the limit has nonzero determinant polynomial. Long gauges only multiply the determinant by a scalar; the same short basis change acts on each of its quadrics. By properness of the product of projective quadratic spaces (after ramification if needed), take simultaneous limits of each transformed quadratic. Multiplication has no base points, so the limiting product is q^t; irreducibility of q forces each limit proportional to q. A factor with λ_i=−1 is reducible; its projective orbit closure cannot contain q because the product-of-two-linear-forms locus is closed. Thus all λ_i≠−1.

For any pair of remaining factors q_i,q_j, their nondegenerate polar forms give conjugate relative operator A_{ij}=Polar(q_i)^(-1)Polar(q_j) after a same short-coordinate change, up to scalar normalization of the two quadrics. This statement remains true in characteristic two because ad−bc has nondegenerate polar form there. Its eigenvalue multiset is two copies of 1 (the b,c block) and two copies of (1+λ_j)/(1+λ_i) (the a,d block). If both projective quadrics limit to [q], normalize to the same limit and the relative operator tends to identity. Each of the two nonzero original eigenvalues is then multiplied by one common Laurent scalar. That scalar must be a unit (determinant has limiting unit), and the ratio of these two eigenvalues cannot change. Therefore they must have originally been equal, so λ_i=λ_j. Equivalently compare the split characteristic polynomials over the DVR; this requires no division by 2, t, or a potentially zero trace. The same necessity applies to a fixed tensor subjected to arbitrary ε-dependent changes, not just fixed matrix similarity.

## 2. Sufficiency by short rescaling and a width filtration

If L=λ I+N where N nilpotent and λ≠−1, rescale d by (1+λ)^(-1) on the short leg. The only remaining error is d E22⊗N/(1+λ). Choose a width basis with N strictly triangular and a width diagonal one-parameter stabilizer shrinking all its nonzero arrows. This fixes the native tensor, makes the whole error vanish, and proves sufficiency. If a literal Laurent rank-r tape tends to this M_L, reparameterize sufficiently (or choose arbitrarily small fractional width weight differences) so original positive-error coefficients remain positive after the shrinking gauge. This gives convergence to native with the same r.

## 3. Application and bounded search scope

The F858 p101 seed 2,2,h=−3 fully cancels the crossed old/new outputs, and has exactly two constant errors both in the x22 E22 physical slot:

    − B_{7,2} C_{7,2}  and  − B_{7,2} C_{8,2}.

These are a rank-one width L of trace −1. Its determinant polynomial factors as q^7 (−bc), so no arbitrary change of 16×16 long bases and 4×4 short basis along an arc sends this LIMIT tensor to M8. This does not forbid recombining the tape's factors into another tensor (e.g. allow the extra residual E7,8 to cancel the trace) or other rank25 routes. The alternative trace-zero residue F860 seed4,2 has on x22 E22 two diagonal defects +1,-1 and one width off-diagonal; L there has distinct eigenvalues, so also cannot be repaired by orbit closure despite zero trace. This extra distinction is why checking just trace or error cardinality is not sufficient.

Local scripts F857–F862 are finite exact explorations over F101/F11, not exclusions outside their sampled charts, finite jet ranges and linked donor constructions. No rank25 certificate has been generated as of writing. Focus subsequent constructive work on a genuinely mixed correction that changes residual eigenvalue type, not on diagonal gauges of these two artifacts.
