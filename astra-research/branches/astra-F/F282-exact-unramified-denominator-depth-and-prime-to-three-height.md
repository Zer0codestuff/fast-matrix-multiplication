# F282 — Exact unramified pole cap, and Θ(e log e) prime-to-3 denominator height in one term

**Local theorem.** Let E/Q_q be unramified of degree e≥2, with integer ring O, and let m=2e−1. Use any Z_q basis of O on the three legs of its multiplication tensor (dual on the inputs). Among all exact m-term Q_q bilinear tapes, the smallest possible worst intrinsic q-denominator depth is exactly
```
B_min(q,e) = Σ_{j≥1} [ ceil(m/((q+1)q^(j−1))) − 1 ].
```
The finite sum stops when the bracket becomes zero. The statement includes arbitrary scaling of each constituent's three factors and all allowed field isotopies. It is not a classification of nonminimal tapes, and border-rank degenerations are not in scope.

**Rational consequence.** For the p=3 folded 0/1 probes of F280 and e=3^(k−1), write den_{≠3}(t) for the part prime to 3 of the lcm of a rational term's coefficient denominators. Uniformly for every power h≥1, the minimum over rank-optimal rational tapes of their largest log den_{≠3}(t) lies between
```
(4/3−o(1)) e log e      and      (2+o(1)) e log e
```
as k grows. This improves the *full prime-to-3 denominators* metric to Θ(e log e); F280's radical remains Θ(e), a distinct metric. This is a lower on one actual term. It also applies packetwise to every top efficient singleton of a near-optimal rational tape, but not to the multipack field product from F280's wider-slack result. No claim for full ordinary matrix multiplication.

## 1. The interpolation normal form, with its precise equivalences

Use [Winograd, *On multiplication in algebraic extension fields*, TCS 8 (1979), 359–377](https://doi.org/10.1016/0304-3975(79)90017-3), §§1–3, Theorem 1 and the explicit interpolation in its proof (eqs. (46)–(47)). It applies to bilinear split-input algorithms, which is exactly our tape model, over the ground field here Q_q. Every minimal field tape is a reordering of the exact constituent tensors of **one** degree-(e−1) polynomial-evaluation scheme, for some field generator w and m pairwise distinct rational projective nodes (rational over the ground field), modulo the following: rescale factors within each term with product one; and use the simultaneous field isotopy x→a x, y→b y, out→(ab)^−1 out, where a,b are any nonzero elements of E. The source defines equivalence by these transformations in §2 and uses a basis of powers of its chosen w in §3, not an arbitrary lattice change claimed to be integral. Its type 2 interpolation is ordinary projective evaluation with a node at infinity. Conversely the projective interpolation scheme below directly computes multiplication. No field-isotopy descent or preservation of denominators under arbitrary power-basis changes is assumed.

Replacing w by any affine transform t=(w−u)/c with u,c∈Q_q and c≠0 does **not** change the actual term tensors when the nodes are correspondingly affinely reparameterized (a degree-(e−1) polynomial representing ax in w becomes X(u+cZ) in t). Equivalently use homogeneous polynomials and the exact covariance of the interpolation identity; separate nonzero rescalings of a node's homogeneous representatives cancel between its input evaluation factors and output filter.

Since E is unramified, valuations v_q(E*) are the integers and Q_q is closed in E. For any w∉Q_q the integer values of v_q(w−u), u∈Q_q, are bounded above: if not, approximants converge to w in the complete closed base field. Choose a maximizing u and put c=q^v, v=v_q(w−u). Then t=(w−u)/q^v is integral with `bar(t)∉F_q`: if its residue were a base value, lift that residue and subtract q^v times the lift from w−u to increase v. This normalization works even if bar(t) has a proper nontrivial residue degree smaller than e; no claim that its power basis is integral as a lattice basis.

## 2. Each slot pays for its full projective collision count

Normalize projective nodes P_i=(A_i:B_i) with A_i,B_i∈Z_q primitive, and pairwise distinct lines over Q_q. At the normalized generator t the full interpolation output for term i has scalar value
```
C_i(t) = ∏_{j≠i}(B_j t−A_j) / ∏_{j≠i}(B_j A_i−A_j B_i).
```
The numerator and denominator here come from homogeneous interpolation for degree 2e−2; this includes infinity. With isotopy, the actual slot maps
```
(x,y) ↦ (ab)^−1 · X_hom(A_i,B_i) · Y_hom(A_i,B_i) · C_i(t),
```
where X, Y are the coordinate polynomials of ax, by in the basis of powers of t, and each is homogenized in degree e−1. Because t mod q is not a base scalar, every numerator factor B_j t−A_j is a unit (B_j is either unit or A_j is unit). For each i, choose a monomial t^ell, ell=0 if B_i is a unit or ell=e−1 if A_i is a unit. The input pair x=q^(v_q(a)) a^−1 t^ell, y=q^(v_q(b)) b^−1 t^ell lies in O. In the actual i-th contraction the prefactor q^(v_q(a)+v_q(b))/(ab) is a unit and the two homogeneous monomial evaluations are units. Thus the output valuation is exactly `−Σ_{j≠i}v_q(det(P_i,P_j))`. Every tensor of depth B has outputs of valuation ≥−B at both integral inputs, so its slot depth is at least this collision sum. This tests each slot individually; no assumption about cancellation across the tape, and no use of nonintegral inputs.

If instead one constructs a tape with t a lift of a residue generator, then O has power basis 1,t,…,t^(e−1) (their reductions form a basis, so the change determinant is a unit). Take a=b=1. The input forms in this basis are primitive and integral on O by their homogeneous coefficients, and C_i(t) has exactly the displayed negative valuation. So the collision sum is exactly the intrinsic depth for the constructed slot.

## 3. Balance the projective residue tree

For primitive pairs, v_q(det(P_i,P_j)) counts the positive precision levels at which their projective reductions agree. To see the congruence criterion, in either unit chart of a pair the other has the same chart unit whenever the determinant vanishes mod q, and after normalizing that chart coordinate to one the determinant is the difference of the other coordinates, times a unit. There are L_j=(q+1)q^(j−1) cells at precision j: q+1 at the first, then q children for each bit of q-adic precision. For a node i in cells with occupancies n_j(i), its collision sum is Σ_j[n_j(i)−1]. Follow a most occupied cell at every step starting with m nodes. At level j its size is at least ceil(m/L_j), by successive ceilings under the respective branching numbers. Continue only through the levels with L_j<m, since the asserted lower bound has no further positive summands, then pick any surviving node. This yields B_min as asserted. Conversely assign m nodes to first-level cells as equally as possible and distribute each cell's load among its children as equally as possible. Along any path occupancy is at most ceil(m/L_j) by the same iterative ceilings. A finite tree depth with L_j≥m suffices for distinct leaves; each assigned residue projective leaf lifts to a point of P¹(Q_q). Combine these points with the upper version of §2. For example q=2,e=9 gives local depth 8, not merely a guarantee of some individual factor 2.

## 4. Accumulating costs at many primes in one rational term

Fix one top singleton CRT field packet from F279 (all top fields at rank optimum). For each inert prime q<e from F280 its localized lattice is O of an unramified degree-e field. Its m slot tensors are the same actual rational tensors for all primes; Winograd's presentation and the normalized nodes may vary with q, which does not affect the per-prime denominator incidences. At first precision, with counts n_1,…,n_(q+1), the sum of depths over the slots is at least
```
Σ n_j(n_j−1) ≥ m²/(q+1)−m
```
by convexity; ignoring all deeper collisions only weakens the lower bound. Multiply by log q and sum over palette primes q<e. A single slot has prime-to-3 log denominator at least the average,
```
m · Σ_{q palette, q<e} log q/(q+1) − Θ_inert(e).
```
Use F280's exact inert criterion and fixed-modulus PNT; partial summation yields the first sum (2/3+o(1))log e. With m=2e−1 and Θ_inert(e)=O(e) this gives the lower. The same packet by packet bound holds whenever that singleton is present, without requiring the same nodes at different primes or q-adic approximations to align.

For the upper, use the rational F270 tape of exact length r_opt, using degree e_i≤e and finite nodes 0,…,2e_i−3 plus infinity componentwise. The local polynomial interpolation denominators divide (2e_i−3)! and the CRT in/out coefficients are integral at all q≠3 (F280). With scalar components covered separately, the prime-to-3 denominator of each actual term thus divides the prime-to-3 part of (2e−3)!, independent of h. The factorial log is (2+o(1))e log e. No upper independent of h is implied for the 3-adic factor (see F270).

## Verification and novelty qualifications

`python3 f282-replay/check_projective_depth.py` tests balanced trees and direct q-valuations of every pair, exact homogeneous interpolation and the asserted slot valuations on degree-e examples, including a non-unit input isotope and a generator made artificially nonintegral by an affine transformation. Winograd already remarks that short polynomial interpolation can use large coefficients. The new claim here is the explicit finite unramified pole-depth optimum via his normal form, and its quantitative prime-to-3 log denominator consequence for the fixed folded orders, not the normal form or the qualitative observation. No global priority or public disclosure.
