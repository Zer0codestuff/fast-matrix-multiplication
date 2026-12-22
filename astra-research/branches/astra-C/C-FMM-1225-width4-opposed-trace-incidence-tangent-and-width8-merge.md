# C1225. Incidence tangent obstructions and a clustered polar merge criterion

Local checkpoint. No exact border-11 conclusion for the mask and no unmasked width-eight upper 25.

## 1. More than the reductive Borel

In C1214 the removed B ray is supported in W_- = span(widths 1,2), while the removed C ray belongs to the dual of W_+ = span(widths 3,4), identified with the annihilator of W_-. Consequently every width unipotent shear W_+→W_- fixes both removed rays and acts on the quotient tensor. On a B vector it substitutes a width-3/4 coordinate by a width-1/2 coordinate; on C it uses the negative transpose. The two simultaneous changes have no quadratic term on the native diagonal-width sum. The two independent short Borels plus these normalized shears form a connected solvable group; include the diagonal width/physical characters as in C1208. Reorder the indices so elementary shear weights decrease in the envelope recursion. At rank10 that reduces candidate pair envelopes to 5×5×25 with 14 mixed tuples (C1218). The earlier reductive scan was a valid relaxation, not the full stabilizer.

All surviving generated pair envelopes in those 14 tuples have dimension 10, hence are exact. The two free-triple tuple families have degree-(1,2) or (2,1) BC upper Hilbert dimension 9 (!), which excludes their continuous freedoms without a λ-specialization (C1212/C1219 routines, full-Borel BC indices 15/21). Four tuples are excluded this way overall.

## 2. Tangent dimensions to unfrozen incidence

Let X = P³×P⁶×P⁶. For ten general points, in each selected multidegree d form the evaluation dual span E_d. For every coordinate contraction by any monomial that lowers d to c, require it send E_d into E_c. This is a closed incidence of Grassmannians and does not freeze T or impose the Borel in the tangent directions. The configuration image in this incidence has dimension 150: the triple span generically recovers the unordered points. To see the latter, choose ten coordinate triples (A,B,C) with pairwise Hamming distance at least 2, for example choose different ordered pairs of B,C indices and assign A cyclically when B or C repeats. More explicitly take (A_i,B_i,C_i) for i=0..6 with A_i=A_(i mod 4), and three triples (A_2,B_0,C_1), (A_3,B_1,C_2), (A_0,B_2,C_3). No two selected triples share two coordinates. Their coordinate span meets the Segre exactly at the selected coordinate points (Segre supports are Cartesian) and transversely within the tangent of the Segre (tangent directions change at most one position), so the intersection is a reduced finite scheme of length10. The dimension statement follows from upper semicontinuity of projective fibre dimension; for generic recoverability, finite rather than uniqueness is sufficient.

If a tuple of limiting E_d belongs to the closure of this image, every ambient incidence tangent considered at that tuple has dimension at least 150. To compute it, choose RREF pivot coordinates for E_d, write the tangent as Hom(E_d,V_d/E_d), and linearize one containment for each coordinate contraction p:
\[
  \pi_c\big(p\,\xi_d(e)\big) - \xi_c(p e) = 0.
\]
Use the literal quotient projection π_c, valid since base points obey p(E_d)⊂E_c. Each coefficient condition is homogeneous under the torus. C1220 checks only pair→triple containment (no dimensional exclusion); C1222 adds every uniquely forced higher-degree space determined by exact prolongation or exact footprint. The two tuples (1,4,24) and (4,2,16), full Borel index ordering, have upper tangent dimension **149** at degree three. Reduction mod1009 provides a lower bound on each rational Jacobian rank, which is the needed direction. They were not excluded by the preceding pure/pair/triple Hilbert test at depth three. Other tuple tangents are ≥150 or their multidegree probes were too weak. In particular (1,2,23) gives precisely threshold 150; this is neither a smoothability proof nor an exclusion. The generic A-linear contraction there from E_(2,1,1) to E_(1,1,1) has rank 9 and its image omits T, while the next contraction is invertible. Do *not* invoke saturation at degree one from the later stabilization.

## 3. Clustered three-factor centering and width-eight scout

Think of any two products in each half as a_i b_i v_i and a_i u_i c_i with matching short a_i, i=1,2. Suppose a_i,b_i,c_i are integral primitive vectors over a Laurent DVR after explicit scalings, carrying projective separations d_A,d_B,d_C across each pair (wedge valuation of normalized lifts). With equal anchor weight and sum of the two anchor scalars a unit, let ω_i denote the normalized scalar weights summing to one. In
\[
  \sum_i \omega_i a_i b_i c_i -
    (\sum_i\omega_i a_i)(\sum_i\omega_i b_i)(\sum_i\omega_i c_i)
\]
the constant and all linear perturbations cancel. An integral normalization of same-head factors shows that the remainder has valuation at least D=min(d_A+d_B,d_A+d_C,d_B+d_C); for unequal anchor weights 0,h with h>0, the entire error gains h. Therefore the linked replacement
\[
 \varepsilon^{-L}\left[
 \sum_i a_i(b_i+\varepsilon^L u_i)(c_i+\varepsilon^L v_i)
 -\operatorname{Center}(a_i b_i c_i)
 \right]
\]
uses three in place of four, provided the two original halves actually supply the four matched products. Its other error is +ε^L Σa_i u_i v_i. No assumption that this second sum cancels may be made. This shows how to reuse the C1214 mechanism with moving rather than exactly shared anchors.

A sufficient open-margin inequality after scalar alignment is D > P_i(left)+P_i(right) for at least one aligned product i (give that product the larger anchor valuation, sufficiently far apart; then choose L, possibly after ramification). In the symmetric equal-copy case this means D > 2 min(P_1,P_2). Applying this to pairs of the literal integral Alekseev–Smirnov width4 rank13 approximation (primary [Theorem 1](https://www.mathnet.ru/eng/spm47), tape pin F748), C1223 sampled 161,051 diagonal gauge valuations in five free coordinates. Exactly 14,256 preserve positive approximation error for the whole *single* tape. None provide positive simple-merge margin even if exact common-short alignment is waived. Best margin −1, pairs (7,9), (10,13). This is only a bounded scout / sufficient-template test; interaction of errors from two pairs, special cancellation of the cross sum, nonmonomial gauges and independent orders are untested by it.

For C1214 itself no first-order regular GL gauge kills its two-coordinate residual: at any fixed crossed width pair using uncut B and C blocks, the 2×2 diagonal-in-physical-indices coefficients of a first-order shear have additive form d_k+e_i, so alternating rectangle sum zero. The literal C1214 error has one supported diagonal entry per crossed width pair, alternating sum ±1. The native short-leg tangent adds nothing between opposite width blocks. Exact char0 Lie tangent rank 101, adding the literal error gives rank 102. This is specific to correcting the C1214 tape by regular basis change, not to all rank11 tapes.

## Local reproductions

- C1218 full Borel; C1219 exact pure/pair/triple degree-three forced incidence.
- C1220/C1222 tangent systems, modular but one-way char0 certified ranks, output C-FMM-1222-WIDTH4-UNFROZEN-HIGHER-INCIDENCE-TANGENT.json.
- C1221 bounded single-product monomial encoding: minimum found sparse coefficient extraction count 12 (not a general lower). C1223 valuation scout above; C1224 deeper weight-split prolongation in progress.
