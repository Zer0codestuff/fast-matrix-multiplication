# F272 — Pole robustness and aggregate denominator budget with linear rank slack

**Theorem.** For the fixed folded 0/1 probe tensor of F270, write d=(p^k−1)/2, e=e_k=(p−1)p^(k−1)/2, N_h=d^h. For any rational tape for T^⊗h with at most exact minimum plus t products:
- At least max(0,e^(h−1)−2t) *distinct* terms have p-adic denominator depth at least max(0,ceil A_k(h)−1), with A_k as in F270.
- Thus t_h<e^(h−1)/2 for all sufficiently large h preserves the exact optimal slope k−1/e for the minimum achievable worst depth. In particular for the d=3, p=7 0/1 seed the slope 2/3 survives **any t_h<N_h/6**, not merely the previous N_h/21 condition.
- For any fixed η<1/(2e), if t_h≤ηN_h, the minimum worst depth has liminf slope ≥k−k/d. In fact for **every** such sequence of tapes,
      liminf_h Σ_slots depth_p(slot)/(N_h h) ≥ (1/e−2η)·(k−k/d).
  The sum counts the denominator depths of literal rank-one terms separately, with the original tensor bases, invariant under individual rescalings. It is not a running-time bound or a bound on lengths of compressed program descriptions.

These are comparisons against the exact rational probe rank, not ordinary full MM, asymptotic rank, or the user's external benchmark. A positive fixed fraction of extra operations is permitted for each fixed seed.

## 1. Sharp accounting of field rays

Use the F271 notation: A=∏ E_i (field degrees d_i), choose a basis of N first factors, dual vectors x_j. For the r−N remaining slots, let U span their second forms and V span their outputs. The two quotients A*/U and A/V have dimensions ≥s−t, where s is the number of CRT fields. Every component has either zero image or a single ray on each quotient: in the target x_j-slice the matrix in either quotient has rank ≤1 and its rank there is exactly the dimension of the images of all fields in support of x_j. In particular all surviving nonzero quotient rays of such a support coincide on each side.

Choose one representative vector w_i of each nonzero field image on the first quotient and zero for vanished fields. The map K^s→A*/U sending coordinate i to w_i is surjective, so its kernel has dimension ≤t. Do analogously for output quotient. Thus the usual C890 charge with *field indices*, not basis vectors inside fields, applies to two subspaces of K^s of total dimension ≤2t:

1. Each vanishing field (loop) on a side costs one unit coordinate in that side's auxiliary kernel. A double loop is charged twice.
2. On indices regular on both sides, a joint parallel class of size m≥2 costs m−1 two-unit relations on each side (pick a pivot), paying for all m potentially bad regular indices.
3. A singleton joint regular index is bad if it shares a surviving ray with a one-sided loop in the other quotient. Choose one such compatibility and charge the single parallel relation in the auxiliary kernel on the side where both survive.
4. Independence within a side follows by projecting first to bad singleton regular coordinates (each private in its own relation), then the disjoint nonpivot coordinates of repeated joint classes, then the independent loop coordinates. Thus at most 2t fields are bad (in fact bad + double loops ≤2t).

For any good field i, every selected x_j seeing it is supported only on E_i plus double-loop fields. Otherwise a second regular field would lie in its joint parallel class, or a one-sided loop would share its surviving ray; these are exactly the excluded cases. Distinct good fields have disjoint J_i sets, and every good field is seen because the x_j span.

## 2. Need only pure B,C, not a pure left arm

Choose β∈A annihilating U with β_i≠0 and a γ∈A* annihilating V and nonzero on E_i. Their relevant components vanish on double-loop fields. For any j∈J_i, evaluating the x_j-slice at β isolates the j-th selected slot (all nonselected vanish by U), and the actual output is x_j^i β_i, pure on E_i and nonzero. Thus C_j is pure. Contracting the x_j-slice with γ similarly proves B_j is pure, because the resulting right-functional is supported on E_i and nonzero. These deductions do not require |J_i|=d_i.

In the complete tape, contract y by β and project output onto E_i. Each nonselected slot vanishes. For selected j outside J_i, its contracted projected coefficient is zero: evaluate at x=x_j to see only that selected slot survives while the projection of the target is zero. Therefore
    x_i β_i = Σ_{j∈J_i} A_j(x) B_j(β_i) C_j
for arbitrary x, whether or not those first factors are component-supported or independent there. This is the stronger use of the good field compared with F271. In particular it is unnecessary to pay for fields that have more than d_i selected slots seeing them.

For the rational local lattice L of F270, normalize each A_j on the **whole** dual lattice, i.e. rescale it to primitive integral and absorb its coefficient valuation in C_j. Normalize each pure B_j on O_i (surjective projection L→O_i makes that equivalent to normalization on L). Scale β by a power of p so 0≤v_p(β_i)<1, with no restriction on its other components since the displayed second forms are pure. Take an actual x∈L whose i-projection is 1, for example x=1. Each displayed A_j(x), B_j(β_i) is p-integral. The unit/valuation test on the sum forces one output coefficient c_j to satisfy v_p(c_j)≤v_p(β_i)<1. That C_j is pure, so its lattice valuation is floor(v_p(c_j)−a_γ) by the F270 component criterion. Consequently this literal rank-one term has depth at least ceil a_γ−1. Good field slot sets J_i are disjoint, so one may count one such term separately for each good field. A proof normalizing the first form only on the E_i lattice, or evaluating a nonintegral CRT idempotent as x while assuming its value is integral, would not justify this result.

## 3. Count all-top and typical fields, and sharpness caution

There are e^(h−1) fields of top level in every slot of the level word; their a_γ is A_k(h). At most 2t of these fail to be good. For the linear-fraction statement, dimension-weighted level labels are iid with weights e_i/d. For every ε>0 all but o(N_h) of the dimension is in maximum-level-e fields where a_γ≥(k−k/d−ε)h by the law of large numbers as in F271. These components each have dimension e, so at least (1/e−2η−o(1))N_h of them are good when t_h≤ηN_h. Summing distinct pole terms, then letting ε→0, proves the aggregate bound. Exact optimal tapes remain permitted in the minimization, so their F270 upper slope proves equality in the all-top regime.

No general improvement to fewer than 2t bad fields can be inferred from this charging. For example, the rank-two generic CRT algebra of R[w]/(w²−p^L w) has two close split components, and the lattice of any term supported on only one component carries a depth-L constraint by the same Lagrange argument. The integral three-product Karatsuba algorithm uses one slack term to bypass the forced pole altogether. This example does not prove sharpness of the quantitative threshold for the higher-degree folded family; it explains why unrestricted slack must be distinguished from slight slack.

## Replay

python3 f272-replay/check_good_field_slices.py verifies the field-ray count and literal B/C purity across 160 sampled bases of exact mixed-slot tapes, with 2,202 good field incidences. In addition it has a concrete **overfull good cubic field** with 4 selected slots (not 3), so this new lower cannot rely on first-leg purity or on the exact-row subcase from F271. F270's lattice computations are reused; the general depth argument is the proof above, not a numerical pole scan. No external publication or priority claim.
