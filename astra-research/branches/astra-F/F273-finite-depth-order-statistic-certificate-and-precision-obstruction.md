# F273 — Finite depth order statistics and finite-precision obstructions

This is a finite and reproducible sharpening of F270/F272, not a new rank-frontier claim. Keep their folded-path parameters p odd, k, h, exact rational rank r, CRT level degrees e_1,…,e_k, and per-component lattice cutoff a_γ. It applies to rational tapes and, by the same proofs, to Q_p tapes (their exact optimum rank is the same).

For arbitrary excess budget t≥0, delete the highest 2t entries (or all entries, if fewer) of the multiset
    {max(0,floor a_γ) : CRT field components γ}.
Each remaining entry certifies a distinct term whose denominator depth is at least that entry in an ordered lower comparison. Thus its maximum lower bounds the necessary worst depth, and its sum lower bounds total term depths. At t=0 one may instead put max(0,ceil a_γ) in the multiset, using F269's component unit evaluation at optimum. These results hold for every tape with at most r+t products, not just tapes at length exactly r+t.

For the first statement sharpen F272's ceil(a_γ)−1 by observing that the good slice β_i can be scaled to v_p(β_i)≤1−1/e_i (its nonzero valuations lie in (1/e_i)Z). The lattice cutoff a_γ also lies in (1/e_i)Z, because it is a difference of values in that same localization. Thus some term is at depth ≥ceil(a_γ−(1−1/e_i))=floor a_γ. All but 2t components are good and they give distinct terms. Removing the largest 2t hypothetical contributions is the universally least favorable retained profile, so it lower-bounds the actual sorted list coordinatewise. Do not interpret the lower histogram as equality of the observed histogram.

## Exact efficient profile DP

A word of levels j_1,…,j_h has maximum m and integer weight w=Σ_ell (e_k/e_(j_ell)); the divisions are integral since all ratios are powers of p. Aggregate DP state (m,w) with multiplier e_j on extension by j. The accumulated weight is dimension, so the number of CRT components represented by that state is the accumulated weight divided by e_m, an exact integer. The state cutoff is
    a = h k − w/e_k − m + 1/(p−1) + 1/(2e_m).
This is an identity of exact rational numbers. The table has at most O(k h e_k) states per step and O(k² h² e_k) simple transitions for fixed p,k (integers have lengths growing with h, so this is not a unit-bit complexity claim). No tape search and no prime-dependent field construction are needed.

Run python3 f273-replay/depth_certificate.py --p 7 --k 3 --h 10 --slack 0 (or specify a different nonnegative slack). The --replay mode compares the profile DP to independent explicit enumeration of 2,152 level words, and emits example finite certificates. These are checkable aggregate bounds rather than absolute finite-format records.

## Consequence for finite p-adic precision

Fix p,k,h,t and any integer B≥0 strictly below the certified *worst* term depth. There exists an integer precision L_0 for which no length ≤r+t tape with maximum term depth ≤B agrees with the target modulo p^(L_0) in the original bases. This includes tapes with Q_p coefficients; no rational-density assumption is needed.

Indeed normalize each input form to be integral, storing all denominator allowance in its output vector. Then such a tape (padded by zero slots if needed) is represented by (r+t) triples of integral coefficient vectors a_j,b_j,c'_j with c'_j=p^B c_j. Agreement modulo p^L is a finite polynomial congruence
    Σ_j a_j⊗b_j⊗c'_j ≡ p^B T^⊗h (mod p^(L+B)).
The corresponding subsets of a finite Cartesian product of Z_p are compact and nested. If each were nonempty, their intersection would give an exact Q_p tape with the forbidden depth. Therefore at least one finite precision has no witness. As a basic constructive consequence, enumeration of finite residues while increasing L eventually certifies impossibility for the forbidden B; this is **not** an efficient checker or an explicit bound for L_0. It also does not entitle reduction of individual nonintegral terms before clearing the common p^B factor.

No publication. F272 supplies the quantitative asymptotic conclusion; this note supplies an independently replayable exact finite evaluation of its order-statistic version.
