# A694 · exact obstruction beyond the Smirnov chart

Fix one of the four physical native 15-product blocks in A675, and any one free axis. Freeze the other two factors of the 298 remaining products but **allow all 298 free-axis factors to change arbitrarily**. Write A,B for the two paired ambient factor spaces, U⊂A,V⊂B for the native paired spaces, and let S be the span of those 298 paired dyads.

**Certificate.** For all 12 block/axis choices the 298 projected dyads in (A/U)⊗(B/V) are linearly independent. A692 constructs and ranks the double quotient separately mod 65521 and 65519; rank 298 in either reduction certifies characteristic zero. A693 independently augments the full one-wing space F=U⊗B+A⊗V by the 298 dyads over F₂: the dimensions (891,636,765) grow by 298 in every block. The independent replay also checks the quotient dimensions explicitly. Thus S∩F=0 over Q and C, and over F₂; no all-characteristic claim. The native lift is injective over these fields (tested on each modal basis, or read the unimodular A507 lift).

**First obstruction.** No exact length 312 can have 298 such fixed pairs and 14 arbitrary new terms each with **at least one of its two paired factors native**, regardless of which axis is native in each term. Indeed let C denote the native core tensor. Subtract the baseline: C minus the new sum lies in S⊗Z, with Z the free-axis space. As both C and the new sum are in F⊗Z and S∩F=0, their difference is zero. Retractions of the three ambient spaces to the native spaces give a length ≤14 exact decomposition of ⟨3,2,3⟩. This contradicts R≥15 from Tsyganov–Parkina–Samsonov–Rakhuba, [Theorem 1](https://arxiv.org/html/2609.22054v1), which gives R(⟨3,2,m⟩)>24m/5 over any field. In particular this covers all Smirnov orientations, physical gauge choices and arbitrary one-wing deformations under the stated anchor constraint.

**Single exterior term.** Suppose thirteen new terms have at least one native paired factor, and exactly one remaining new term d⊗z is outside both native spaces. Project both paired axes. With z≠0, its dyad projects into the span of the 298 projected anchor dyads. By independence the coefficients c_h are unique. The free-axis vector changes of the frozen anchors are precisely −c_h z (sign according to candidate minus baseline); hence
[
  C=\sum_{i=1}^{13} d_i\otimes z_i+
      (d-\sum_{h\in H} c_h s_h)\otimes z ,
  \qquad H=\{h:c_h\ne0\}.
]
Suppose for every J⊂H one has |J|≤r_A(J)+r_B(J), where the ranks are ranks of their two projected factor lists. Include the labeled dyad d in the ground set. For every subset X of this enlarged list, |X|−r_A(X)−r_B(X)≤1: remove d if it was present. By the linear-matroid union rank formula, one can assign all but at most one labeled item to two colors, with the projected factors for each color independent on its corresponding axis. A maximum independent set for the union may include d, since d is not a loop; use a basis extension from {d}. Choose independent retractions A→U and B→V that kill the actual physical vectors assigned to the respective color. This is always possible when the vectors' classes modulo the native space are independent. The dyad d and all but at most one contributing anchor dyad then vanish. After also projecting the free axis, the remaining formula for the native tensor has ≤13+1 terms, a contradiction.

Consequently any single-exterior solution would require a genuine density violation in the physical anchor support: some J⊂H must have |J|>r_A(J)+r_B(J). Since these projected dyads are independent, |J|≤r_A(J)r_B(J). Thus |J|≥6; the first possible profiles are (2,3) or (3,2) with exactly six anchor dyads spanning the entire projected 2×3 rectangle. In particular every single-exterior dyad supported on ≤5 projected anchors is excluded, without enumerating dyads or assuming any signs. Several double-exterior terms with common cancellation, or editing the frozen paired factors, remain open.

## Reproduction
```sh
../../../.local/env/bin/python -B fmm_a692_dyad_one_wing_quotient.py
../../../.local/env/bin/python -B fmm_a693_dyad_one_wing_independent_bit.py
```
Both use exclusive-create output JSON. A691 earlier computed the weaker native-only regular-span intersection. A689–A690 independently closed the specialized fixed Smirnov pair family over C; A694 strictly subsumes its exclusion. A688 measured exact tangent dimensions but no rank bound from them. Border 278, independent construction A685, is separate.
