# F855. A regular rank-five masked width-two companion cannot be lifted to full width eight in this 19+5+1 architecture

Private exact obstruction, not global border rank for full width eight. This answers a specific proposed construction from the C1066 rank-two paired cut. Work over an algebraically closed coefficient field (any char), where the rank-two overlap mask has local exact rank five. Let the physical native tensor decompose as M6(old) + M2(local). Let b_*,c_* be the two deleted local long lines, their overlap rank two, and let B',C' be retained local quotients. The following architecture cannot reach geometric border 25:

* U: 19 Laurent terms with each B factor supported on B_old⊕<b_*> and C on C_old⊕<c_*>. Its old-old restriction tends to M6.
* V: 5 Laurent terms supported on the two local long legs. Their restriction modulo b_*,c_* tends to the rank-five companion S TERMWISE regularly, i.e. every individual masked product is DVR-regular as a tensor. The missing-coordinate coefficients may have arbitrarily large Laurent poles. This includes every fixed exact C1066 five-dyad witness, over fields where it exists.
* W: one arbitrary additional Laurent simple product, possibly highly polar and possibly involving old long coefficients on either side.
* The sum U+V+W tends to the full unmasked M6+M2.

It follows that any successful lift of this type MUST involve actual masked-product poles on the five-term companion, not merely a fixed masked S tensor with poles injected into its deleted long directions. Mixed-support changes outside these groups are not tested.

## 1. Both single cuts need the extra product

By F825, deleting the rank-two line on either one of the local B or C legs alone leaves geometric border at least six. Indeed if it had border≤5, select any term on the other long side and quotient by its moving nonzero limiting ray, deleting another term. Because the first cut vector has physical width rank two in width space of dimension two, any such nonzero opposite ray has nonzero width overlap; F825 gives post-paired-cut lower 3·2−1=5, contradicting length≤4. If the single cut has a tape of length <5 the same argument applies, or pad nonzero terms by splitting. The single-cut upper 6 follows from Strassen with its trace gate deleted, but is unnecessary here.

Write W=η a⊗b⊗c with a primitive, and split b=b_o+b'+s b_*, c=c_o+c'+t c_* (b',c' in chosen retained local complements). Let h=val(η s t), r_b=val(b')−val(s), r_c=val(c')−val(t). Exponents are defined once we see s,t,b',c' nonzero below. Pick μ>0 small enough that the full tensor errors and both assumed native old-old and masked local limits have valuation≥μ. Masked local projection of W has val≥μ, since U vanishes there and V already tends to S. In each single-cut local projection W must have valuation≤0 (otherwise V alone gives a 5-term arc for a cut of border≥6). Thus both removed coefficients are nonzero and strictly dominant in their respective local B/C factors, with r_b,r_c>0 (the retained coeffs too must be nonzero to supply opposite cut). The exact inequalities are

    h+r_b+r_c >= μ,
    h+r_b <= 0,     h+r_c <= 0,

so h<=−μ<0. Write e_b=b_o/s and e_c=c_o/t. The old-versus-retained-local cross blocks receive only W and must be O(ε^μ), so val e_b>0,val e_c>0 by comparing with the opposite single-cut estimate. The old-old restriction of W has val≥μ as well: V is local and U already tends to M6. Thus

    h + val(e_b)+val(e_c) >= μ.

Zero old vectors have valuation infinity and cause no difficulty.

## 2. Bounded inverse of the masked pair tests prevents cancellation of the worst double pole

Every masked product of V is regular and its sum at ε=0 is S of ordinary rank five. Thus all five masked product residues are nonzero and form a minimal exact list. Individually normalize the short factors and both retained long factors primitive, with scalar units absorbed in the short factors. Denote the fixed over-R varying triple a_i,b_i',c_i'. The full local factors of each term are (b_i'+y_i b_*),(c_i'+z_i c_*), with y_i,z_i Laurent (no bound yet).

Both maps

    (y_i) ↦ sum_i y_i a_i⊗c_i',
    (z_i) ↦ sum_i z_i a_i⊗b_i'

have independent residue columns. Indeed if either pair list were dependent, one of the five products could be eliminated by linear redistribution of its remaining factor, contradicting the ordinary rank 5 of S. Consequently each map admits a DVR-regular left inverse (use a unit minor). On the missing B×retained C block the full tensor is regular, U is zero, and W has valuation h+r_c≤0. Thus val y_i≥h+r_c for all i. Similarly, val z_i≥h+r_b. As a result

    val V_(double missing) >= 2h+r_b+r_c >= h+μ > h.

So the lowest double scalar pole must survive from W alone, with valuation h, and U must cancel it. Therefore U_(double missing) has valuation exactly h, with the opposite nonzero short residue after scaling.

## 3. Normalize U alone and contradict F823

Choose rational exponents λ_B,λ_C for scaling b_*,c_* separately, with λ_B+λ_C=−h. We can choose them POSITIVE and satisfying

    h+val e_b+λ_C >0,      h+val e_c+λ_B>0.

Indeed the two lower bounds for λ_C,λ_B (and zero) sum to less than −h: if both binding bounds are positive use h+val e_b+val e_c>0, and otherwise use positivity of each e valuation. A finite ramification makes them integral. The cross components of U are precisely the negatives of W's old↔missing components modulo O(ε^μ) (V contains no old leg). They vanish after these scalings, as both scalings are positive and the inequalities hold. The old-old U is unchanged and tends to M6; its double-missing U tends to a NONZERO scalar companion on b_*⊗c_* because the sum of scalings is −h. Thus U alone would give a length-19 arc for M6 plus a nonzero independent scalar companion sharing the short leg.

F823 (or F820 with zero cross) gives geometric border rank≥20 for that augmented M6 in every characteristic, contradiction. So the specified architecture cannot work even with a polar extra product, old long components of that product, variable S residues, or arbitrary Laurent lifts of deleted coordinates. Use of the 19-term scalar-additivity obstruction is essential; projecting away the deepest scalar pole without this normalization would not justify an impossibility claim.
