# F856. Block-preserving 19+5+1 cannot lift the rank-two width-eight cut, even with masked poles

Private candidate, strengthening F855 by removing its termwise-regularity assumption entirely. It does NOT exclude full width-eight border 25. In the rank-two paired local mask of C1066, split the tensor as M6(old)+M2(local), with only lines b_*,c_* deleted from the local width-two legs. There is NO Laurent tape tending to full width eight of this block-preserving form:

* U has ≤19 terms supported in (B_old⊕<b_*>) × (C_old⊕<c_*>). Its old–old projection tends to M6.
* V has ≤5 terms supported wholly in the two local long legs. Modulo both b_*,c_* it tends to the rank-two-mask companion S.
* W is one completely arbitrary simple product, possibly polar, possibly with old and local components on either long side.

There is NO condition on the masked termwise behavior of V, the pole orders of its coordinates, or their joint confluence; only the indicated aggregate masked limit and support. This prunes the entire block-preserving lift from the known 19+5 masked construction. Successful full25, if obtainable by that starting point, must mix retained coordinates of the old and local blocks more substantially or abandon at least one identified masked subtotal.

## 1. Valuation setup

Use the F855 §1 calculation, recalled here to identify all dependencies. Deleting just one of these rank-two cut lines in M2 gives geometric border rank≥6: an arc of length≤5 would permit deletion of one disjoint opposite term, and every nonzero opposite head has nonzero width overlap with that rank-two cut in width dimension 2; F825 gives ≥5 after the second cut, contradiction to length≤4. Also the core S has generic projected Koszul rank 9 (C1062/C1066).

Write W=η a⊗(b_o+b'+s b_*)⊗(c_o+c'+t c_*) with primitive a. Let h=val(η s t), r_b=val b'−val s, r_c=val c'−val t. Choose positive μ below all aggregate errors. The masked W block must be O(ε^μ), but neither locally singly-cut projection of W can tend to zero because V has just 5 terms and singly-cut lower 6. Thus s,t,b',c' are nonzero and

    h+r_b+r_c >= μ,         h+r_b <=0,        h+r_c <=0.

Consequently h<=−μ<0 and r_b,r_c>0. Compare with old×retained-local crossing blocks, where W is the only contributor and exact target is zero. Then e_b=b_o/s and e_c=c_o/t have positive valuation. Also W old–old is O(ε^μ), since U already gives the old target and V is local:

    h+val e_b+val e_c >= μ.

Zero old components have infinite valuation.

## 2. The companion subtotal cannot cancel this pole even with its own masked poles

The missing B×retained C and retained B×missing C components of V have valuations ≥h+r_c and ≥h+r_b, respectively: U is zero on both, the total target is regular, and these are the corresponding W valuations (nonpositive). Let d_V be the valuation of V's double-missing coefficient in A. Suppose d_V≤h. Scale its two missing lines by ε^(λ_B), ε^(λ_C) with positive rational exponents satisfying

    λ_B+λ_C=−d_V,
    λ_B>−h−r_c,      λ_C>−h−r_b.

These exist because the sum of the two lower bounds is −2h−r_b−r_c <=−h−μ <−h≤−d_V. Finite ramification makes them integral. The scaled subtotal V then tends to S plus a NONZERO scalar companion on the two independent missing lines. The two crossed components vanish by those inequalities; the masked part is unchanged as a tensor, regardless of its individual poles.

But any such S+scalar has geometric border≥6: choose a projective short center at which S's projected degree-one Koszul rank is 9 and the added scalar head is nonzero (intersect the two nonempty open conditions). The scalar summand on separate long legs adds 2; the total rank 11 cannot be reached with 5 rank-one terms, each of capacity 2. This contradiction proves d_V>h. It is not necessary to know any approximation decomposition of the companion, only the exact native wedge rank9 and independent scalar support.

## 3. Now rescale U alone

The lowest nonzero double-missing pole of W cannot cancel with V, so U's double-missing valuation is h with opposite nonzero short residue. Its old×missing crossings are negatives of W's to positive error. Scale its missing lines by positive rational exponents with sum −h and

    λ_C>−h−val e_b,       λ_B>−h−val e_c.

Both exponents can be positive: when both right sides are positive their sum is <−h by the old–old W inequality; when only one is positive its bound is <−h since the corresponding e has positive valuation. Hence U tends to full M6 plus an independent nonzero scalar pair and no crossed components. F823's regular scalar case gives lower 20 in every characteristic, contradicting 19 terms.

The argument applies also if one of the block subtotals has fewer terms (pad if needed). It does not impose any publication or numerical extrapolation. For t<6 the same method works when an appropriate full-width scalar-additivity lower is proved and both local singly-cut bounds are available; the width-eight application here uses 19 and 5 exactly.
