# Independent combinatorial check of the even 36×47×45 Strassen candidate

Use standard Strassen, with physical row split (24,12), inner (24,23), columns (21,24). M1=(A00+A11)(B00+B11) feeds output blocks 00 and 11. Its A factor has full 24×24 support via A00. B00 lacks columns 21–23, B11 lacks inner row 23, so the common zero hole in B is exactly {23}×{21,22,23}. Output block 00 lacks columns 21–23, block 11 lacks rows 12–23, so the common ignored hole in cyclic trace C is exactly {21,22,23}×{12,…,23}. Different raw block variables do not cancel one another in this argument.

For the other terms, taking the common active span between the two occurrences of each axis gives (12,24,21), (24,24,24), (12,23,21), (24,23,24), (12,24,24), (24,23,21), respectively. In particular P6 uses only the 12 output rows of C11 and P7 only the 21 output columns of C00. Taking the maximum over the single input occurrences alone would misprice both terms.

For stock even LITA d=12, the B mask is 1×3 and the C mask 3×12. Apply the B-EVEN-LITA-SHARED-STAR-MASK-THEOREM with the three B upper-difference labels equal to the three C-star labels, and select them away from exceptional labels 0 and L. The pairing matrix on their shared coordinate subspaces is the identity of size 3, matching physical overlap exactly; the other two shared axes have no second row/column constraint. The omitted prototype slots are cyclically distinct in the two phases. This gives 2·1·3=6 and 3·(2·12−1)=69 jointly, so P1 costs at most 6,476−6−69=6,401. The stated rectangular leaf prices then sum to 6,401+3,400+6,476+3,230+6,392+3,800+5,990=35,689.

This independently checks the stencil, pairing and arithmetic, not the rectangular source trees, final d12 factors, a full global Brent replay, or a priority/closure claim.
