# A1951. All 28 localized three-anchor subtotals have exact rank 33

**Result over characteristic zero.** For the 28 specific localized 33-product subtotals in A1814 of the exact 6³ 153-product tape, none can be replaced by 32 products while the other 120 are held fixed. A1855/A1862/A1867 had proved exact rank 33 in 18 cases. This closes all ten remaining triples by a new rank-matched tight quotient and a grouped split; it does not claim that broader edits, alternative tapes, or dense 6³ itself require 153 products.

## The full certificate in two steps

1. **Every shortened rank-nine block has a matched projection into a B-rank-tight tensor.** Use the strong cuts of A1872, where original shortened A width is eight. In the 8×6×3 case a two-dimensional C quotient removes three independent A slice directions and retains B width six. In the 8×5×4 case a two-dimensional C quotient removes four independent A slice directions and retains B width five. The projected opposite pair bank, spanned by the nine original projected dyads, has dimension at most nine minus this loss. The B lower bound is exactly that number, so each quotient is genuinely rank-tight, of rank six or five respectively. A1949 finds the C quotients and A1950 independently contracts the actual physical nine-term tape; all ten B-minors are ±1. The ten certificates are:

   | Anchors | First cut | A slices killed by second cut | Quotient rank |
   | --- | ---: | ---: | ---: |
   | 109,143,144 | 1 | 3 | 6 |
   | 110,139,140 | 2 | 3 | 6 |
   | 112,139,140 | 1 | 3 | 6 |
   | 113,143,144 | 2 | 3 | 6 |
   | 135,136,138 | 2 | 4 | 5 |
   | 135,137,138 | 1 | 4 | 5 |
   | 136,137,138 | 0 | 4 | 5 |
   | 148,149,151 | 2 | 4 | 5 |
   | 148,150,151 | 1 | 4 | 5 |
   | 149,150,151 | 0 | 4 | 5 |

   Extend each second projection by the identity on the two disjoint unchanged full hosts. Their grouped rank is twenty by BPR (each original ten has some marginal eight). The exact rank of the full direct sum falls from 29 by exactly the listed slice loss, and **every** optimum of the projected tensor splits the now rank-tight shortened component from the grouped other two (A1883). The rank-matched inheritance A1932 gives the same split in every original rank-29 optimum. No claim is made that the two untouched blocks split from one another. In the A flattening the inheritance counts the killed slice directions just verified; at least one of the opposite off-diagonal channels of any mixed optimum would survive the C projection, impossible in an optimal rank-tight pair span.

2. **The protected lift requires mixing across precisely that grouping.** Use the 2+1 actual-factor substitutions in A1872 and A1869. Starting with rank≤32, remove two true terms using two exterior factors in the first axis and one using a factor in the second axis. The first two quotient maps retain the old A,B spaces isomorphically and leave terms alpha_i⊗beta_i⊗C_i on the three anchors. Their third-axis factors are independent and span a space meeting old C in just w=sum_i v_i C_i, with exactly two nonzero v_i, indexed j,l. Killing their third-axis span gives the exact 29 core with one lost C-line in host k; hence the surviving decomposition has exactly 29 nonvanishing terms. In the AB pair span V of that decomposition, the original remainder's slices along the basis C_i have to lie in V. Choose the complement to old w blockwise; if Z is the missing old AB slice of host k, those slices are v_i Z+alpha_i⊗beta_i.

   By step 1, V is grouped diagonal V_k⊕V_rest. Exactly nine terms generate V_k; if Z belongs to V_k, adding that slice back would express the original rank-ten host with nine products. Thus for i=j,l, alpha_i⊗beta_i is nonzero and supported entirely on A_k⊗B_k: its off-diagonal blocks must vanish, and it must have nonzero k-side projection to compensate v_iZ. This forces both beta_j,beta_l in B_k. But if the original B-exterior scalars have ratio q, eliminating that one exterior direction preserves
   
       beta_l − q beta_j = B_l − q B_j,
   
   whose old B vector lies **outside** B_k. The rank increase of this protected vector is replayed exactly for all ten by A1950. Contradiction. Notice why no restriction on crossings *within* V_rest is needed.

This completes the exact 33 lower bounds, while the originating physical 33 terms give the upper bounds. The projected rank29 and the actual-factor substitution hypotheses are established in A1872; A1950 independently verifies the nine-term physical expansion, the second projection, the directness of each physical marginal, and the same protected B differences. It gives rational annihilator coordinates and exact nonzero minors in FMM-A1950-tight-quotient-independent-physical-result.json. The separate earlier 18 proofs are A1855, A1862, A1867; A1814 enumerates 28 candidates (six two-group, 22 single-group). The argument is invariant under field extension to C for any characteristic-zero formula with finitely many coefficients.

**What changes in the search.** The thirteen/fourteen-crossing analyses are now unnecessary for these ten triples; the contracted rank-tight grouped-split certificate closes even arbitrarily nonlocal 29-product cores in this prescribed subtotal. A new exact-152 attack has to change additional anchors or the moving 30-core, not start another homotopy within these ten fibers (also see A1945). No publication, no mathematical claim outside this localized neighborhood.
