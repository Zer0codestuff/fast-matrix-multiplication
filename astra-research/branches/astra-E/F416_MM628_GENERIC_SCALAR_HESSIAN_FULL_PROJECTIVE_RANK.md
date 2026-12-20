# A rational ≤71-term 6×2×8 candidate must have full projective scalar Hessian rank five

This is a necessary chart condition, not a global new lower bound.
Use the active-support inequality of F402: under R≤71 all six left
dimensions must be active. A scalar Hessian has inherent kernel a,
so rank≤5. We exclude rank≤4 over Q. Rank≤3 is F402.

Suppose the generic scalar rank is 4. In the six-dimensional simple
balanced Gale configuration of F378, the non-splitting flag length
λ≤4, while Cattani–Dickenstein's Prop.4.17 implies λ≥3.
If λ=3, its maximal-defect equality splits into three 2-planes and
the F393 argument already gives R≥72, independent of whether the
Hessian rank was precisely 3 or 4. Otherwise λ=4, defect θ=1.
Use the Furukawa–Ito decomposition in the Gale form of Thm.4.16 of
[Cattani–Dickenstein](https://arxiv.org/abs/2105.00302): balanced blocks,
each span dimension d_j≥2, and Σ(d_j−1)=4. Their spans together
have dimension 6, so the possible block dimension lists are 
  (2,4), (3,3), (2,2,3), or (2,2,2,2).
As in F378, choose generic rational parameters away from the zero
sets of all relevant partial residue sums; thus the generic scalar
balanced subsets satisfy the corresponding full output/right polynomial
identity, and give original term blocks of form (I_2⊗S_j). The left
coefficient support of each (S_j) is contained in its Gale block span.
Let the inactive map be (S) of rank e, costing ≥2e products. Then
(sum S_j=I-S), and (sum operatorname{rank} S_j≥48-e).

1. **(2,4) and (3,3).** The two left block spans are in direct sum,
   since their dimensions sum to six. If
   (δ_j=d_j·8-operatorname{rank} S_j), their separate kernels
   are disjoint fixed subspaces of S, so Σδ≤e. By F402's restoration,
   each block costs at least (R⟨d_j,2,8⟩−2δ_j).
   The primary [3×2×8 exact-rank result](https://aixiv.online/abs/2612.01769) gives R⟨3,2,8⟩=40 over every field (Lean theorem MatMulRank.rank_three_two_eight_eq_40). The existing
   [Justus42 stage17](https://github.com/Justus42/matmul-rank-n2m)
   gives (R⟨4,2,8⟩≥50). For d=2, F393 gives ≥24.
   Adding the inactive cost cancels all (2δ_j) losses, producing
   respectively ≥74 and ≥80 terms.
2. **(2,2,2,2).** All blocks are 2-row, so F393 gives active cost
   ≥1.5Σ rank (S_j). Adding inactive ≥2e gives ≥72+e/2.
   No independence of the four physical row blocks is needed.
3. **(2,2,3).** Let (r=operatorname{rank}S_3) for the 3-row block.
   Its cost is at least max(r,2r-8): r by output flattening, and
   the second by restoring its (24-r) missing outputs to use the
   40 primary lower. The two planar maps have total rank at most 32,
   so (e≥16-r). Their combined cost is by F393 at least
   (1.5(48-e-r)). Altogether
     (R≥72+e/2+max(-r/2,r/2-8)).
   If (r≤8), this is at least (80-r≥72).
   If (8≤r≤16), insert e≥16−r to get ≥72.
   If (r≥16), insert e≥0 to get ≥72 again.

All cases contradict R≤71. Hence any such rational decomposition
has generic scalar Hessian rank 5. This narrows the possible
low-rank chart stabilizers but does not forbid the rank-five case.

## Consolidated rank-68 chain: Yang-only numerical variant (C audit)

To exclude R=68 it is unnecessary to use 40 for the 3-row or 50 for the 4-row format cited in the sharper version above. Use [Yang v3](https://arxiv.org/html/2609.14393v3) lower bounds 39 and 49 respectively. Then (2,4) and (3,3) give ≥73 and ≥78. The (2,2,2,2) bound stays ≥72. In (2,2,3), use cost max(r,2r−9) for the 3-row block and e≥16−r, giving R≥72+e/2+max(−r/2,r/2−9)≥71. For r≤9 the lower is ≥80−r; for 9≤r≤16 it is ≥71; for r≥16 use e≥0. Thus the Yang-only variant is enough to get full scalar Hessian rank five at hypothetical **R=68**, without any dependency on the separate Jeserigk exact rank or the 4-row stage17 improvement.
