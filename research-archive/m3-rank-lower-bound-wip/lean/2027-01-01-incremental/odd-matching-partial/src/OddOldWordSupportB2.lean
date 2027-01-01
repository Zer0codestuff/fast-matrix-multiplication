import OddOldWordSupportB1

/-! Universal lower support of each old central row coordinate. The
argument uses exactly the two native common-column B tests, the
physical point/plane capacities, and actual saturated no-cross. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin M3Integration
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

theorem old_B_eight_plane_impossible666 (R:NormalOdd666 K) (j:Fin 2)
    (G:Finset (Fin 21)) (h8:G.card=8)
    (hV:activeV R.T.rotate.rotate G=rowOnlyBank (Submodule.span K ({basisE (oppositeAxis j),basisE 2}:Set V)))
    (hsub:G⊆oddBetaWord666 R.T j∪oddSetsB j∪{oddBsolo666 (flipOld666 j),oddCsolo666 (flipOld666 j)}):False:=by
  classical
  let S:=R.T.reverse
  have hS:S.BrentExact:=R.exact.reverse
  have hs (k:Fin 2):activeSlice S (Matrix.vecMulVec (basisE (oppositeAxis k)) (basisE (oldAxis k)))=oddSetsA k:=by
    have hh:=activeSlice_reverse_rotate_outer R.T.rotate (basisE (oldAxis k)) (basisE (oppositeAxis k))
    rw [rotate_reverse_rotate,R.Aeq] at hh
    exact hh
  have hplane:∀i∈G,wRow S (basisE (oldAxis j)) i=0:=by
    intro i hi
    have hmem:R.T.U i∈rowOnlyBank (Submodule.span K ({basisE (oppositeAxis j),basisE 2}:Set V)):=by
      rw [←hV]
      exact Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
    change Matrix.vecMul (basisE (oldAxis j)) (R.T.U i).transpose=0
    rw [vecMul_transpose666]
    funext p
    have ⟨c,d,hcd⟩:=Submodule.mem_span_pair.mp (hmem p)
    have hh:=congrFun hcd (oldAxis j)
    fin_cases j <;> simpa [dotProduct,Matrix.mulVec,basisE,oldAxis,oppositeAxis,Fin.sum_univ_three] using hh.symm
  let k:=flipOld666 j
  have hd:Disjoint (oddSetsA j) (oddSetsA k):=by fin_cases j <;> decide
  have hcross:=exact_saturated_plane8_no_cross hS (by simp)
    (basisE (oppositeAxis j)) (basisE (oppositeAxis k)) (basisE (oldAxis j)) (basisE (oldAxis k))
    (oddBasisNZ _) (oddBasisNZ _) (oddBasisNZ _) (oddBasisNZ _)
    (by rw [hs];exact oddSetsA_card _) (by rw [hs];exact oddSetsA_card _)
    (by rw [hs,hs];exact hd) G h8 hplane
  have hm:oddAsolo666 k∈oddSetsA k:=by fin_cases j <;> decide
  have hbad:oddAsolo666 k∈G:=hcross (by rw [hs];exact hm)
  have he:=hsub hbad
  have hN:oddBetaWord666 R.T j⊆oddUnknown666:=Finset.filter_subset _ _
  rcases Finset.mem_union.mp he with hL|hR
  · rcases Finset.mem_union.mp hL with hWord|hB
    · have hnot:oddAsolo666 k∉oddUnknown666:=by fin_cases j <;> decide
      exact hnot (hN hWord)
    · have hnot:oddAsolo666 k∉oddSetsB j:=by fin_cases j <;> decide
      exact hnot hB
  · have hnot:oddAsolo666 k∉({oddBsolo666 k,oddCsolo666 k}:Finset (Fin 21)):=by fin_cases j <;> decide
    exact hnot hR



#print axioms old_B_eight_plane_impossible666
end M3Odd222
