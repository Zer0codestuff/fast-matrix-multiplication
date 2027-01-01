import OddCentralContraction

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

def oddBsolo666 (j:Fin 2):Fin 21:=if j=0 then 8 else 9
def oddCsolo666 (j:Fin 2):Fin 21:=if j=0 then 10 else 11
def oddAsolo666 (j:Fin 2):Fin 21:=if j=0 then 6 else 7
def oddBetaRow666 (T:Tape) (i:Fin 21):V:=wRow T.rotate.rotate (basisE 2) i
def oddBetaWord666 (T:Tape) (j:Fin 2):Finset (Fin 21):=
  oddUnknown666.filter (fun i=>oddBetaRow666 T i (oldAxis j)≠0)

theorem beta_old_test666 (T:Tape) (i:Fin 21) (j:Fin 2):
    T.beta (Matrix.vecMulVec (basisE (oldAxis j)) (basisE 2)) i=oddBetaRow666 T i (oldAxis j):=by
  change T.rotate.rotate.gamma _ i=_
  rw [gamma_outer_wRow]
  simp [oddBetaRow666,dotProduct,basisE]

theorem oldC_beta_zero666 (R:NormalOdd666 K) (j k:Fin 2) (i:Fin 21)
    (hi:i∈oddSetsC k) (hjk:k=j):oddBetaRow666 R.T i (oldAxis j)=0:=by
  subst k
  obtain ⟨v,hv⟩:=atom_held_right_dyad R.exact (basisE (oldAxis j)) (basisE (oppositeAxis j))
    (oddBasisNZ _) (oddBasisNZ _) (R.C3 j) i (by change i∈activeSlice R.T (Matrix.vecMulVec (basisE (oldAxis j)) (basisE (oppositeAxis j))); rw [R.Ceq]; exact hi)
  change R.T.V i=Matrix.vecMulVec v (basisE (oppositeAxis j)) at hv
  change (Matrix.vecMul (basisE 2) (R.T.V i)) (oldAxis j)=0
  rw [hv,Matrix.vecMul_vecMulVec]
  fin_cases j <;> simp [basisE,oldAxis,oppositeAxis]

theorem known_B_word_cover666 (j:Fin 2) (i:Fin 21):
    i∈oddUnknown666∨i∈oddAunion∨i∈oddSetsB j∨i∈oddSetsC j∨
      i=oddBsolo666 (flipOld666 j)∨i=oddCsolo666 (flipOld666 j):=by
  fin_cases j <;> fin_cases i <;> decide

theorem old_B_two_support_subset666 (R:NormalOdd666 K) (D:OddSixAxes666 R) (j:Fin 2):
    activeSlice R.T.rotate.rotate (Matrix.vecMulVec (basisE (oldAxis j)) (basisE (oppositeAxis j)))∪
      activeSlice R.T.rotate.rotate (Matrix.vecMulVec (basisE (oldAxis j)) (basisE 2)) ⊆
        oddBetaWord666 R.T j∪oddSetsB j∪{oddBsolo666 (flipOld666 j),oddCsolo666 (flipOld666 j)}:=by
  intro i hi
  rw [R.Beq] at hi
  rcases Finset.mem_union.mp hi with hB|hnew
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ hB)
  · have hn:oddBetaRow666 R.T i (oldAxis j)≠0:=by
      have hh:R.T.beta (Matrix.vecMulVec (basisE (oldAxis j)) (basisE 2)) i≠0:=by
        change R.T.rotate.rotate.gamma (Matrix.vecMulVec (basisE (oldAxis j)) (basisE 2)) i≠0
        simpa [activeSlice] using hnew
      rwa [beta_old_test666] at hh
    rcases known_B_word_cover666 j i with hN|hA|hB|hC|hother|hCsolo
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hN,hn⟩))
    · exact False.elim (hn (by rw [oddBetaRow666,(D.Vrow i).mpr hA];rfl))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hB)
    · exact False.elim (hn (oldC_beta_zero666 R j j i hC rfl))
    · exact Finset.mem_union_right _ (Finset.mem_insert.mpr (Or.inl hother))
    · exact Finset.mem_union_right _ (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hCsolo)))


#print axioms old_B_two_support_subset666
end M3Odd222
