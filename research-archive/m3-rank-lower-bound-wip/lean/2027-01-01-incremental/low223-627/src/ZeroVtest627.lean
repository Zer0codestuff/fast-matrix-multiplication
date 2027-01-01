import SingleProbe627
/-! Transposed/cyclic both-zero normal test at the B station. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K]

theorem zero_Vtest_impossible627 {T:Tape730 (K:=K)} (P:ExactTable627 T)
    (t:Vec3 K) (ht:t≠0) (h7:P.p.z7=0) (h10:P.p.z10=0)
    (hB:Matrix.vecMulVec t vec2∈testSpace T.rotate.rotate assigned627):False:=by
  classical
  let B:=Matrix.vecMulVec t vec2
  let beta:=T.rotate.alpha B
  have hzero:∀i∉({8,9,10,11,12}:Finset (Fin 21)),beta i=0:=by
    intro i hi
    by_cases hunk:13≤ i.val
    · exact hB i (by simp [assigned627];omega)
    · have hcase:i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6∨i=7:=by
        have hknown:i.val<13:=by omega
        simp at hi
        omega
      rcases hcase with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp only [beta,B,MatrixTape.alpha,MatrixTape.rotate,MatrixTape.gamma] <;> rw [P.V _ (by decide)] <;>
        simp [Vtable627,Matrix.vecMulVec_apply,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three,
          vec0,vec1,vec2,vecJ,h7,h10]
  have h8:beta 8=0:=by
    apply single_probe_zero627 P.exact.rotate B 8 0 1 0 1 (by simp)
    · intro i hi
      by_cases hg:i∈({8,9,10,11,12}:Finset (Fin 21))
      · simp at hg
        rcases hg with rfl|rfl|rfl|rfl|rfl
        · exact False.elim (hi rfl)
        all_goals change T.rotate.alpha B _*T.W _ 0 1*T.U _ 0 1=0
        all_goals rw [P.U _ (by decide)]
        all_goals simp [Utable627,Matrix.vecMulVec_apply,vec0,vec1,vec2,h7,h10]
      · simp [show T.rotate.alpha B i=0 from hzero i hg]
    · change T.W 8 0 1≠0
      rw [P.W _ (by decide)];simp [Wtable627,Matrix.vecMulVec_apply,vec0,vec1]
    · change T.U 8 0 1≠0
      rw [P.U _ (by decide)];simp [Utable627,Matrix.vecMulVec_apply,vec1]
  have h9:beta 9=0:=by
    apply single_probe_zero627 P.exact.rotate B 9 1 2 0 0 (by simp)
    · intro i hi
      by_cases hg:i∈({8,9,10,11,12}:Finset (Fin 21))
      · simp at hg
        rcases hg with rfl|rfl|rfl|rfl|rfl
        · simp [show T.rotate.alpha B 8=0 from h8]
        · exact False.elim (hi rfl)
        all_goals change T.rotate.alpha B _*T.W _ 1 2*T.U _ 0 0=0
        all_goals rw [P.U _ (by decide)]
        all_goals simp [Utable627,Matrix.vecMulVec_apply,vec0,vec1,vec2,h7,h10]
      · simp [show T.rotate.alpha B i=0 from hzero i hg]
    · change T.W 9 1 2≠0
      rw [P.W _ (by decide)];simp [Wtable627,Matrix.vecMulVec_apply,vec1,vec2]
    · change T.U 9 0 0≠0
      rw [P.U _ (by decide)];simp [Utable627,Matrix.vecMulVec_apply,vec0]
  have hS:activeSlice T.rotate.rotate B⊆({10,11,12}:Finset (Fin 21)):=by
    intro i hi
    by_contra hnot
    have hz:T.rotate.alpha B i≠0:=by simpa only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and,MatrixTape.alpha] using hi
    by_cases h8':i=8
    · exact hz (by simpa [h8'] using h8)
    by_cases h9':i=9
    · exact hz (by simpa [h9'] using h9)
    apply hz
    apply hzero
    simp at hnot ⊢
    tauto
  have hc:=rankOne_new_of_contained627 P.exact.rotate.rotate t vec2 ht frame_vec2_ne730 _ (by decide) hS
  have hn:¬({10,11,12}:Finset (Fin 21))=B0set627 ∧ ¬({10,11,12}:Finset (Fin 21))=B1set627:=by decide
  rcases P.stations.allB _ hc with h|h
  · exact hn.1 h
  · exact hn.2 h

#print axioms zero_Vtest_impossible627
end M3Low627
