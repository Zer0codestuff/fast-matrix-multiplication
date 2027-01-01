import SingleProbe627
/-! The both-zero parameter branch of the U normal test yields
a genuinely new atom by native singleton selection. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K]

theorem zero_Utest_impossible627 {T:Tape730 (K:=K)} (P:ExactTable627 T)
    (p:Vec3 K) (hp:p≠0) (h5:P.p.z5=0) (h8:P.p.z8=0)
    (hA:Matrix.vecMulVec vec2 p∈testSpace T.rotate assigned627):False:=by
  classical
  let A:=Matrix.vecMulVec vec2 p
  let alpha:=T.alpha A
  have hzero:∀i∉({6,7,10,11,12}:Finset (Fin 21)),alpha i=0:=by
    intro i hi
    by_cases hunk:13≤ i.val
    · exact hA i (by simp [assigned627];omega)
    · have hcase:i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=8∨i=9:=by
        have hknown:i.val<13:=by omega
        simp at hi
        omega
      rcases hcase with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp only [alpha,A,MatrixTape.alpha,MatrixTape.gamma,MatrixTape.rotate] <;> rw [P.U _ (by decide)] <;>
        simp [Utable627,Matrix.vecMulVec_apply,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three,
          vec0,vec1,vec2,h5,h8]
  have h6:alpha 6=0:=by
    apply single_probe_zero627 P.exact A 6 0 2 1 0 (by simp [A,Matrix.vecMulVec_apply,vec2])
    · intro i hi
      by_cases hg:i∈({6,7,10,11,12}:Finset (Fin 21))
      · simp at hg
        rcases hg with rfl|rfl|rfl|rfl|rfl
        · exact False.elim (hi rfl)
        all_goals rw [P.V _ (by decide)]
        all_goals simp [Vtable627,Matrix.vecMulVec_apply,vec0,vec1,vec2,vecJ,h5,h8]
      · simp [show T.alpha A i=0 from hzero i hg]
    · rw [P.V _ (by decide)];simp [Vtable627,Matrix.vecMulVec_apply,vec0]
    · rw [P.W _ (by decide)];simp [Wtable627,Matrix.vecMulVec_apply,p0_627]
  have h7:alpha 7=0:=by
    apply single_probe_zero627 P.exact A 7 1 2 0 0 (by simp [A,Matrix.vecMulVec_apply,vec2])
    · intro i hi
      by_cases hg:i∈({6,7,10,11,12}:Finset (Fin 21))
      · simp at hg
        rcases hg with rfl|rfl|rfl|rfl|rfl
        · simp [show T.alpha A 6=0 from h6]
        · exact False.elim (hi rfl)
        all_goals rw [P.V _ (by decide)]
        all_goals simp [Vtable627,Matrix.vecMulVec_apply,vec0,vec1,vec2,vecJ,h5,h8]
      · simp [show T.alpha A i=0 from hzero i hg]
    · rw [P.V _ (by decide)];simp [Vtable627,Matrix.vecMulVec_apply,vec1]
    · rw [P.W _ (by decide)];simp [Wtable627,Matrix.vecMulVec_apply,p1_627]
  have hS:activeSlice T.rotate A⊆({10,11,12}:Finset (Fin 21)):=by
    intro i hi
    by_contra hnot
    have hz:T.alpha A i≠0:=by simpa only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and,MatrixTape.alpha] using hi
    by_cases h6':i=6
    · exact hz (by simpa [h6'] using h6)
    by_cases h7':i=7
    · exact hz (by simpa [h7'] using h7)
    apply hz
    apply hzero
    simp at hnot ⊢
    tauto
  have hc:=rankOne_new_of_contained627 P.exact.rotate vec2 p frame_vec2_ne730 hp _ (by decide) hS
  have hn:¬({10,11,12}:Finset (Fin 21))=A0set627 ∧ ¬({10,11,12}:Finset (Fin 21))=A1set627:=by decide
  rcases P.stations.allA _ hc with h|h
  · exact hn.1 h
  · exact hn.2 h

#print axioms zero_Utest_impossible627
end M3Low627
