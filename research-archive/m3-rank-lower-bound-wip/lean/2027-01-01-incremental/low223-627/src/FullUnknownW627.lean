import UnknownNormal627
/-! Full W bank from arbitrary native dyad products in the old
AB common annihilator. Exactly three C-only outputs remain
in addition to the eight unknown labels. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K]

theorem full_unknown_W627 {T:Tape730 (K:=K)} (P:ExactTable627 T):
    6≤ Module.finrank K (labelSpan (K:=K) T.W unknown627):=by
  classical
  let G:=unknown627∪({10,11,12}:Finset (Fin 21))
  let L:=labelSpan (K:=K) T.W G
  have hspan:L=⊤:=by
    apply top_unique
    intro M hM
    have hdyad (t p:Vec3 K):Matrix.vecMulVec t p∈L:=by
      let A:=Matrix.vecMulVec vec2 p
      let B:=Matrix.vecMulVec t vec2
      have hh:=P.exact.mul_eq A B
      have hp:B*A=Matrix.vecMulVec t p:=by
        rw [show B=Matrix.vecMulVec t vec2 from rfl,show A=Matrix.vecMulVec vec2 p from rfl,Matrix.vecMulVec_mul_vecMulVec]
        simp [dotProduct,Fin.sum_univ_three,vec2]
      rw [hp] at hh
      rw [←hh]
      apply Submodule.sum_mem
      intro i hi
      by_cases hg:i∈G
      · exact L.smul_mem _ (Submodule.subset_span ⟨⟨i,hg⟩,rfl⟩)
      · have hz:i.val<10:=by
          simp [G,mem_unknown627] at hg
          omega
        have hcase:i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6∨i=7∨i=8∨i=9:=by omega
        have he:T.alpha A i*T.beta B i=0:=by
          rcases hcase with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
          all_goals first
          | apply mul_eq_zero.mpr;left
            simp only [MatrixTape.alpha,MatrixTape.gamma,MatrixTape.rotate,A]
            rw [P.U _ (by decide)]
            simp [Utable627,Matrix.vecMulVec_apply,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three,vec0,vec1,vec2] <;> done
          | apply mul_eq_zero.mpr;right
            simp only [MatrixTape.beta,MatrixTape.gamma,MatrixTape.rotate,B]
            rw [P.V _ (by decide)]
            simp [Vtable627,Matrix.vecMulVec_apply,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three,vec0,vec1,vec2,vecJ]
        rw [he,zero_smul]
        exact L.zero_mem
    have he:M=∑i:Fin 3,Matrix.vecMulVec (Pi.single i (1:K)) (fun j=>M i j):=by
      ext i j
      simp [Matrix.vecMulVec_apply,Pi.single_apply,ite_mul]
    rw [he]
    exact Submodule.sum_mem _ (fun i hi=>hdyad _ _)
  have he:labelSpan (K:=K) T.W unknown627⊔labelSpan (K:=K) T.W ({10,11,12}:Finset (Fin 21))=⊤:=by
    rw [←labelSpan_union]
    exact hspan
  have hd:=Submodule.finrank_sup_add_finrank_inf_eq (labelSpan (K:=K) T.W unknown627)
    (labelSpan (K:=K) T.W ({10,11,12}:Finset (Fin 21)))
  rw [he,finrank_top,Module.finrank_matrix,Module.finrank_self,Fintype.card_fin] at hd
  have h3:=finrank_range_le_card (R:=K) (fun j:{i // i∈({10,11,12}:Finset (Fin 21))}=>T.W j.val)
  rw [Fintype.card_coe] at h3
  have hs:Module.finrank K (labelSpan (K:=K) T.W ({10,11,12}:Finset (Fin 21)))≤3:=by
    exact h3.trans (by decide)
  omega

#print axioms full_unknown_W627
end M3Low627
