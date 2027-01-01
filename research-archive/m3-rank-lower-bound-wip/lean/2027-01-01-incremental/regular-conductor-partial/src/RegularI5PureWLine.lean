import RegularI5ExactSeven
import RegularCommonZeroLinear
/-! The pure-group tester lifts to v⊗w with w not proportional to
the distinguished mask. Evaluating the native product at B=k⊗s
isolates a nonzero pure k⊗w inside the W bank of ACTIVE group
members, even if an inactive label may occur in the tester support. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem I5_pure_group_has_W_line
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (G J:Finset I) (hJG:J⊆G) (k v f u:Fin 3→K)
    (hk:k≠0) (hv:v≠0) (hf:dotProduct f v≠0) (hu:u≠0)
    (hV:∀ i∉G,(T.V i).mulVec k=0) (hU:∀ i∉G,Matrix.vecMul k (T.U i)=0)
    (hDir:∀ i∈J,(T.V i).mulVec k∈K∙v)
    (hBU:∀ i∈G,(T.V i).mulVec k∈K∙v→T.beta (Matrix.vecMulVec u f) i=0)
    (hDim:Module.finrank K (retainedAlphaSupport T G (J∪inactiveLiteralLabels T G k))=1):
    ∃ w:Fin 3→K,w∉K∙k∧Matrix.vecMulVec k w∈labelSpan (K:=K) T.W J:=by
  classical
  let Z:=inactiveLiteralLabels T G k
  let L:=J∪Z
  let E:=retainedAlphaSupport T G L
  have hZG:Z⊆G:=by unfold Z inactiveLiteralLabels;exact Finset.filter_subset _ _
  have hLG:L⊆G:=Finset.union_subset hJG hZG
  have hZ(i:I)(hi:i∈Z):(T.V i).mulVec k=0:=(Finset.mem_filter.mp hi).2
  have hDirL(i:I)(hi:i∈L):(T.V i).mulVec k∈K∙v:=by
    rcases Finset.mem_union.mp hi with hi|hi
    · exact hDir i hi
    · rw [hZ i hi];exact Submodule.zero_mem _
  have hP:E≤pointBank v:=retainedAlphaSupport_pointBank_of_right_line h G L hLG k v hk hV hDirL
  have hE:E≠⊥:=by intro he;change Module.finrank K E=1 at hDim;rw [he,finrank_bot] at hDim;omega
  obtain ⟨A,hA,hA0⟩:=(Submodule.ne_bot_iff _).mp hE
  obtain ⟨w,hw⟩:=pointBank_outer_exists v A (hP hA)
  have hw0:w≠0:=fun he=>hA0 (by rw [hw,he,Matrix.vecMulVec_zero])
  have hwk:w∉K∙k:=by
    intro he
    obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp he
    have hOutside(i:I)(hi:i∉G):T.alpha A i=0:=by
      rw [hw,alpha_outer_eval,←ht,Matrix.smul_vecMul,hU i hi,smul_zero,zero_dotProduct]
    let B:=Matrix.vecMulVec u f
    have hBA:B*A=0:=by
      rw [←h.mul_eq A B]
      apply Finset.sum_eq_zero
      intro i hi
      by_cases hg:i∈G
      · by_cases hL:i∈L
        · rw [show T.beta B i=0 from hBU i hg (hDirL i hL),mul_zero,zero_smul]
        · rw [(retainedAlphaSupport_iff T G L hLG A).mp hA i hg hL,zero_mul,zero_smul]
      · rw [hOutside i hg,zero_mul,zero_smul]
    rw [hw,Matrix.vecMulVec_mul_vecMulVec,Matrix.vecMulVec_smul] at hBA
    exact outer_row_vec_ne_zero u w hu hw0 ((smul_eq_zero.mp hBA).resolve_left hf)
  obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord hv
  let s:Fin 3→K:=Pi.single p (v p)⁻¹
  have hs:dotProduct s v=1:=by simp [s,single_dotProduct,inv_mul_cancel₀ hp]
  have hh:=literal_alpha_native_outer h G k s hV A
  have hSum:Matrix.vecMulVec k (Matrix.vecMul s A)∈labelSpan (K:=K) T.W J:=by
    rw [←hh]
    apply Submodule.sum_mem
    intro i hi
    by_cases hj:i.val∈J
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i.val,hj⟩,rfl⟩)
    · by_cases hz:i.val∈Z
      · rw [hZ i.val hz,dotProduct_zero,mul_zero,zero_smul];exact Submodule.zero_mem _
      · have hn:i.val∉L:=fun he=> (Finset.mem_union.mp he).elim hj hz
        rw [(retainedAlphaSupport_iff T G L hLG A).mp hA i.val i.property hn,zero_mul,zero_smul]
        exact Submodule.zero_mem _
  rw [hw,Matrix.vecMul_vecMulVec,hs,one_smul] at hSum
  exact ⟨w,hwk,hSum⟩

#print axioms I5_pure_group_has_W_line
end M3Atoms
