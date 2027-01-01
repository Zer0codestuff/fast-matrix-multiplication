import RegularQ5CommonLeft
import RegularQ5GroupClosure
/-! Lift the projected common-left case to the actual q5 native
one-extra obstruction, including inactive retained labels. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I : Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem inactive_beta_zero_on_partial_space
    (T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) (G:Finset I)
    (hB:Function.Injective (partialBetaLin T G)) (wf wg:partialSecondConductor T eta G)
    (hframe:∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•wf+y•wg)
    (i:G) (hz:partialWordVector T eta G wf wg i=0) :
    ∀ B∈partialResponseSpace T eta G hB,T.beta B i.val=0 := by
  have hf:wf.val i=0:=congrFun hz 0
  have hg:wg.val i=0:=congrFun hz 1
  have hzero (w:partialSecondConductor T eta G):w.val i=0:=by
    obtain ⟨x,y,rfl⟩:=hframe w
    simp [hf,hg]
  let L:=(LinearMap.proj i.val).comp T.betaLin
  have hle:partialResponseSpace T eta G hB≤L.ker:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨u,w⟩,rfl⟩
    apply LinearMap.mem_ker.mpr
    change T.beta (PartialRep T eta G hB u w).val i.val=0
    rw [partialRep_beta,hzero,mul_zero]
  exact fun B hB=>hle hB

theorem native_responder_common_left_forces_special
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (a k l:Fin 3→K) (ha:a≠0) (hk:k≠0) (hl:l≠0)
    (hgroup:∀ i,(T.V i).mulVec k=0∨(T.W i).mulVec a∈K∙l) : K∙l=K∙k:=by
  classical
  obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord ha
  let u:Fin 3→K:=Pi.single j (a j)⁻¹
  let s:Fin 3→K:=unitVec 0
  let A:=Matrix.vecMulVec s u
  let B:=Matrix.vecMulVec k s
  have hu:dotProduct u a=1:=by simp [u,single_dotProduct,inv_mul_cancel₀ hj]
  have hs:dotProduct s s=1:=by simp [s,unitVec,dotProduct_single_one]
  have hBA:(B*A).mulVec a=k:=by
    rw [←Matrix.mulVec_mulVec]
    change (Matrix.vecMulVec k s).mulVec ((Matrix.vecMulVec s u).mulVec a)=k
    have hA:(Matrix.vecMulVec s u).mulVec a=s:=by rw [Matrix.vecMulVec_mulVec,hu,op_smul_eq_smul,one_smul]
    rw [hA,Matrix.vecMulVec_mulVec,hs,op_smul_eq_smul,one_smul]
  have hsum:=congrArg (fun M:Matrix (Fin 3) (Fin 3) K=>M.mulVec a) (h.mul_eq A B)
  change (∑ i,(T.alpha A i*T.beta B i)•T.W i).mulVec a=(B*A).mulVec a at hsum
  rw [Matrix.sum_mulVec,hBA] at hsum
  simp_rw [Matrix.smul_mulVec] at hsum
  have hm:k∈K∙l:=by
    rw [←hsum]
    apply Submodule.sum_mem
    intro i hi
    rcases hgroup i with h0|h1
    · rw [show T.beta B i=dotProduct s ((T.V i).mulVec k) from beta_outer_column_eval T k s i,h0,dotProduct_zero,mul_zero,zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ h1
  symm
  apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hm)
  rw [finrank_span_singleton hk,finrank_span_singleton hl]

theorem RegularResponseRows.q5_I4_projected_common_left_impossible
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h : T.BrentExact}
    {eta : Fin 3→K} {z : T.secondZ eta} {A B : Matrix (Fin 3) (Fin 3) K}
    (c : RegularResponseRows h eta z A B) (heta:eta≠0) (G:Finset I) (hG:(Gᶜ).card=4)
    (hB:Function.Injective (partialBetaLin T G)) (a s kMask k l:Fin 3→K) (ha:a≠0) (hs:s≠0) (hk:k≠0) (hl:l≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ) (hcap:EvalPointCapacity T eta)
    (wf wg:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB kMask wf).val=Matrix.vecMulVec k c.f)
    (hg:(PartialRep T eta G hB kMask wg).val=Matrix.vecMulVec k c.g)
    (hV:∀ i∉G,(T.V i).mulVec k=0)
    (hgen:FixedResponderMomentGeneric T eta a k)
    (hframe:∀ w:partialSecondConductor T eta G,∃ x y:K,w=x•wf+y•wg)
    (hq:Module.finrank K (productSpan (partialMaskBank T eta G) (partialSecondConductor T eta G))=5)
    (hcommon:∀ i:G,partialWordVector T eta G wf wg i≠0→(T.W i.val).mulVec a∈K∙l) : False := by
  classical
  have hnil (i:G) (hz:partialWordVector T eta G wf wg i=0): (T.V i.val).mulVec k=0:=by
    apply c.generic_project_zero_literal heta a k hgen i.val
    rw [←c.partial_special_projective_values G hB kMask k wf wg hf hg i,hz,smul_zero]
  have hgroup:∀ i,(T.V i).mulVec k=0∨(T.W i).mulVec a∈K∙l:=by
    intro i
    by_cases hi:i∈G
    · by_cases hz:partialWordVector T eta G wf wg ⟨i,hi⟩=0
      · exact Or.inl (hnil ⟨i,hi⟩ hz)
      · exact Or.inr (hcommon ⟨i,hi⟩ hz)
    · exact Or.inl (hV i hi)
  have hline:=native_responder_common_left_forces_special h a k l ha hk hl hgroup
  let J0:=activeSlice T (Matrix.vecMulVec a s)
  have hJ0:J0.card=3:=h3
  have hd:(Gᶜ\J0).card=1:=by rw [Finset.card_sdiff_of_subset (show J0⊆Gᶜ from hsub),hG,hJ0]
  obtain ⟨e,he⟩:=Finset.card_eq_one.mp hd
  have heJ:e∈Gᶜ\J0:=by rw [he];simp
  have heG:e∉G:=Finset.mem_compl.mp (Finset.mem_sdiff.mp heJ).1
  have he0:e∉J0:=(Finset.mem_sdiff.mp heJ).2
  have hcover:∀ i∉G,i≠e→i∈J0:=by
    intro i hi hne
    by_contra hn
    have hh:i∈Gᶜ\J0:=Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hi,hn⟩
    rw [he] at hh
    exact hne (Finset.mem_singleton.mp hh)
  have hx:(T.U e).mulVec eta∉K∙a:=by
    intro hx
    have hh:=hcap a ha (insert e J0) (fun i hi=>by
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact hx
      · exact station_eval_point_membership h eta a s ha hs h3 i hi)
    rw [Finset.card_insert_of_notMem he0] at hh
    omega
  have hU:T.U e∉pointBank a:=by
    intro hh
    apply hx
    rw [show (T.U e).mulVec eta=∑ q,eta q•(fun p=>T.U e p q) by funext p;simp [Matrix.mulVec,dotProduct,Finset.sum_apply,mul_comm]]
    exact Submodule.sum_mem _ (fun j hj=>Submodule.smul_mem _ _ (hh j))
  let E:=partialResponseSpace T eta G hB
  have hE:Module.finrank K E=5:=by rw [show E=partialResponseSpace T eta G hB from rfl,partialResponseSpace_finrank,hq]
  apply native_q5_single_extra_common_left h eta a k s heta ha hk E hE (partialResponseSpace_input_zero T eta G hB)
    G J0 e he0 heG hcover (rankOne_support3_transpose_bank h a s ha hs (by simp) h3) hU
  intro B hBE r hr i hi
  by_cases hz:partialWordVector T eta G wf wg ⟨i,hi⟩=0
  · rw [inactive_beta_zero_on_partial_space T eta G hB wf wg hframe ⟨i,hi⟩ hz B hBE,mul_zero]
  · have hh:=hcommon ⟨i,hi⟩ hz
    rw [hline] at hh
    obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hh
    have hγ:T.gamma (Matrix.vecMulVec a r) i=0:=by
      change Matrix.trace (Matrix.vecMulVec a r*T.W i)=0
      rw [Matrix.trace_mul_comm]
      change tracePairLin (T.W i) (Matrix.vecMulVec a r)=0
      rw [tracePairLin_outer,←Matrix.dotProduct_mulVec,←ht,dotProduct_smul,hr,smul_zero]
    rw [hγ,zero_mul]

#print axioms RegularResponseRows.q5_I4_projected_common_left_impossible
end M3Atoms
