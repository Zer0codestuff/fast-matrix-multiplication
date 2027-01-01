import RegularStationResponsePlane
/-! Choose the nonzero partial word vanishing on the exceptional
right ruling. All retained native products with a test a⊗r for
r annihilating the special column vanish. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem partialRep_word_input_injective
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta k:Fin 3→K) (G:Finset I)
    (hB:Function.Injective (partialBetaLin T G)) (w:partialSecondConductor T eta G) (hw:w≠0)
    (hnz : ∀ u : Fin 3→K,u≠0→∀ B : Matrix (Fin 3) (Fin 3) K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (hm:∀ i∈G,T.maskLin eta k i≠0)
    (hzero:∀ i∉G,T.beta (PartialRep T eta G hB k w).val i=0) :
    Function.Injective (PartialRepInU T eta G hB w) :=by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro u hu
  by_contra hu0
  have hB0:(PartialRep T eta G hB k w).val=0:=by
    apply hnz u hu0
    intro i
    by_cases hi:i∈G
    · have hp:=partialRep_beta T eta G hB u w ⟨i,hi⟩
      have hz:(PartialRep T eta G hB u w).val=0:=congrArg Subtype.val (LinearMap.mem_ker.mp hu)
      rw [hz,show T.beta 0 i=0 by simp [MatrixTape.beta,MatrixTape.gamma]] at hp
      rw [partialRep_beta T eta G hB k w ⟨i,hi⟩]
      change T.maskLin eta u i*(T.maskLin eta k i*w.val ⟨i,hi⟩)=0
      rw [mul_left_comm,hp.symm,mul_zero]
    · rw [hzero i hi,mul_zero]
  apply hw
  apply partialRep_injective_at_mask T eta G hB k hm
  apply Subtype.ext
  rw [map_zero]
  exact hB0

def rulingWord
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) (G:Finset I)
    (wf wg:partialSecondConductor T eta G) (b0:Fin 2→K) : partialSecondConductor T eta G := b0 1•wf-b0 0•wg

theorem rulingWord_eval_zero
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) (G:Finset I)
    (wf wg:partialSecondConductor T eta G) (b0:Fin 2→K) (i:G)
    (hi:partialWordVector T eta G wf wg i∈K∙b0) : (rulingWord T eta G wf wg b0).val i=0 := by
  obtain ⟨s,hs⟩:=Submodule.mem_span_singleton.mp hi
  have h0:=congrFun hs 0
  have h1:=congrFun hs 1
  change s*b0 0=wf.val i at h0
  change s*b0 1=wg.val i at h1
  change b0 1*wf.val i-b0 0*wg.val i=0
  rw [←h0,←h1];ring

theorem RegularResponseRows.rulingWord_nonzero
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h : T.BrentExact}
    {eta : Fin 3→K} {z : T.secondZ eta} {A B : Matrix (Fin 3) (Fin 3) K}
    (c : RegularResponseRows h eta z A B) (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (k:Fin 3→K) (hk:k≠0) (wf wg:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB k wf).val=Matrix.vecMulVec k c.f)
    (hg:(PartialRep T eta G hB k wg).val=Matrix.vecMulVec k c.g)
    (b0:Fin 2→K) (hb0:b0≠0) : rulingWord T eta G wf wg b0≠0:=by
  intro he
  have hh:=congrArg (fun w:partialSecondConductor T eta G=>(PartialRep T eta G hB k w).val) he
  change (PartialRep T eta G hB k (b0 1•wf-b0 0•wg)).val=(PartialRep T eta G hB k 0).val at hh
  rw [map_zero] at hh
  rw [map_sub,map_smul,map_smul] at hh
  change b0 1•(PartialRep T eta G hB k wf).val-b0 0•(PartialRep T eta G hB k wg).val=0 at hh
  rw [hf,hg] at hh
  have h0:=congrArg (fun M:Matrix (Fin 3) (Fin 3) K=>M.mulVec c.theta0) hh
  have h1:=congrArg (fun M:Matrix (Fin 3) (Fin 3) K=>M.mulVec c.theta1) hh
  simp only [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.vecMulVec_mulVec,c.hf0,c.hf1,c.hg0,c.hg1,
    op_smul_eq_smul,one_smul,zero_smul,smul_zero,sub_zero,zero_sub,Matrix.zero_mulVec] at h0 h1
  have hz0:b0 0=0:=(smul_eq_zero.mp (neg_eq_zero.mp h1)).resolve_right hk
  have hz1:b0 1=0:=(smul_eq_zero.mp h0).resolve_right hk
  exact hb0 (by funext i;fin_cases i <;> simp [hz0,hz1])

theorem gamma_zero_of_Wa_line
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (a r k:Fin 3→K) (i:I)
    (hr:dotProduct r k=0) (hi:(T.W i).mulVec a∈K∙k) : T.gamma (Matrix.vecMulVec a r) i=0:=by
  obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hi
  change Matrix.trace (Matrix.vecMulVec a r*T.W i)=0
  rw [Matrix.trace_mul_comm]
  change tracePairLin (T.W i) (Matrix.vecMulVec a r)=0
  rw [tracePairLin_outer,←Matrix.dotProduct_mulVec,←ht,dotProduct_smul,hr,smul_zero]

theorem rulingWord_retained_zero
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) (G:Finset I)
    (hB:Function.Injective (partialBetaLin T G)) (a k:Fin 3→K)
    (wf wg:partialSecondConductor T eta G) (b0:Fin 2→K)
    (hR:∀ i:G,(T.W i.val).mulVec a∈K∙k∨partialWordVector T eta G wf wg i∈K∙b0) :
    ∀ u r:Fin 3→K,dotProduct r k=0→∀ i∈G,T.gamma (Matrix.vecMulVec a r) i*T.beta (PartialRep T eta G hB u (rulingWord T eta G wf wg b0)).val i=0:=by
  intro u r hr i hi
  rcases hR ⟨i,hi⟩ with hl|hb
  · rw [gamma_zero_of_Wa_line T a r k i hr hl,zero_mul]
  · rw [partialRep_beta T eta G hB u _ ⟨i,hi⟩,rulingWord_eval_zero T eta G wf wg b0 ⟨i,hi⟩ hb,mul_zero,mul_zero]

#print axioms partialRep_word_input_injective
#print axioms RegularResponseRows.rulingWord_nonzero
#print axioms rulingWord_retained_zero
end M3Atoms
