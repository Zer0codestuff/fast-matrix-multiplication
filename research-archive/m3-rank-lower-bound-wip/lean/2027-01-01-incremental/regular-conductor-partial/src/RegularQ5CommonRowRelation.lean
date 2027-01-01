import RegularQ5RankTwo
import RegularPartialProduct
/-! The five-dimensional partial product admits a nonzero relation
between the two physical word responses. Genuine partial zero-free
forces its input vectors independent. In both regular gauges the
relations automatically have a single common physical row. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

noncomputable def partialTwoWordDifference
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) (G:Finset I)
    (hB:Function.Injective (partialBetaLin T G)) (x y:partialSecondConductor T eta G) :
    ((Fin 3→K)×(Fin 3→K))→ₗ[K]Matrix (Fin 3) (Fin 3) K :=
  (((rightApply (S:=Fin 3) eta).ker).subtype.comp (PartialRepInU T eta G hB x)).comp (LinearMap.fst K _ _)-
  (((rightApply (S:=Fin 3) eta).ker).subtype.comp (PartialRepInU T eta G hB y)).comp (LinearMap.snd K _ _)

theorem partial_two_word_nonzero_relation
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) (G:Finset I)
    (hB:Function.Injective (partialBetaLin T G)) (x y:partialSecondConductor T eta G)
    (hQ:Module.finrank K (partialResponseSpace T eta G hB)≤5) :
    ∃ uv:(Fin 3→K)×(Fin 3→K),uv≠0∧(PartialRep T eta G hB uv.1 x).val=(PartialRep T eta G hB uv.2 y).val:=by
  let F:=partialTwoWordDifference T eta G hB x y
  have hle:F.range≤partialResponseSpace T eta G hB:=by
    rintro _ ⟨uv,rfl⟩
    change (PartialRep T eta G hB uv.1 x).val-(PartialRep T eta G hB uv.2 y).val∈_
    exact Submodule.sub_mem _ (partialResponse_mem T eta G hB uv.1 x) (partialResponse_mem T eta G hB uv.2 y)
  have hd:=(Submodule.finrank_mono hle).trans hQ
  have hdim:=F.finrank_range_add_finrank_ker
  rw [Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hdim
  have hne:F.ker≠⊥:=by intro hz;rw [hz,finrank_bot] at hdim;omega
  obtain ⟨uv,huv,huv0⟩:=(Submodule.ne_bot_iff _).mp hne
  have hh:=LinearMap.mem_ker.mp huv
  change (PartialRep T eta G hB uv.1 x).val-(PartialRep T eta G hB uv.2 y).val=0 at hh
  exact ⟨uv,huv0,sub_eq_zero.mp hh⟩

theorem partial_two_word_inputs_nonprop
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) (G:Finset I)
    (hB:Function.Injective (partialBetaLin T G)) (x y:partialSecondConductor T eta G)
    (hx:x≠0) (hy:y≠0) (hxy:x∉K∙y)
    (hinj:∀ w:partialSecondConductor T eta G,w≠0→Function.Injective (PartialRepInU T eta G hB w))
    (uv:(Fin 3→K)×(Fin 3→K)) (huv:uv≠0)
    (hRel:(PartialRep T eta G hB uv.1 x).val=(PartialRep T eta G hB uv.2 y).val) :
    uv.1≠0∧uv.2∉K∙uv.1:=by
  have h0:uv.1≠0:=by
    intro hz
    have hh:uv.2=0:=by
      apply hinj y hy
      apply Subtype.ext
      rw [map_zero]
      rw [hz] at hRel
      change (((PartialRepInU T eta G hB x) 0).val)=(PartialRep T eta G hB uv.2 y).val at hRel
      rw [map_zero] at hRel
      exact hRel.symm
    exact huv (Prod.ext hz hh)
  refine ⟨h0,?_⟩
  intro hp
  obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hp
  let w:=x-t•y
  have hw:w≠0:=fun he=>hxy (Submodule.mem_span_singleton.mpr ⟨t,(sub_eq_zero.mp he).symm⟩)
  apply h0
  apply hinj w hw
  apply Subtype.ext
  rw [map_zero]
  change (PartialRep T eta G hB uv.1 (x-t•y)).val=0
  rw [map_sub,map_smul]
  change (PartialRep T eta G hB uv.1 x).val-t•(PartialRep T eta G hB uv.1 y).val=0
  rw [hRel,←ht]
  change ((PartialRepInU T eta G hB y) (t•uv.1)).val-t•((PartialRepInU T eta G hB y) uv.1).val=0
  rw [map_smul]
  change t•((PartialRepInU T eta G hB y) uv.1).val-t•((PartialRepInU T eta G hB y) uv.1).val=0
  exact sub_self _

theorem RegularResponseRows.partial_words_nonprop
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h : T.BrentExact}
    {eta : Fin 3→K} {z : T.secondZ eta} {A B : Matrix (Fin 3) (Fin 3) K}
    (c : RegularResponseRows h eta z A B) (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (k:Fin 3→K) (hk:k≠0) (wf wg:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB k wf).val=Matrix.vecMulVec k c.f)
    (hg:(PartialRep T eta G hB k wg).val=Matrix.vecMulVec k c.g) :
    wf≠0∧wg≠0∧wf∉K∙wg∧wg∉K∙wf:=by
  have h0:wf≠0:=by
    intro hz
    rw [hz,map_zero] at hf
    have he:=congrArg (fun M:Matrix (Fin 3) (Fin 3) K=>M.mulVec c.theta0) hf
    rw [Matrix.vecMulVec_mulVec,c.hf0,op_smul_eq_smul,one_smul] at he
    exact hk (by simpa using he.symm)
  have h1:wg≠0:=by
    intro hz
    rw [hz,map_zero] at hg
    have he:=congrArg (fun M:Matrix (Fin 3) (Fin 3) K=>M.mulVec c.theta1) hg
    rw [Matrix.vecMulVec_mulVec,c.hg1,op_smul_eq_smul,one_smul] at he
    exact hk (by simpa using he.symm)
  have hnon:wf∉K∙wg:=by
    intro hh
    obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hh
    rw [←ht,map_smul] at hf
    change t•(PartialRep T eta G hB k wg).val=Matrix.vecMulVec k c.f at hf
    rw [hg] at hf
    have he:=congrArg (fun M:Matrix (Fin 3) (Fin 3) K=>M.mulVec c.theta0) hf
    rw [Matrix.smul_mulVec,Matrix.vecMulVec_mulVec,c.hg0,op_smul_eq_smul,zero_smul,smul_zero,Matrix.vecMulVec_mulVec,c.hf0,op_smul_eq_smul,one_smul] at he
    exact hk he.symm
  refine ⟨h0,h1,hnon,?_⟩
  intro hh
  obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hh
  have ht0:t≠0:=by intro he;rw [he,zero_smul] at ht;exact h1 ht.symm
  exact hnon (Submodule.mem_span_singleton.mpr ⟨t⁻¹,by rw [←ht,smul_smul,inv_mul_cancel₀ ht0,one_smul]⟩)

/-- Common-row relation, with both word responses at `u` and the
other response at `v` annihilating the same inner plane. -/
structure RegularCommonRowRelation
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) (G:Finset I)
    (hB:Function.Injective (partialBetaLin T G)) (other original:partialSecondConductor T eta G) (f:Fin 3→K) where
  u:Fin 3→K
  v:Fin 3→K
  hu:u≠0
  hv:v∉K∙u
  hRel:(PartialRep T eta G hB u other).val=(PartialRep T eta G hB v original).val
  hU:(PartialRep T eta G hB u original).val=Matrix.vecMulVec u f
  hV:(PartialRep T eta G hB v original).val=Matrix.vecMulVec v f

#print axioms partial_two_word_nonzero_relation
#print axioms partial_two_word_inputs_nonprop
#print axioms RegularResponseRows.partial_words_nonprop
end M3Atoms
