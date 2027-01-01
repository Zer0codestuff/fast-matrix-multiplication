import RegularI5SemiCommonImage
import RegularI5InactiveTwoProbe
import RegularStationPairProbeSource
/-! Full common-image row-plane saturation and literal annihilation
at inactive labels, from genuine partial input injectivity and the
preselected finite station-pair plane avoidance. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem semi_common_image_full_rows
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) (heta:eta≠0)
    (G:Finset I) (hB:Function.Injective (partialBetaLin T G)) (w:partialSecondConductor T eta G)
    (hInj:Function.Injective (PartialRepInU T eta G hB w)) (b:Fin 3→K) (hb:b≠0)
    (hImage:∀ u:Fin 3→K,u 2=0→(PartialRep T eta G hB u w).val∈pointBank b):
    ∀ r:Fin 3→K,dotProduct r eta=0→∃ u:Fin 3→K,u 2=0∧(PartialRep T eta G hB u w).val=Matrix.vecMulVec b r:=by
  let H:=(dotLin (unitVec (K:=K) 2)).ker
  let B:=((rightApply (S:=Fin 3) eta).ker).subtype.comp (PartialRepInU T eta G hB w)
  let F:=B.domRestrict H
  have hH(u:H):u.val 2=0:=by
    simpa [unitVec,dotProduct_single_one] using (show dotProduct (unitVec 2) u.val=0 from u.property)
  have hi:Function.Injective F:=Subtype.val_injective.comp (hInj.comp Subtype.val_injective)
  have hle:F.range≤pureStationPlane eta b:=by
    rintro _ ⟨u,rfl⟩
    obtain ⟨r,hr⟩:=pointBank_outer_exists b (B u.val) (hImage u.val (hH u))
    have hZ:(B u.val).mulVec eta=0:=partialRep_input_zero T eta G hB u.val w
    rw [hr,Matrix.vecMulVec_mulVec,op_smul_eq_smul] at hZ
    have hrEta:dotProduct r eta=0:=(smul_eq_zero.mp hZ).resolve_right hb
    exact ⟨r,by apply LinearMap.mem_ker.mpr;change dotProduct eta r=0;rw [dotProduct_comm];exact hrEta,hr.symm⟩
  have hEq:F.range=pureStationPlane eta b:=Submodule.eq_of_le_of_finrank_le hle (by
    rw [pureStationPlane_finrank eta b heta hb,LinearMap.finrank_range_of_inj hi,dotLin_kernel_finrank_two _ (unitVec_nonzero 2)])
  intro r hr
  have hR:Matrix.vecMulVec b r∈pureStationPlane eta b:=⟨r,by apply LinearMap.mem_ker.mpr;change dotProduct eta r=0;rw [dotProduct_comm];exact hr,rfl⟩
  rw [←hEq] at hR
  obtain ⟨u,hu⟩:=hR
  exact ⟨u.val,hH u,hu⟩

theorem inactive_word_ann_common_image
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta b:Fin 3→K)
    (G:Finset I) (hB:Function.Injective (partialBetaLin T G)) (w:partialSecondConductor T eta G)
    (hFull:∀ r:Fin 3→K,dotProduct r eta=0→∃ u:Fin 3→K,u 2=0∧(PartialRep T eta G hB u w).val=Matrix.vecMulVec b r)
    (i:G) (hi:w.val i=0):
    (T.V i.val).mulVec b∈K∙eta:=by
  rw [←laneAnnihilator_twice (K∙eta)]
  apply (Submodule.mem_dualAnnihilator (dotLin ((T.V i.val).mulVec b))).mpr
  intro r hr
  have he:dotProduct r eta=0:=(Submodule.mem_dualAnnihilator (dotLin r)).mp hr eta (Submodule.mem_span_singleton_self eta)
  obtain ⟨u,hu,hEq⟩:=hFull r he
  have hz:=partialRep_beta T eta G hB u w i
  rw [hEq,hi,mul_zero] at hz
  change dotProduct ((T.V i.val).mulVec b) r=0
  rw [dotProduct_comm]
  change Matrix.trace (Matrix.vecMulVec b r*T.V i.val)=0 at hz
  rw [Matrix.trace_mul_comm] at hz
  change tracePairLin (T.V i.val) (Matrix.vecMulVec b r)=0 at hz
  rwa [tracePairLin_outer,←Matrix.dotProduct_mulVec] at hz

theorem common_image_station_lift
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta a k b d:Fin 3→K)
    (heta:eta≠0) (hd:d∉K∙eta) (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (w:partialSecondConductor T eta G) (j:I)
    (hFull:∀ r:Fin 3→K,dotProduct r eta=0→∃ u:Fin 3→K,u 2=0∧(PartialRep T eta G hB u w).val=Matrix.vecMulVec b r)
    (hStation:∀ u:Fin 3→K,((PartialRep T eta G hB u w).val.mulVec d)∈(K∙k)⊔(K∙(T.W j).mulVec a)):
    b∈(K∙(T.W j).mulVec a)⊔(K∙k):=by
  obtain ⟨r0,r,hr00,hr01,hr0,hr1⟩:=dual_probes_of_nonprop eta d heta hd
  obtain ⟨u,hu,hEq⟩:=hFull r hr0
  have hh:=hStation u
  rw [hEq,Matrix.vecMulVec_mulVec,hr1,op_smul_eq_smul,one_smul,sup_comm] at hh
  exact hh

#print axioms semi_common_image_full_rows
#print axioms inactive_word_ann_common_image
#print axioms common_image_station_lift
end M3Atoms
