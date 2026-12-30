import RegularPivot
import NoQuadraticCertificate
/-! Adjacent graph corrections: their difference is a line, and the
already established rectangle projectivities give a nontrivial quadratic. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor M3Pointcap
variable {K Q S I : Type*} [Field K] [IsAlgClosed K]
variable [Fintype Q] [Fintype S] [Fintype I]
variable [Nonempty Q] [Nonempty S] [DecidableEq I] [DecidableEq Q] [DecidableEq S]

noncomputable def pivotResidual (T : MatrixTape K (Option (Fin 2)) Q S I) (J : Pivot T)
    (eta : Fin 2→K) (i : I) : S→K := ((T.cutFirstLane (pivotCorrection T J)).W i).mulVec eta

def rawDualEval (T : MatrixTape K (Option (Fin 2)) Q S I) (eta : Fin 2→K) (i : I) : Q→K :=
  (barU T i).transpose.mulVec (perp2 eta)

theorem pivotResidual_zero (T : MatrixTape K (Option (Fin 2)) Q S I) (J : Pivot T)
    (eta : Fin 2→K) (i : I) (hi : i∈J.val) : pivotResidual T J eta i=0 := by
  have hh : (T.cutFirstLane (pivotCorrection T J)).W i=0 := by
    ext s p
    have he := congrArg (fun W : Matrix S (Fin 2) K=>W s p) (pivotCorrection_at T J i hi)
    change T.W i s (some p)-pivotCorrection T J (dColumn T i) s p=0
    exact sub_eq_zero.mpr he.symm
  rw [pivotResidual,hh,Matrix.zero_mulVec]

noncomputable def correctionDifference (T : MatrixTape K (Option (Fin 2)) Q S I) (J J' : Pivot T)
    (eta : Fin 2→K) : (S→K)→ₗ[K] (S→K) :=
  (rightApply eta).comp (pivotCorrection T J'-pivotCorrection T J)

theorem residual_difference (T : MatrixTape K (Option (Fin 2)) Q S I) (J J' : Pivot T)
    (eta : Fin 2→K) (i : I) : pivotResidual T J eta i-pivotResidual T J' eta i=
      correctionDifference T J J' eta (dColumn T i) := by
  classical
  funext s
  change (∑ p,(T.W i s (some p)-pivotCorrection T J (dColumn T i) s p)*eta p)-
    (∑ p,(T.W i s (some p)-pivotCorrection T J' (dColumn T i) s p)*eta p)=
      ∑ p,(pivotCorrection T J' (dColumn T i) s p-pivotCorrection T J (dColumn T i) s p)*eta p
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  ring

theorem adjacent_certificate_contradiction
    (T : MatrixTape K (Option (Fin 2)) Q S I) (hs : Fintype.card S=3)
    (J J' : Pivot T) (eta : Fin 2→K)
    (C : RegularPivotCertificate T J eta) (C' : RegularPivotCertificate T J' eta)
    (k l : I) (hk' : k∈pivotRetained T J') (hl : l∈pivotRetained T J)
    (hk0 : pivotResidual T J eta k=0) (hl0 : pivotResidual T J' eta l=0)
    (hz : pivotResidual T J eta l≠0)
    (hb : rawDualEval T eta k∉K ∙ rawDualEval T eta l)
    (hret : ∀ i∈pivotRetained T J,i≠l→i∈pivotRetained T J')
    (hdiff : ∀ i,i∈pivotRetained T J ∨ i=k→
      pivotResidual T J eta i-pivotResidual T J' eta i∈K ∙ pivotResidual T J eta l) : False := by
  classical
  let z := pivotResidual T J eta l
  let A : (S→K)≃ₗ[K] (S→K) := C.phi.symm.trans C'.phi
  let e : I→S→K := fun i=>C.phi (rawDualEval T eta i)
  have hProj (i : ↥(pivotRetained T J)) : pivotResidual T J eta i.val=C.scale i • e i.val := C.projectivity i
  have hProj' (i : ↥(pivotRetained T J')) : pivotResidual T J' eta i.val=C'.scale i • A (e i.val) := by
    have hh := C'.projectivity i
    change _=C'.scale i • C'.phi (C.phi.symm (C.phi (rawDualEval T eta i.val)))
    rw [C.phi.symm_apply_apply]
    exact hh
  have heK : e k∉K ∙ z := by
    intro hh; apply hb
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hh
    have hl' := hProj ⟨l,hl⟩
    change z=C.scale ⟨l,hl⟩ • e l at hl'
    rw [hl',smul_smul] at hc
    have he : (c*C.scale ⟨l,hl⟩) • rawDualEval T eta l=rawDualEval T eta k := by
      apply C.phi.injective
      rw [map_smul]
      exact hc
    exact Submodule.mem_span_singleton.mpr ⟨_,he⟩
  have hAeK : A (e k)∈K ∙ z := by
    have hh := hdiff k (Or.inr rfl)
    rw [hk0,zero_sub,hProj' ⟨k,hk'⟩] at hh
    have hn := (K ∙ z : Submodule K (S→K)).neg_mem hh
    have hp := (K ∙ z : Submodule K (S→K)).smul_mem (C'.scale ⟨k,hk'⟩)⁻¹ (by simpa only [neg_neg] using hn)
    rwa [smul_smul,inv_mul_cancel₀ (C'.scale_ne _),one_smul] at hp
  have hdim : Module.finrank K (S→K)=3 := by rw [Module.finrank_fintype_fun_eq_card,hs]
  obtain ⟨f,g,x,y,hfx,hgx,hfy,hgy,hker⟩ := quotient_line_coordinates z hz hdim
  have hnz := adjacent_quad_nonzero f g A x y (e k) z hfx hgx hfy hgy hker heK hAeK
  have hq (i : ↥(pivotRetained T J)) : projectiveQuad f g A.toLinearMap (C.directions i)=0 := by
    obtain ⟨c,hc,hdir⟩ := C.direction_scale i
    change C.directions i=c • pivotResidual T J eta i.val at hdir
    rw [hdir,projectiveQuad_smul]
    by_cases hi : i.val=l
    · rw [hi]
      have hzker := (hker z).mpr (Submodule.subset_span (by simp))
      change c^2*(f z*g (A z)-g z*f (A z))=0
      simp [hzker.1,hzker.2]
    · let i' : ↥(pivotRetained T J') := ⟨i.val,hret i.val i.property hi⟩
      have hh := hdiff i.val (Or.inl i.property)
      rw [hProj i,hProj' i'] at hh
      have hfg := (hker _).mpr hh
      have he := adjacent_quad_of_line_difference f g A.toLinearMap (e i.val) (C.scale i) (C'.scale i')
        (C.scale_ne i) (C'.scale_ne i') hfg.1 hfg.2
      rw [hProj i,projectiveQuad_smul,he,mul_zero,mul_zero]
  exact no_quadratic_plane_certificate hs f g A.toLinearMap hnz C.directions hq C.E C.dimE C.H C.dimH
    C.first C.second C.third C.H_eq C.third_combo C.support

#print axioms pivotResidual_zero
#print axioms residual_difference
#print axioms adjacent_certificate_contradiction
end M3Native
