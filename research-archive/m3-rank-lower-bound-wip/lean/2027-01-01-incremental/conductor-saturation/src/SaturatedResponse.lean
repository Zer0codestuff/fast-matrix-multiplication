import ExceptionalDirection
import E6Annihilator
/-! In the saturated case, a coefficient V of rank at least two can occur
only at an exceptional evaluation direction, provided the generic source
avoids the image of each singular V. -/
open scoped BigOperators
namespace M3Foundation
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

theorem MatrixTape.physicalQ_apply_mulVec (T : MatrixTape K P Q S I)
    (eta : Q → K) (i : I) (X : Matrix S P K) :
    T.physicalQ eta i X = (T.V i).mulVec (X.mulVec ((T.U i).mulVec eta)) := by
  change (T.V i * X * T.U i).mulVec eta = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

theorem evalOn_saturation_image
    [Nonempty Q] {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (eta : Q → K) (heta : eta ≠ 0)
    (hcard : Fintype.card I = Fintype.card P * Fintype.card S +
      (Fintype.card Q - 1) * Module.finrank K (T.conductorE eta)) (i : I) :
    ((evalOn (traceAnnihilator (T.physicalE eta)) ((T.U i).mulVec eta)).range).map
      (T.V i).mulVecLin ≤ K ∙ eta := by
  intro z hz
  obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp hz
  obtain ⟨X,rfl⟩ := hy
  have hX : ∀ C ∈ T.physicalE eta, tracePairLin C X.val = 0 :=
    (mem_traceAnnihilator_iff _ _).mp X.property
  obtain ⟨l,hl⟩ := h.physicalQ_saturated_annihilator eta heta hcard X.val hX i
  rw [T.physicalQ_apply_mulVec] at hl
  exact Submodule.mem_span_singleton.mpr ⟨l,hl.symm⟩

theorem evalOn_high_rank_of_saturation
    [Nonempty Q] {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (hS : Fintype.card S = 3) (eta : Q → K) (heta : eta ≠ 0)
    (hcard : Fintype.card I = Fintype.card P * Fintype.card S +
      (Fintype.card Q - 1) * Module.finrank K (T.conductorE eta)) (i : I)
    (hr : 2 ≤ (T.V i).rank)
    (havoid : (T.V i).rank < 3 → eta ∉ (T.V i).mulVecLin.range) :
    Module.finrank K (evalOn (traceAnnihilator (T.physicalE eta)) ((T.U i).mulVec eta)).range ≤ 1 := by
  let E := (evalOn (traceAnnihilator (T.physicalE eta)) ((T.U i).mulVec eta)).range
  change Module.finrank K E ≤ 1
  let f := (T.V i).mulVecLin
  have hm : E.map f ≤ K ∙ eta := evalOn_saturation_image h eta heta hcard i
  have hfn := LinearMap.finrank_range_add_finrank_ker f
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card,hS] at hfn
  by_cases hfull : 3 ≤ (T.V i).rank
  · have hk : f.ker = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have hf : Function.Injective f := LinearMap.ker_eq_bot.mp hk
    have he := (Submodule.equivMapOfInjective f hf E).finrank_eq
    have hle := Submodule.finrank_mono hm
    rw [finrank_span_singleton heta, ← he] at hle
    exact hle
  · have hzero : E ≤ f.ker := by
      intro x hx
      have hz := hm (Submodule.mem_map.mpr ⟨x,hx,rfl⟩)
      obtain ⟨l,hl⟩ := Submodule.mem_span_singleton.mp hz
      by_cases h0 : l = 0
      · rw [h0,zero_smul] at hl
        exact hl.symm
      · have he : eta ∈ f.range := by
          have hm : l • eta ∈ f.range := by rw [hl]; exact ⟨x,rfl⟩
          exact (Submodule.smul_mem_iff f.range h0).mp hm
        exact False.elim (havoid (by omega) he)
    have hn := Submodule.finrank_mono hzero
    omega

#print axioms evalOn_saturation_image
#print axioms evalOn_high_rank_of_saturation
end M3Foundation
