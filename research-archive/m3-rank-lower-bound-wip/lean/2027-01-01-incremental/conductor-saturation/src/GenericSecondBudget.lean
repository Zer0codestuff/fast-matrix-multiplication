import EvalPlaneWeakNine
import GenericE6
import TwoConductorsM3
import SecondConductorPointWord
/-! Simultaneous generic normalization, e≤5, d+t≥3, t≤4 and l≤5.
The extra determinant open for eval-plane preservation is stable under
nonzero rescaling of each literal U label. -/
namespace M3Foundation
open M3Conductor M3Native
variable {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I]

theorem MatrixTape.activeU_rescaleU (T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (c : I→K) (hc : ∀ i,c i≠0) (G : Finset I) :
    activeU (T.rescaleU c) G=activeU T G := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro X ⟨i,rfl⟩
    change (c i.val)⁻¹•T.U i.val ∈ activeU T G
    exact (activeU T G).smul_mem _ (activeU_mem T G _ i.property)
  · apply Submodule.span_le.mpr
    rintro X ⟨i,rfl⟩
    have he : T.U i.val = c i.val • (T.rescaleU c).U i.val := by
      change T.U i.val = c i.val • ((c i.val)⁻¹•T.U i.val)
      rw [smul_smul,mul_inv_cancel₀ (hc _),one_smul]
    change T.U i.val ∈ activeU (T.rescaleU c) G
    rw [he]
    exact (activeU (T.rescaleU c) G).smul_mem _ (activeU_mem _ _ _ i.property)

theorem MatrixTape.BrentExact.exists_normalized_second_budget
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h : T.BrentExact)
    (hI : Fintype.card I=21) :
    ∃ eta : Fin 3→K, ∃ c : I→K, ∃ hT : (T.rescaleU c).BrentExact,
      eta≠0 ∧ (∀ i,c i≠0) ∧
      1∈(T.rescaleU c).maskSpace eta ∧
      (∀ u : Fin 3→K,u≠0 →∀ B : Matrix (Fin 3) (Fin 3) K,
        (∀ i,(T.rescaleU c).maskLin eta u i*(T.rescaleU c).beta B i=0)→B=0) ∧
      MMRank.MatrixDirectionGeneric (T.rescaleU c).U eta ∧
      Module.finrank K ((T.rescaleU c).conductorE eta)≤5 ∧
      Module.finrank K (hT.secondResponseSpace eta)≤5 := by
  obtain ⟨p,hp,hgood⟩ := T.evalPlane_open
  obtain ⟨eta,c,heta,hp',hc,hT,h1,hnz,hdir,he⟩ := h.exists_normalized_generic_e_le_five hI p hp
  have hgood' := hgood eta hp'
  have hl := hT.secondResponse_rank_le_five hI eta heta (fun G he x=>by
    rw [T.activeU_rescaleU c hc G] at he ⊢
    exact hgood' G he x)
  exact ⟨eta,c,hT,heta,hc,h1,hnz,hdir,he,hl⟩

#print axioms MatrixTape.activeU_rescaleU
#print axioms MatrixTape.BrentExact.exists_normalized_second_budget
end M3Foundation
