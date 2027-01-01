import E6Bound
import GenericSingularAvoidance
/-! Simultaneous generic choice and normalization: the e≤5 result holds
on a nonempty polynomial-open source locus, even with extra nonzero
polynomial conditions required by the conductor argument. -/
open scoped BigOperators
namespace M3Foundation
open M3Conductor M3Native
variable {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I]

theorem MatrixTape.matrixDirectionGeneric_rescaleU
    (T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (c : I → K)
    (hc : ∀ i, c i ≠ 0) (eta : Fin 3 → K)
    (hg : MMRank.MatrixDirectionGeneric T.U eta) :
    MMRank.MatrixDirectionGeneric (T.rescaleU c).U eta := by
  intro i j hcross x p r
  have horig : ∀ p r, (T.U i).mulVec eta p * (T.U j).mulVec eta r =
      (T.U i).mulVec eta r * (T.U j).mulVec eta p := by
    intro p r
    have hh := hcross p r
    change (((c i)⁻¹ • T.U i).mulVec eta) p * (((c j)⁻¹ • T.U j).mulVec eta) r =
      (((c i)⁻¹ • T.U i).mulVec eta) r * (((c j)⁻¹ • T.U j).mulVec eta) p at hh
    simp only [Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul] at hh
    apply mul_left_cancel₀ (mul_ne_zero (inv_ne_zero (hc i)) (inv_ne_zero (hc j)))
    simpa [mul_assoc,mul_left_comm,mul_comm] using hh
  have hh := hg i j horig x p r
  change (((c i)⁻¹ • T.U i).mulVec x) p * (((c j)⁻¹ • T.U j).mulVec x) r =
    (((c i)⁻¹ • T.U i).mulVec x) r * (((c j)⁻¹ • T.U j).mulVec x) p
  simp only [Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul]
  have hscaled := congrArg (fun z : K => (c i)⁻¹ * (c j)⁻¹ * z) hh
  simpa [mul_assoc,mul_left_comm,mul_comm] using hscaled

theorem MatrixTape.BrentExact.exists_normalized_generic_e_le_five
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (h : T.BrentExact) (hI : Fintype.card I = 21)
    (p : MvPolynomial (Fin 3) K) (hp : p ≠ 0) :
    ∃ eta : Fin 3 → K, ∃ c : I → K, eta ≠ 0 ∧ MvPolynomial.eval eta p ≠ 0 ∧
      (∀ i, c i ≠ 0) ∧ (T.rescaleU c).BrentExact ∧
      1 ∈ (T.rescaleU c).maskSpace eta ∧
      (∀ u : Fin 3 → K, u ≠ 0 → ∀ B : Matrix (Fin 3) (Fin 3) K,
        (∀ i, (T.rescaleU c).maskLin eta u i * (T.rescaleU c).beta B i = 0) → B = 0) ∧
      MMRank.MatrixDirectionGeneric (T.rescaleU c).U eta ∧
      Module.finrank K ((T.rescaleU c).conductorE eta) ≤ 5 := by
  classical
  have hmin := h.isMinimal_of_card_eq21 hI
  have hU (i : I) : T.U i ≠ 0 := by
    intro hz
    apply hmin.no_zero_product i
    intro p q q' s s' p'
    simp [hz]
  obtain ⟨g₁,hg₁,hGood₁⟩ := matrix_direction_open T.U hU
  obtain ⟨g₂,hg₂,hGood₂⟩ := h.generic_mask_open
  obtain ⟨g₃,hg₃,hGood₃⟩ := singular_image_open T.V
  let g := p*g₁*g₂*g₃
  have hg : g ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hp hg₁) hg₂) hg₃
  have hη : ∃ eta : Fin 3 → K, MvPolynomial.eval eta g ≠ 0 := by
    by_contra! he
    exact hg (MvPolynomial.funext (by simpa using he))
  obtain ⟨eta,hη⟩ := hη
  have heval : MvPolynomial.eval eta p * MvPolynomial.eval eta g₁ *
      MvPolynomial.eval eta g₂ * MvPolynomial.eval eta g₃ ≠ 0 := by
    simpa [g,map_mul] using hη
  have h0 := (mul_ne_zero_iff.mp heval).1
  have h3 := (mul_ne_zero_iff.mp heval).2
  have h2 := (mul_ne_zero_iff.mp h0).2
  have h1 := (mul_ne_zero_iff.mp ((mul_ne_zero_iff.mp h0).1)).2
  have hp' := (mul_ne_zero_iff.mp ((mul_ne_zero_iff.mp h0).1)).1
  obtain ⟨hu,hgen⟩ := hGood₁ eta h1
  have hnz := hGood₂ eta h2
  have hAvoid := hGood₃ eta h3
  have het : eta ≠ 0 := by
    intro hz
    letI : Nonempty I := Fintype.card_pos_iff.mp (by rw [hI]; decide)
    exact hu (Classical.choice inferInstance) (by simp [hz])
  obtain ⟨u,c,hc,hT,hm,hnz'⟩ := h.normalize_mask_at eta hu hnz
  have hOne : 1 ∈ (T.rescaleU c).maskSpace eta := ⟨u,funext hm⟩
  have hgen' := T.matrixDirectionGeneric_rescaleU c hc eta hgen
  refine ⟨eta,c,het,hp',hc,hT,hOne,hnz',hgen',?_⟩
  exact hT.e_le_five_generic hI eta het hOne hnz' hgen'
    (fun i hi => by
      change (T.V i).rank < 3 at hi
      change eta ∉ (T.V i).mulVecLin.range
      exact hAvoid i (by simpa only [Fintype.card_fin] using hi))

#print axioms MatrixTape.BrentExact.exists_normalized_generic_e_le_five
end M3Foundation
