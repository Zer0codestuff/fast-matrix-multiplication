import CoefficientMaps
import GenericAvoidance
import RankOneRelations
/-! Generic normalization excluding kernels of finitely many nonzero
coefficient-witness matrices. -/
open scoped BigOperators
namespace M3Foundation
variable {K : Type*} [Field K] {P Q S I J : Type*}
variable [Fintype I] [Fintype P] [Fintype Q] [Fintype S]

/-- Outer first test eta u as a linear function of u. -/
def outerColumnLin (eta : Q → K) : (P → K) →ₗ[K] Matrix Q P K where
  toFun := fun u q p => eta q * u p
  map_add' u v := by
    ext q p
    change eta q * (u p + v p) = eta q * u p + eta q * v p
    ring
  map_smul' a u := by
    ext q p
    change eta q * (a * u p) = a * (eta q * u p)
    ring

def MatrixTape.maskLin (T : MatrixTape K P Q S I) (eta : Q → K) :
    (P → K) →ₗ[K] (I → K) := T.alphaLin.comp (outerColumnLin eta)

/-- A nonzero matrix has a proper column-action kernel. -/
theorem matrix_mulVec_ker_ne_top {B : Matrix S Q K} (hB : B ≠ 0) :
    B.mulVecLin.ker ≠ ⊤ := by
  classical
  intro he
  have hz := LinearMap.ker_eq_top.mp he
  apply hB
  ext s q
  have hh := LinearMap.congr_fun hz (Pi.single q (1 : K))
  have heq : B.mulVec (Pi.single q 1) = 0 := by
    simpa [Matrix.mulVecLin_apply] using hh
  rw [Matrix.mulVec_single_one] at heq
  exact congrFun heq s

/-- Any prescribed finite family of proper additional exclusions may be
imposed simultaneously with the nonzero-product generic mask property.
The proof tests every possible support set, avoiding one nonzero witness
matrix kernel per bad set. -/
theorem MatrixTape.BrentExact.exists_generic_mask [Infinite K] [Fintype J]
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (H : J → Submodule K (Q → K)) (hH : ∀ j, H j ≠ ⊤) :
    ∃ eta : Q → K, (∀ j, eta ∉ H j) ∧
      ∀ u : P → K, u ≠ 0 → ∀ B : Matrix S Q K,
        (∀ i, T.maskLin eta u i * T.beta B i = 0) → B = 0 := by
  classical
  let Bad := {G : Finset I // ∃ B : Matrix S Q K, B ≠ 0 ∧
    ∀ i ∈ G, T.beta B i = 0}
  let witness : Bad → Matrix S Q K := fun G => Classical.choose G.property
  have hw (G : Bad) : witness G ≠ 0 ∧ ∀ i ∈ G.val, T.beta (witness G) i = 0 :=
    Classical.choose_spec G.property
  let M : Sum Bad J → Submodule K (Q → K) :=
    Sum.elim (fun G => (witness G).mulVecLin.ker) H
  have hM (i : Sum Bad J) : M i ≠ ⊤ := by
    cases i with
    | inl G => exact matrix_mulVec_ker_ne_top (hw G).1
    | inr j => exact hH j
  obtain ⟨eta,heta⟩ := M3Conductor.exists_avoid_fintype M hM
  refine ⟨eta, (fun j => heta (Sum.inr j)), ?_⟩
  intro u hu B hprod
  by_contra hB
  let G : Finset I := Finset.univ.filter (fun i => T.maskLin eta u i ≠ 0)
  have hG : ∃ C : Matrix S Q K, C ≠ 0 ∧ ∀ i ∈ G, T.beta C i = 0 := by
    refine ⟨B,hB,fun i hi => ?_⟩
    have hn := (Finset.mem_filter.mp hi).2
    exact (mul_eq_zero.mp (hprod i)).resolve_left hn
  let bad : Bad := ⟨G,hG⟩
  let C := witness bad
  have hCe : C.mulVec eta ≠ 0 := by
    intro hz
    apply heta (Sum.inl bad)
    exact LinearMap.mem_ker.mpr (by simpa [Matrix.mulVecLin_apply] using hz)
  have hzero : C * outerColumnLin eta u = 0 := by
    rw [← h.mul_eq (outerColumnLin eta u) C]
    apply Finset.sum_eq_zero
    intro i hi
    by_cases hg : i ∈ G
    · have hb0 := (hw bad).2 i hg
      simp [C,hb0]
    · have hm0 : T.maskLin eta u i = 0 := by
        by_contra hn
        exact hg (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hn⟩)
      change T.alpha (outerColumnLin eta u) i = 0 at hm0
      simp [hm0]
  obtain ⟨s,hs⟩ := M3Pointcap.exists_nonzero_coord hCe
  obtain ⟨p,hp⟩ := M3Pointcap.exists_nonzero_coord hu
  have hentry : (C * outerColumnLin eta u) s p = C.mulVec eta s * u p := by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, outerColumnLin,
      LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul]
    congr 1
    funext q
    change C s q * (eta q * u p) = C s q * eta q * u p
    ring
  have hh : C.mulVec eta s * u p = 0 := by
    rw [← hentry,hzero]
    rfl
  exact mul_ne_zero hs hp hh

theorem MatrixTape.maskLin_dot (T : MatrixTape K P Q S I)
    (eta : Q → K) (u : P → K) (i : I) :
    T.maskLin eta u i = dotProduct u ((T.U i).mulVec eta) := by
  change (∑ q, ∑ p, eta q * u p * T.U i p q) = _
  rw [Finset.sum_comm]
  simp only [dotProduct,Matrix.mulVec]
  simp_rw [Finset.mul_sum]
  congr 1
  funext p
  congr 1
  funext q
  ring

/-- With no zero first evaluation, choose one mask with all coordinates
nonzero. -/
theorem MatrixTape.exists_full_mask [Infinite K] (T : MatrixTape K P Q S I)
    (eta : Q → K) (he : ∀ i, (T.U i).mulVec eta ≠ 0) :
    ∃ u : P → K, ∀ i, T.maskLin eta u i ≠ 0 := by
  classical
  let L (i : I) : (P → K) →ₗ[K] K := (LinearMap.proj i).comp (T.maskLin eta)
  have hp (i : I) : (L i).ker ≠ ⊤ := by
    intro htop
    have hz := LinearMap.ker_eq_top.mp htop
    obtain ⟨p,hp⟩ := M3Pointcap.exists_nonzero_coord (he i)
    have hh := LinearMap.congr_fun hz (Pi.single p 1)
    change T.maskLin eta (Pi.single p 1) i = 0 at hh
    rw [T.maskLin_dot, single_dotProduct, one_mul] at hh
    exact hp hh
  obtain ⟨u,hu⟩ := M3Conductor.exists_avoid_fintype (fun i => (L i).ker) hp
  exact ⟨u,fun i hz => hu i (LinearMap.mem_ker.mpr hz)⟩

/-- Reciprocal scaling of first/third factors. -/
noncomputable def MatrixTape.rescaleU (T : MatrixTape K P Q S I) (c : I → K) :
    MatrixTape K P Q S I :=
  ⟨fun i => (c i)⁻¹ • T.U i, T.V, fun i => c i • T.W i⟩

theorem MatrixTape.BrentExact.rescaleU
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (c : I → K) (hc : ∀ i, c i ≠ 0) :
    (T.rescaleU c).BrentExact := by
  classical
  intro p q q' s s' p'
  have he (i : I) :
      (T.rescaleU c).U i p q * (T.rescaleU c).V i q' s *
        (T.rescaleU c).W i s' p' =
      T.U i p q * T.V i q' s * T.W i s' p' := by
    simp only [MatrixTape.rescaleU, Matrix.smul_apply, smul_eq_mul]
    calc
      (c i)⁻¹ * T.U i p q * T.V i q' s * (c i * T.W i s' p') =
        ((c i)⁻¹ * c i) * (T.U i p q * T.V i q' s * T.W i s' p') := by ring
      _ = _ := by rw [inv_mul_cancel₀ (hc i),one_mul]
  simp_rw [he]
  exact h p q q' s s' p'

theorem MatrixTape.rescaleU_mask (T : MatrixTape K P Q S I) (c : I → K)
    (eta : Q → K) (u : P → K) (i : I) :
    (T.rescaleU c).maskLin eta u i = (c i)⁻¹ * T.maskLin eta u i := by
  rw [MatrixTape.maskLin_dot, MatrixTape.maskLin_dot]
  change dotProduct u (((c i)⁻¹ • T.U i).mulVec eta) = _
  simp [Matrix.smul_mulVec, dotProduct_smul]

theorem MatrixTape.rescaleU_beta (T : MatrixTape K P Q S I) (c : I → K)
    (B : Matrix S Q K) : (T.rescaleU c).beta B = T.beta B := rfl

/-- Exact tape with a zero-free mask and the all-ones word, preserving
nonzero rescaling only. Any additional proper exclusions on eta retained. -/
theorem MatrixTape.BrentExact.exists_normalized_mask [Infinite K] [Fintype J]
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (hU : ∀ i, T.U i ≠ 0)
    (H : J → Submodule K (Q → K)) (hH : ∀ j, H j ≠ ⊤) :
    ∃ eta : Q → K, ∃ u₀ : P → K, ∃ c : I → K,
      (∀ j, eta ∉ H j) ∧ (∀ i, (T.U i).mulVec eta ≠ 0) ∧
      (∀ i, c i ≠ 0) ∧ (T.rescaleU c).BrentExact ∧
      (∀ i, (T.rescaleU c).maskLin eta u₀ i = 1) ∧
      ∀ u : P → K, u ≠ 0 → ∀ B : Matrix S Q K,
        (∀ i, (T.rescaleU c).maskLin eta u i * (T.rescaleU c).beta B i = 0) →
        B = 0 := by
  classical
  let H' : Sum I J → Submodule K (Q → K) :=
    Sum.elim (fun i => (T.U i).mulVecLin.ker) H
  have hH' (ij : Sum I J) : H' ij ≠ ⊤ := by
    cases ij with
    | inl i => exact matrix_mulVec_ker_ne_top (hU i)
    | inr j => exact hH j
  obtain ⟨eta,heta,hzero⟩ := h.exists_generic_mask H' hH'
  have he (i : I) : (T.U i).mulVec eta ≠ 0 := by
    intro hz
    apply heta (Sum.inl i)
    exact LinearMap.mem_ker.mpr (by simpa [Matrix.mulVecLin_apply] using hz)
  obtain ⟨u₀,hu₀⟩ := T.exists_full_mask eta he
  let c := T.maskLin eta u₀
  refine ⟨eta,u₀,c,(fun j => heta (Sum.inr j)),he,hu₀,h.rescaleU c hu₀,?_,?_⟩
  · intro i
    rw [MatrixTape.rescaleU_mask]
    exact inv_mul_cancel₀ (hu₀ i)
  · intro u hu B hb
    apply hzero u hu B
    intro i
    have hh := hb i
    rw [MatrixTape.rescaleU_mask,MatrixTape.rescaleU_beta,mul_assoc] at hh
    exact (mul_eq_zero.mp hh).resolve_left (inv_ne_zero (hu₀ i))

#print axioms MatrixTape.maskLin_dot
#print axioms MatrixTape.exists_full_mask
#print axioms MatrixTape.BrentExact.rescaleU
#print axioms MatrixTape.rescaleU_mask
#print axioms MatrixTape.BrentExact.exists_normalized_mask
#print axioms matrix_mulVec_ker_ne_top
#print axioms MatrixTape.BrentExact.exists_generic_mask
end M3Foundation
