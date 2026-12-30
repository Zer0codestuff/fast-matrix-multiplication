import RestrictedTape
/-! Finite generic exclusion proof for exact residual tapes. -/
open scoped BigOperators Matrix
namespace M3Foundation
variable {K P Q S I J : Type*} [Field K]
variable [Fintype I] [Fintype P] [Fintype Q] [Fintype S]

theorem MatrixTape.RestrictedExact.exists_generic_mask [Infinite K] [Fintype J]
    {T : MatrixTape K P Q S I} {N : Submodule K (Matrix S Q K)} (h : T.RestrictedExact N)
    (H : J → Submodule K (Q → K)) (hH : ∀ j, H j ≠ ⊤) :
    ∃ eta : Q → K, (∀ j, eta ∉ H j) ∧
      ∀ u : P → K, u ≠ 0 → ∀ B∈N,
        (∀ i, T.maskLin eta u i * T.beta B i = 0) → B = 0 := by
  classical
  let Bad := {G : Finset I // ∃ B : Matrix S Q K, B∈N ∧ B ≠ 0 ∧
    ∀ i ∈ G, T.beta B i = 0}
  let witness : Bad → Matrix S Q K := fun G => Classical.choose G.property
  have hw (G : Bad) : witness G∈N ∧ witness G ≠ 0 ∧ ∀ i ∈ G.val, T.beta (witness G) i = 0 :=
    Classical.choose_spec G.property
  let M : Sum Bad J → Submodule K (Q → K) :=
    Sum.elim (fun G => (witness G).mulVecLin.ker) H
  have hM (i : Sum Bad J) : M i ≠ ⊤ := by
    cases i with
    | inl G => exact matrix_mulVec_ker_ne_top (hw G).2.1
    | inr j => exact hH j
  obtain ⟨eta,heta⟩ := M3Conductor.exists_avoid_fintype M hM
  refine ⟨eta, (fun j => heta (Sum.inr j)), ?_⟩
  intro u hu B hBN hprod
  by_contra hB
  let G : Finset I := Finset.univ.filter (fun i => T.maskLin eta u i ≠ 0)
  have hG : ∃ C : Matrix S Q K, C∈N ∧ C ≠ 0 ∧ ∀ i ∈ G, T.beta C i = 0 := by
    refine ⟨B,hBN,hB,fun i hi => ?_⟩
    have hn := (Finset.mem_filter.mp hi).2
    exact (mul_eq_zero.mp (hprod i)).resolve_left hn
  let bad : Bad := ⟨G,hG⟩
  let C := witness bad
  have hCe : C.mulVec eta ≠ 0 := by
    intro hz
    apply heta (Sum.inl bad)
    exact LinearMap.mem_ker.mpr (by simpa [Matrix.mulVecLin_apply] using hz)
  have hzero : C * outerColumnLin eta u = 0 := by
    rw [← h.1 (outerColumnLin eta u) C (hw bad).1]
    apply Finset.sum_eq_zero
    intro i hi
    by_cases hg : i ∈ G
    · have hb0 := (hw bad).2.2 i hg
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

theorem MatrixTape.rescaleU_alpha_literal (T : MatrixTape K P Q S I) (c : I→K) (A : Matrix Q P K) (i : I) :
    (T.rescaleU c).alpha A i=(c i)⁻¹*T.alpha A i := by
  change (∑ q,∑ p,A q p*((c i)⁻¹*T.U i p q))=(c i)⁻¹*(∑ q,∑ p,A q p*T.U i p q)
  simp_rw [Finset.mul_sum]
  congr 1
  funext q
  congr 1
  funext p
  ring

theorem MatrixTape.RestrictedExact.rescaleU
    {T : MatrixTape K P Q S I} {N : Submodule K (Matrix S Q K)} (h : T.RestrictedExact N)
    (c : I→K) (hc : ∀ i,c i≠0) : (T.rescaleU c).RestrictedExact N := by
  constructor
  · intro A B hB
    rw [← h.1 A B hB]
    apply Finset.sum_congr rfl
    intro i hi
    rw [MatrixTape.rescaleU_alpha_literal,MatrixTape.rescaleU_beta]
    change ((c i)⁻¹*T.alpha A i*T.beta B i) • (c i • T.W i)=_
    rw [smul_smul]
    congr 1
    field_simp [hc i]
  · intro C B hB
    rw [← h.2 C B hB]
    apply Finset.sum_congr rfl
    intro i hi
    rw [MatrixTape.rescaleU_gamma,MatrixTape.rescaleU_beta]
    change (c i*T.gamma C i*T.beta B i) • ((c i)⁻¹ • T.U i)=_
    rw [smul_smul]
    congr 1
    field_simp [hc i]

theorem MatrixTape.RestrictedExact.exists_normalized_mask [Infinite K] [Fintype J]
    {T : MatrixTape K P Q S I} {N : Submodule K (Matrix S Q K)} (h : T.RestrictedExact N)
    (hU : ∀ i,T.U i≠0) (H : J→Submodule K (Q→K)) (hH : ∀ j,H j≠⊤) :
    ∃ eta : Q→K,∃ u₀ : P→K,∃ c : I→K,
      (∀ j,eta∉H j) ∧ (∀ i,(T.U i).mulVec eta≠0) ∧
      (∀ i,c i≠0) ∧ (T.rescaleU c).RestrictedExact N ∧
      (∀ i,(T.rescaleU c).maskLin eta u₀ i=1) ∧
      ∀ u : P→K,u≠0→∀ B∈N,
        (∀ i,(T.rescaleU c).maskLin eta u i*(T.rescaleU c).beta B i=0)→B=0 := by
  classical
  let H' : Sum I J→Submodule K (Q→K) := Sum.elim (fun i=>(T.U i).mulVecLin.ker) H
  have hH' (ij : Sum I J) : H' ij≠⊤ := by
    cases ij with
    | inl i=>exact matrix_mulVec_ker_ne_top (hU i)
    | inr j=>exact hH j
  obtain ⟨eta,heta,hzero⟩:=h.exists_generic_mask H' hH'
  have he (i:I) : (T.U i).mulVec eta≠0 := by
    intro hz
    exact heta (Sum.inl i) (LinearMap.mem_ker.mpr hz)
  obtain ⟨u₀,hu₀⟩:=T.exists_full_mask eta he
  let c:=T.maskLin eta u₀
  refine ⟨eta,u₀,c,fun j=>heta (Sum.inr j),he,hu₀,h.rescaleU c hu₀,?_,?_⟩
  · intro i
    rw [MatrixTape.rescaleU_mask]
    exact inv_mul_cancel₀ (hu₀ i)
  · intro u hu B hB hb
    apply hzero u hu B hB
    intro i
    have hh:=hb i
    rw [MatrixTape.rescaleU_mask,MatrixTape.rescaleU_beta,mul_assoc] at hh
    exact (mul_eq_zero.mp hh).resolve_left (inv_ne_zero (hu₀ i))

#print axioms MatrixTape.RestrictedExact.exists_generic_mask
#print axioms MatrixTape.RestrictedExact.rescaleU
#print axioms MatrixTape.RestrictedExact.exists_normalized_mask
end M3Foundation
