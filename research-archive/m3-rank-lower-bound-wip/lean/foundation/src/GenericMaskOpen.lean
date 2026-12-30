import PolynomialDirections
/-! Polynomial-open normalization permits a single common direction for
all legitimate pivot rectangles, rather than an existential direction
chosen independently in each rectangle. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Native M3Pointcap
variable {K P Q S I : Type*} [Field K] [Infinite K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

theorem MatrixTape.BrentExact.generic_mask_open
    {T : MatrixTape K P Q S I} (h : T.BrentExact) :
    ∃ g : MvPolynomial Q K,g≠0 ∧ ∀ eta, MvPolynomial.eval eta g≠0 →
      ∀ u : P→K,u≠0→∀ B : Matrix S Q K,
        (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0 := by
  classical
  let Bad := {G : Finset I // ∃ B : Matrix S Q K,B≠0 ∧ ∀ i∈G,T.beta B i=0}
  let witness : Bad → Matrix S Q K := fun G => Classical.choose G.property
  have hw (G : Bad) : witness G≠0 ∧ ∀ i∈G.val,T.beta (witness G) i=0 := Classical.choose_spec G.property
  obtain ⟨g,hg,hgood⟩ := matrix_direction_open witness (fun G => (hw G).1)
  refine ⟨g,hg,fun eta heta u hu B hprod => ?_⟩
  by_contra hB
  let G : Finset I := Finset.univ.filter (fun i => T.maskLin eta u i≠0)
  have hG : ∃ C : Matrix S Q K,C≠0 ∧ ∀ i∈G,T.beta C i=0 := by
    refine ⟨B,hB,fun i hi => ?_⟩
    exact (mul_eq_zero.mp (hprod i)).resolve_left (Finset.mem_filter.mp hi).2
  let bad : Bad := ⟨G,hG⟩
  let C := witness bad
  have hCe : C.mulVec eta≠0 := (hgood eta heta).1 bad
  have hzero : C * outerColumnLin eta u = 0 := by
    rw [← h.mul_eq (outerColumnLin eta u) C]
    apply Finset.sum_eq_zero
    intro i hi
    by_cases hg : i∈G
    · have hb0 := (hw bad).2 i hg
      simp [C,hb0]
    · have hm0 : T.maskLin eta u i=0 := by
        by_contra hn
        exact hg (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hn⟩)
      change T.alpha (outerColumnLin eta u) i=0 at hm0
      simp [hm0]
  obtain ⟨s,hs⟩ := exists_nonzero_coord hCe
  obtain ⟨p,hp⟩ := exists_nonzero_coord hu
  have hentry : (C * outerColumnLin eta u) s p = C.mulVec eta s*u p := by
    simp only [Matrix.mul_apply,Matrix.mulVec,dotProduct,outerColumnLin,
      LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_mul]
    congr 1
    funext q
    change C s q*(eta q*u p)=C s q*eta q*u p
    ring
  have hh : C.mulVec eta s*u p=0 := by rw [← hentry,hzero]; rfl
  exact mul_ne_zero hs hp hh

theorem MatrixTape.BrentExact.normalize_mask_at
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (eta : Q→K)
    (he : ∀ i,(T.U i).mulVec eta≠0)
    (hnz : ∀ u : P→K,u≠0→∀ B : Matrix S Q K,
        (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0) :
    ∃ u₀ : P→K,∃ c : I→K,
      (∀ i,c i≠0) ∧ (T.rescaleU c).BrentExact ∧
      (∀ i,(T.rescaleU c).maskLin eta u₀ i=1) ∧
      ∀ u : P→K,u≠0→∀ B : Matrix S Q K,
        (∀ i,(T.rescaleU c).maskLin eta u i*(T.rescaleU c).beta B i=0)→B=0 := by
  obtain ⟨u₀,hu₀⟩ := T.exists_full_mask eta he
  let c := T.maskLin eta u₀
  refine ⟨u₀,c,hu₀,h.rescaleU c hu₀,?_,?_⟩
  · intro i
    rw [MatrixTape.rescaleU_mask]
    exact inv_mul_cancel₀ (hu₀ i)
  · intro u hu B hb
    apply hnz u hu B
    intro i
    have hh := hb i
    rw [MatrixTape.rescaleU_mask,MatrixTape.rescaleU_beta,mul_assoc] at hh
    exact (mul_eq_zero.mp hh).resolve_left (inv_ne_zero (hu₀ i))

#print axioms MatrixTape.BrentExact.generic_mask_open
#print axioms MatrixTape.BrentExact.normalize_mask_at
end M3Foundation
