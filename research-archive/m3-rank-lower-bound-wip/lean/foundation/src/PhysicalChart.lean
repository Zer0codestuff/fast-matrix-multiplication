import WeakPointCap
/-! Explicit all-field coordinate chart for a nonzero physical point. -/
open scoped BigOperators
namespace M3Native
open M3Foundation
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

section Chart
variable [DecidableEq P]

def pointLeft (a : P → K) (p0 : P) : Matrix P P K :=
  fun p q => if p=p0 then
      if q=p0 then (a p0)⁻¹ else 0
    else if q=p then 1 else if q=p0 then -(a p / a p0) else 0

def pointRight (a : P → K) (p0 : P) : Matrix P P K :=
  fun p q => if q=p0 then a p else if p=q then 1 else 0

theorem pointLeft_mulVec (a : P → K) (p0 : P) (h : a p0 ≠ 0) :
    (pointLeft a p0).mulVec a = Pi.single p0 1 := by
  classical
  funext p
  by_cases hp : p=p0
  · subst p
    simp [pointLeft,Matrix.mulVec,dotProduct,ite_mul,h]
  · have he : ∀ q, pointLeft a p0 p q * a q =
          (if q=p then a q else 0) + (if q=p0 then -(a p/a p0)*a q else 0) := by
      intro q
      by_cases hq : q=p <;> by_cases hq0 : q=p0
      · exact False.elim (hp (hq.symm.trans hq0))
      · simp [pointLeft,hp,Ne.symm hp,hq,hq0]
      · simp [pointLeft,hp,Ne.symm hp,hq,hq0]
      · simp [pointLeft,hp,Ne.symm hp,hq,hq0]
    change (∑ q, pointLeft a p0 p q * a q) = _
    simp_rw [he,Finset.sum_add_distrib]
    simp [Pi.single_apply,hp,h,div_mul_cancel₀]

theorem pointLeft_mul_pointRight (a : P → K) (p0 : P) (h : a p0 ≠ 0) :
    pointLeft a p0 * pointRight a p0 = 1 := by
  classical
  ext p q
  by_cases hq : q=p0
  · subst q
    have hh := congrFun (pointLeft_mulVec a p0 h) p
    simpa [Matrix.mul_apply,Matrix.mulVec,dotProduct,pointRight,Matrix.one_apply,Pi.single_apply] using hh
  · by_cases hp : p=p0
    · subst p; simp [Matrix.mul_apply,pointRight,hq,Ne.symm hq,mul_ite,pointLeft,Matrix.one_apply,eq_comm]
    · simp [Matrix.mul_apply,pointRight,hq,Ne.symm hq,hp,Ne.symm hp,mul_ite,pointLeft,Matrix.one_apply,eq_comm]

/-- The distinguished coordinate and all the other coordinates as an
Option chart, with no use of a field-specific normal form. -/
def optionPointEquiv (p0 : P) : Option {p // p ≠ p0} ≃ P where
  toFun
    | none => p0
    | some p => p.val
  invFun p := if h : p=p0 then none else some ⟨p,h⟩
  left_inv p := by
    cases p with
    | none => simp
    | some p => simp [p.property]
  right_inv p := by
    by_cases hp : p=p0
    · subst p; simp
    · simp [hp]

theorem optionPoint_card (p0 : P) :
    Fintype.card {p // p ≠ p0} + 1 = Fintype.card P := by
  have he := Fintype.card_congr (optionPointEquiv p0)
  simpa [Fintype.card_option] using he

def colPoint (T : MatrixTape K P Q S I) (a : P → K) (G : Finset I) : Prop :=
  ∀ i ∈ G, ∀ q, ∃ c : K, ∀ p, T.U i p q = c*a p

theorem pointChart {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (a : P → K) (p0 : P) (ha : a p0 ≠ 0) (G : Finset I) (hG : colPoint T a G) :
    ∃ T' : MatrixTape K (Option {p // p ≠ p0}) Q S I,
      T'.BrentExact ∧ ∀ i ∈ G, ∀ p q, T'.U i (some p) q = 0 := by
  let T' := (T.transformP (pointLeft a p0) (pointRight a p0)).reindexPhysicalP (optionPointEquiv p0)
  refine ⟨T', (h.transformP _ _ (pointLeft_mul_pointRight a p0 ha)).reindexPhysicalP _,?_⟩
  intro i hi p q
  obtain ⟨c,hc⟩ := hG i hi q
  change (∑ j, pointLeft a p0 p.val j * T.U i j q) = 0
  simp_rw [hc,mul_left_comm _ c,← Finset.mul_sum]
  have hh := congrFun (pointLeft_mulVec a p0 ha) p.val
  change (∑ j, pointLeft a p0 p.val j * a j) = _ at hh
  rw [hh]
  simp [Pi.single_apply,p.property]

end Chart

theorem weak_point4 [Nonempty Q] [Nonempty S]
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (hp : Fintype.card P = 3) (hq : Fintype.card Q = 3) (hs : Fintype.card S = 3)
    (hr : Fintype.card I ≤ 21) (a : P → K) (ha : a ≠ 0) (G : Finset I)
    (hG : colPoint T a G) : G.card ≤ 4 := by
  classical
  obtain ⟨p0,hp0⟩ := M3Pointcap.exists_nonzero_coord ha
  obtain ⟨T',hT',hG'⟩ := pointChart h a p0 hp0 G hG
  have hcard := optionPoint_card p0
  have h2 : Fintype.card {p // p ≠ p0} = 2 := by omega
  have hne : Nonempty {p // p ≠ p0} := Fintype.card_pos_iff.mp (by omega)
  exact weak_point4_coordinate hT' h2 hq hs hr G hG'

theorem weak_point2 [Nonempty Q] [Nonempty S]
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (hp : Fintype.card P = 3) (hq : Fintype.card Q = 2) (hs : Fintype.card S = 3)
    (hr : Fintype.card I ≤ 15) (a : P → K) (ha : a ≠ 0) (G : Finset I)
    (hG : colPoint T a G) : G.card ≤ 2 := by
  classical
  obtain ⟨p0,hp0⟩ := M3Pointcap.exists_nonzero_coord ha
  obtain ⟨T',hT',hG'⟩ := pointChart h a p0 hp0 G hG
  have hcard := optionPoint_card p0
  have h2 : Fintype.card {p // p ≠ p0} = 2 := by omega
  have hne : Nonempty {p // p ≠ p0} := Fintype.card_pos_iff.mp (by omega)
  exact weak_point2_coordinate hT' h2 hq hs hr G hG'

#print axioms pointLeft_mul_pointRight
#print axioms pointChart
#print axioms weak_point4
#print axioms weak_point2
end M3Native
