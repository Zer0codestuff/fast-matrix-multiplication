import TraceAnnihilator
import SecondConductorBound
/-! Rank-one-free matrix spaces of dimension three have at most one
projective direction with evaluation image of dimension at most one. -/
open scoped BigOperators
namespace M3Foundation
variable {K P S : Type*} [Field K] [Fintype P] [Fintype S]

def evalOn (L : Submodule K (Matrix S P K)) (a : P → K) : L →ₗ[K] (S → K) :=
  (rightApply a).comp L.subtype

theorem rank_le_one_of_kills_two (X : Matrix S P K) (hP : Fintype.card P = 3)
    (a b : P → K) (ha : a ≠ 0) (hb : b ∉ K ∙ a)
    (hXa : X.mulVec a = 0) (hXb : X.mulVec b = 0) :
    X.rank ≤ 1 := by
  have hspan : Module.finrank K (K ∙ a ⊔ K ∙ b : Submodule K (P → K)) = 2 := by
    rw [Submodule.finrank_sup_span_singleton hb, finrank_span_singleton ha]
  have hle : (K ∙ a ⊔ K ∙ b : Submodule K (P → K)) ≤ X.mulVecLin.ker := by
    apply sup_le
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr hXa
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr hXb
  have hk := Submodule.finrank_mono hle
  rw [hspan] at hk
  have hr := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card,hP] at hr
  omega

theorem exceptional_direction_unique
    (L : Submodule K (Matrix S P K)) (hL : Module.finrank K L = 3)
    (hP : Fintype.card P = 3)
    (hfree : ∀ X ∈ L, X ≠ 0 → 2 ≤ X.rank)
    (a b : P → K) (ha : a ≠ 0)
    (haL : Module.finrank K (evalOn L a).range ≤ 1)
    (hbL : Module.finrank K (evalOn L b).range ≤ 1) :
    b ∈ K ∙ a := by
  by_contra hb
  let A := (evalOn L a).ker
  let B := (evalOn L b).ker
  have haK := LinearMap.finrank_range_add_finrank_ker (evalOn L a)
  have hbK := LinearMap.finrank_range_add_finrank_ker (evalOn L b)
  change Module.finrank K (evalOn L a).range + Module.finrank K A = _ at haK
  change Module.finrank K (evalOn L b).range + Module.finrank K B = _ at hbK
  have hi := Submodule.finrank_sup_add_finrank_inf_eq A B
  have hsup := Submodule.finrank_mono (show A ⊔ B ≤ ⊤ from le_top)
  rw [finrank_top,hL] at hsup
  have hpos : 0 < Module.finrank K (A ⊓ B : Submodule K L) := by omega
  have hnot : A ⊓ B ≠ ⊥ := by
    intro he
    rw [he,finrank_bot] at hpos
    omega
  have hx : ∃ x : L, x ∈ A ⊓ B ∧ x ≠ 0 := by
    by_contra! hbad
    apply hnot
    exact (Submodule.eq_bot_iff _).mpr hbad
  obtain ⟨X,hX,hX0⟩ := hx
  have hval : (X : Matrix S P K) ≠ 0 := by
    intro h0
    apply hX0
    exact Subtype.ext h0
  have hXa : (X : Matrix S P K).mulVec a = 0 := hX.1
  have hXb : (X : Matrix S P K).mulVec b = 0 := hX.2
  have hr := rank_le_one_of_kills_two X.val hP a b ha hb hXa hXb
  have hn := hfree X.val X.property hval
  omega

#print axioms rank_le_one_of_kills_two
#print axioms exceptional_direction_unique
end M3Foundation
