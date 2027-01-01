import ExceptionalDirection
import RankOneRelations
import Mathlib.Tactic.Abel
/-! Pointwise dependent linear maps, with first map of rank at least two,
are globally proportional. No characteristic or dimension-three premise. -/
open scoped BigOperators
namespace M3Foundation
variable {K X Y : Type*} [Field K]
variable [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

theorem two_vector_scalar_agreement (f g : X →ₗ[K] Y)
    (hscalar : ∀ x, f x ≠ 0 → ∃ c : K, g x = c • f x)
    (x y : X) (hx : f x ≠ 0) (hy : f y ∉ K ∙ f x)
    (a b : K) (ha : g x = a • f x) (hb : g y = b • f y) :
    a = b := by
  have hsum : f x + f y ≠ 0 := by
    intro hz
    have he : f y = -f x := eq_neg_of_add_eq_zero_right hz
    apply hy
    rw [he]
    exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)
  obtain ⟨c,hc⟩ := hscalar (x+y) (by simpa only [map_add] using hsum)
  have heq : (a-c) • f x + (b-c) • f y = 0 := by
    rw [map_add,map_add,ha,hb,smul_add] at hc
    calc
      (a-c) • f x + (b-c) • f y = (a • f x + b • f y) - (c • f x + c • f y) := by
        rw [sub_smul,sub_smul]
        abel
      _ = 0 := by rw [hc,sub_self]
  have hbc : b = c := by
    by_contra hne
    have hmem : (b-c) • f y ∈ K ∙ f x := by
      have he : (b-c) • f y = -((a-c) • f x) := eq_neg_of_add_eq_zero_right heq
      rw [he]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    exact hy ((Submodule.smul_mem_iff _ (sub_ne_zero.mpr hne)).mp hmem)
  have hac : a = c := by
    rw [hbc,sub_self,zero_smul,add_zero] at heq
    exact sub_eq_zero.mp ((smul_eq_zero.mp heq).resolve_right hx)
  exact hac.trans hbc.symm

theorem pointwise_scalar_of_rank_two [FiniteDimensional K Y]
    (f g : X →ₗ[K] Y) (hr : 2 ≤ Module.finrank K f.range)
    (hscalar : ∀ x, f x≠0 → ∃ c : K, g x = c • f x) :
    ∃ c : K, g = c • f := by
  classical
  have hX : ∃ x, f x≠0 := by
    by_contra! hz
    have he : f.range = ⊥ := by
      apply (Submodule.eq_bot_iff _).mpr
      rintro z ⟨x,rfl⟩
      exact hz x
    rw [he,finrank_bot] at hr
    omega
  obtain ⟨x,hx⟩ := hX
  have hY : ∃ y, f y ∉ K ∙ f x := by
    by_contra! he
    have hle : f.range ≤ K ∙ f x := by rintro z ⟨t,rfl⟩; exact he t
    have hf := Submodule.finrank_mono hle
    rw [finrank_span_singleton hx] at hf
    omega
  obtain ⟨y,hy⟩ := hY
  have hy0 : f y ≠ 0 := fun he => hy (he ▸ Submodule.zero_mem _)
  obtain ⟨a,ha⟩ := hscalar x hx
  obtain ⟨b,hb⟩ := hscalar y hy0
  have hab := two_vector_scalar_agreement f g hscalar x y hx hy a b ha hb
  have hh (z : X) (hz : f z ≠ 0) : g z = a • f z := by
    obtain ⟨c,hc⟩ := hscalar z hz
    by_cases hmem : f z ∈ K ∙ f x
    · have hle : K ∙ f z ≤ K ∙ f x := (Submodule.span_singleton_le_iff_mem _ _).mpr hmem
      have hny : f y ∉ K ∙ f z := fun he => hy (hle he)
      have hcb := two_vector_scalar_agreement f g hscalar z y hz hny c b hc hb
      rw [hcb,← hab] at hc
      exact hc
    · have hac := two_vector_scalar_agreement f g hscalar x z hx hmem a c ha hc
      simpa [← hac] using hc
  refine ⟨a,?_⟩
  apply LinearMap.ext
  intro z
  change g z = a • f z
  by_cases hz : f z = 0
  · have hzx : f (z+x) ≠ 0 := by simpa [map_add,hz] using hx
    have hzz := hh (z+x) hzx
    rw [map_add,map_add,hz,zero_add,ha] at hzz
    have hz0 : g z = 0 := add_right_cancel (by simpa only [zero_add] using hzz)
    simp [hz,hz0]
  · exact hh z hz

theorem matrix_proportional_of_pointwise_cross
    {P Q : Type*} [Fintype P] [Fintype Q] (U V : Matrix P Q K)
    (hr : 2 ≤ U.rank)
    (hc : ∀ x : Q → K, ∀ p r : P, U.mulVec x p * V.mulVec x r =
       U.mulVec x r * V.mulVec x p) :
    ∃ c : K, V = c • U := by
  classical
  have hs : ∀ x : Q → K, U.mulVec x ≠ 0 → ∃ c : K, V.mulVec x = c • U.mulVec x := by
    intro x hx
    obtain ⟨c,hc'⟩ := M3Pointcap.proportional_of_cross hx (hc x)
    exact ⟨c,funext hc'⟩
  have hrank : 2 ≤ Module.finrank K U.mulVecLin.range := by
    rw [Matrix.finrank_range_mulVecLin]
    exact hr
  obtain ⟨c,hc'⟩ := pointwise_scalar_of_rank_two U.mulVecLin V.mulVecLin hrank hs
  refine ⟨c,?_⟩
  ext p q
  have hv := congrArg (fun f : (Q → K) →ₗ[K] (P → K) => f (Pi.single q 1) p) hc'
  simpa [Matrix.mulVecLin,Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite,smul_eq_mul] using hv

#print axioms matrix_proportional_of_pointwise_cross
end M3Foundation
