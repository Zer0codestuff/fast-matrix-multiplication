module
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Tapes.Border

/-! A coordinate specialization, with no discrete valuation or curve-selection assumption. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

abbrev Red (O : ValuationSubring L) := ResidueField O
def Falls (O : ValuationSubring L) (x : L) (a : Red O) :=
  ∃ r : O, O.subtype r = x ∧ residue O r = a

namespace Falls
variable {x y : L} {a b : Red O}
theorem fixed (r : O) : Falls O (O.subtype r) (residue O r) := ⟨r,rfl,rfl⟩
theorem lift (a : Red O) : ∃ x, Falls O x a := by
  obtain ⟨r,hr⟩ := residue_surjective (R:=O) a
  exact ⟨_,r,rfl,hr⟩
theorem unique (h : Falls O x a) (g : Falls O x b) : a = b := by
  obtain ⟨r,hr,rfl⟩ := h
  obtain ⟨s,hs,rfl⟩ := g
  exact congrArg (residue O) (Subtype.ext (hr.trans hs.symm))
theorem zero : Falls O 0 0 := ⟨0,map_zero _,map_zero _⟩
theorem one : Falls O 1 1 := ⟨1,map_one _,map_one _⟩
theorem ofSmall (h : O.valuation x < 1) : Falls O x 0 := by
  rw [← O.mem_nonunits_iff] at h
  change x ∈ (O.nonunits : Set L) at h
  rw [← ValuationSubring.image_maximalIdeal] at h
  obtain ⟨r,hr,rfl⟩ := h
  exact ⟨r,rfl,(residue_eq_zero_iff _).mpr hr⟩
theorem small (h : Falls O x 0) : O.valuation x < 1 := by
  obtain ⟨r,rfl,h⟩ := h
  rw [← O.mem_nonunits_iff]
  change O.subtype r ∈ (O.nonunits : Set L)
  rw [← ValuationSubring.image_maximalIdeal]
  exact ⟨r,(residue_eq_zero_iff _).mp h,rfl⟩
theorem bounded (h : Falls O x a) : O.valuation x ≤ 1 := by
  obtain ⟨r,rfl,_⟩ := h
  exact (O.valuation_le_one_iff _).mpr r.property
theorem exists_of_le (h : O.valuation x ≤ 1) : ∃ a, Falls O x a :=
  ⟨_,fixed ⟨x,(O.valuation_le_one_iff x).mp h⟩⟩
theorem ne (h : Falls O x a) (ha : a ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact ha (h.unique zero)
theorem add (h : Falls O x a) (g : Falls O y b) : Falls O (x+y) (a+b) := by
  obtain ⟨r,rfl,rfl⟩ := h
  obtain ⟨s,rfl,rfl⟩ := g
  exact ⟨r+s,map_add _ _ _,map_add _ _ _⟩
theorem mul (h : Falls O x a) (g : Falls O y b) : Falls O (x*y) (a*b) := by
  obtain ⟨r,rfl,rfl⟩ := h
  obtain ⟨s,rfl,rfl⟩ := g
  exact ⟨r*s,map_mul _ _ _,map_mul _ _ _⟩
theorem neg (h : Falls O x a) : Falls O (-x) (-a) := by
  obtain ⟨r,rfl,rfl⟩ := h
  exact ⟨-r,map_neg _ _,map_neg _ _⟩
theorem sub (h : Falls O x a) (g : Falls O y b) : Falls O (x-y) (a-b) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact h.add g.neg
theorem pow (h : Falls O x a) (n : ℕ) : Falls O (x^n) (a^n) := by
  obtain ⟨r,rfl,rfl⟩ := h
  exact ⟨r^n,map_pow _ _ _,map_pow _ _ _⟩
theorem inv (h : Falls O x a) (ha : a ≠ 0) : Falls O x⁻¹ a⁻¹ := by
  obtain ⟨r,rfl,rfl⟩ := h
  obtain ⟨u,rfl⟩ := (residue_ne_zero_iff_isUnit r).mp ha
  exact ⟨↑u⁻¹, map_units_inv _ _,map_units_inv _ _⟩
theorem div (h : Falls O x a) (g : Falls O y b) (hb : b ≠ 0) : Falls O (x/y) (a/b) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact h.mul (g.inv hb)
theorem sum (s : Finset I) {u : I → L} {v : I → Red O} (h : ∀ i ∈ s, Falls O (u i) (v i)) :
    Falls O (∑ i ∈ s, u i) (∑ i ∈ s, v i) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero (O:=O)
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem det [Fintype I] [DecidableEq I] {M : Matrix I I L} {N : Matrix I I (Red O)}
    (h : ∀ i j, Falls O (M i j) (N i j)) : Falls O M.det N.det := by
  unfold Falls at h
  choose D hd hn using h
  let A := Matrix.of D
  refine ⟨A.det,?_,?_⟩
  · rw [RingHom.map_det]
    exact congrArg Matrix.det (Matrix.ext hd)
  rw [RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext hn)

theorem normalize (O : ValuationSubring L) [Fintype I] (x : I → L) (hx : x ≠ 0) :
    ∃ (i : I) (a : I → Red O), x i ≠ 0 ∧ a i = 1 ∧ ∀ j, Falls O (x j / x i) (a j) := by
  obtain ⟨u,hu⟩ : ∃ u, x u ≠ 0 := by by_contra! h; exact hx (funext h)
  obtain ⟨i,_,hi⟩ := univ.exists_max_image (fun j => O.valuation (x j)) ⟨u,mem_univ _⟩
  have hp : 0 < O.valuation (x i) := (O.valuation.pos_iff.mpr hu).trans_le (hi _ (mem_univ u))
  have hne : x i ≠ 0 := fun h => by simp [h] at hp
  have E (j : I) : ∃ y, Falls O (x j / x i) y := by
    apply exists_of_le
    rw [map_div₀,div_le_one₀ hp]
    exact hi _ (mem_univ j)
  choose a ha using E
  exact ⟨i,a,hne,(ha i).unique (by rw [div_self hne]; exact one),ha⟩
end Falls

end Tapes.Rect
