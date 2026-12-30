module
public import Tapes.Sections

/-! Four distinct branch values and the affine factors of the two norms. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

open Matrix
abbrev Ends := Bit ⊕ Bit
def cross : Ends → Ends := Sum.swap
theorem cross_cross (a : Ends) : cross (cross a) = a := by cases a <;> rfl

theorem distinct_sq [Infinite K] (s : Finset I) :
    ∃ a : I → K, (∀ i ∈ s, a i ≠ 0) ∧ Set.InjOn (fun i => a i ^ 2) s := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨a,h,e⟩ := ih
    obtain ⟨x,hx⟩ := Infinite.exists_notMem_finset (insert 0 (s.image a ∪ s.image fun j => -a j))
    simp only [mem_insert,mem_union,mem_image,not_or,not_exists,not_and] at hx
    have ne (j : I) (hj : j ∈ s) : x^2 ≠ a j ^2 := by
      rw [Ne,sq_eq_sq_iff_eq_or_eq_neg]
      exact fun he => he.elim (fun h => hx.2.1 j hj h.symm) fun h => hx.2.2 j hj h.symm
    let b := fun k => if k = i then x else a k
    have eb : b i = x := by simp [b]
    have ej (j : I) (hj : j ∈ s) : b j = a j := by
      simp only [b,ite_eq_right (show j ≠ i by rintro rfl; contradiction)]
    refine ⟨b,?_,?_⟩
    · intro k hk
      rcases mem_insert.mp hk with rfl|hk
      · rw [eb]; exact hx.1
      rw [ej _ hk]; exact h _ hk
    intro k hk j hj he
    change b k ^ 2 = b j ^ 2 at he
    rcases mem_insert.mp hk with rfl|wk <;> rcases mem_insert.mp hj with rfl|wj
    · rfl
    · rw [eb,ej _ wj] at he; exact False.elim (ne j wj he)
    · rw [eb,ej _ wk] at he; exact False.elim (ne k wk he.symm)
    rw [ej _ wk,ej _ wj] at he
    exact e wk wj he

structure Roots (K : Type) [Field K] where
  a : Ends → K
  nz : ∀ i, a i ≠ 0
  inj : Function.Injective (fun i => a i ^ 2)

namespace Roots
variable (p : Roots K)
theorem exists_roots (K : Type) [Field K] [Infinite K] : Nonempty (Roots K) := by
  obtain ⟨a,h,e⟩ := distinct_sq (K:=K) (univ : Finset Ends)
  exact ⟨a,fun i => h i (mem_univ _),fun _ _ he => e (mem_univ _) (mem_univ _) he⟩

def val (i : Ends) := p.a i ^ 2
theorem ne (i : Ends) : p.val i ≠ 0 := pow_ne_zero _ (p.nz i)
def g : PairMat K := Matrix.of fun i j => if j = 0 then 1 else p.a (.inl i)
def h : PairMat K := Matrix.of fun i j => if j = 1 then 1 else p.a (.inr i)
theorem g_unit : IsUnit p.g.det := by
  simp [isUnit_iff_ne_zero,g,det_fin_two,sub_ne_zero]
  intro e
  have E := @p.inj (.inl 1) (.inl 0) (congrArg (fun x => x^2) e)
  exact (by decide : (Sum.inl 1 : Ends) ≠ .inl 0) E
theorem h_unit : IsUnit p.h.det := by
  simp [isUnit_iff_ne_zero,h,det_fin_two,sub_ne_zero]
  intro e
  have E := @p.inj (.inr 0) (.inr 1) (congrArg (fun x => x^2) e)
  exact (by decide : (Sum.inr 0 : Ends) ≠ .inr 1) E

def chart : Chart K where
  g := p.g
  h := p.h
  u := p.g⁻¹
  v := p.h⁻¹
  gu := mul_nonsing_inv _ p.g_unit
  ug := nonsing_inv_mul _ p.g_unit
  hv := mul_nonsing_inv _ p.h_unit
  vh := nonsing_inv_mul _ p.h_unit

theorem q_ne : p.chart.q (0,0) ≠ 0 := by
  simp [chart,Chart.q,Chart.base,g,h]
  intro e
  have E := @p.inj (.inr 0) (.inl 0) (sq_eq_sq_iff_eq_or_eq_neg.mpr
    (Or.inr (eq_neg_of_add_eq_zero_left e)))
  contradiction

theorem left_fst (i : Bit) (t : K) : p.chart.fstForm i t = p.val (.inl i) - t := by
  simp [Chart.fstForm,chart,g,val]
theorem left_snd (i : Bit) (t : K) : p.chart.sndForm i t = p.val (.inr i) - t := by
  simp [Chart.sndForm,chart,h,val]
theorem right_fst (i : Bit) (t : K) : p.chart.right.fstForm i t = p.val (.inr i) - t := by
  simp [Chart.fstForm,Chart.right,Chart.mirror,Chart.reverse,exchange_right,chart,h,rev,val]
theorem right_snd (i : Bit) (t : K) : p.chart.right.sndForm i t = p.val (.inl i) - t := by
  simp [Chart.sndForm,Chart.right,Chart.mirror,Chart.reverse,exchange_right,chart,g,rev,val]
theorem rev_fst (i : Bit) : p.chart.reverse.fstForm i 0 = 1 := by
  simp [Chart.fstForm,Chart.reverse,exchange_right,chart,g,rev]
theorem rev_snd (i : Bit) : p.chart.reverse.sndForm i 0 = 1 := by
  simp [Chart.sndForm,Chart.reverse,exchange_right,chart,h,rev]
end Roots
end Tapes.Rect
