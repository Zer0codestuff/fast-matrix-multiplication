module
public import Tapes.Common

/-! Read the common polynomial as four budgets on the two grids. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

open Polynomial
variable {n d : ℕ} {P : Batch L n} {s : Finset (Fin n)} {S : Finset (Grid n d)}

def cost (g : Grid n d) : Ends → ℕ
  | .inl i => if i = 0 then d+3-g.2.1.val else g.2.1.val
  | .inr i => if i = 0 then d-g.2.2.val else g.2.2.val

def factors (q : Ends → K) (m : Ends → ℕ) :=
  ∏ i, (C (q i) - X) ^ m i

theorem factors_ne (q : Ends → K) (m : Ends → ℕ) : factors q m ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ ?_
  rw [← neg_sub]
  exact neg_ne_zero.mpr (X_sub_C_ne_zero _)

theorem factors_split (q : Ends → K) (m : Ends → ℕ) : (factors q m).Splits := by
  refine Splits.prod fun i _ => Splits.pow ?_ _
  rw [← neg_sub]
  exact (Splits.X_sub_C _).neg

theorem factors_count (q : Ends → K) (m : Ends → ℕ)
    (a : K) :
    (factors q m).roots.count a = ∑ i, if a = q i then m i else 0 := by
  unfold factors
  generalize (univ : Finset Ends) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hn (j : Ends) : (C (q j) - X) ^ m j ≠ 0 := by
      rw [← neg_sub]
      exact pow_ne_zero _ (neg_ne_zero.mpr (X_sub_C_ne_zero _))
    rw [prod_insert hi,sum_insert hi,roots_mul (mul_ne_zero (hn i)
      (prod_ne_zero_iff.mpr fun j _ => hn j)),Multiset.count_add,ih,roots_pow,
      Multiset.count_nsmul,← neg_sub,roots_neg,roots_X_sub_C,Multiset.count_singleton]
    split <;> simp

theorem factors_dvd {f : K[X]} {q : Ends → K} (hq : Function.Injective q)
    {m : Ends → ℕ} {c : K} (hc : c ≠ 0) (hd : f ∣ C c * factors q m) :
    (∑ i, f.roots.count (q i)) = f.natDegree ∧
    ∀ i, f.roots.count (q i) ≤ m i := by
  have hn := mul_ne_zero (C_ne_zero.mpr hc) (factors_ne q m)
  have he := ((Splits.C c).mul (factors_split q m)).of_dvd hn hd
  have hle : f.roots ≤ (factors q m).roots := by
    have hl : f.roots ≤ (C c * factors q m).roots := by
      obtain ⟨g,hg⟩ := hd
      rw [hg] at hn ⊢
      rw [roots_mul hn]
      exact Multiset.le_add_right _ _
    rwa [roots_mul hn,roots_C,zero_add] at hl
  constructor
  · rw [he.natDegree_eq_card_roots,← sum_image (f:=fun a => f.roots.count a) hq.injOn]
    apply Multiset.sum_count_eq_card
    intro x hx
    by_contra ht
    have hu := Multiset.count_pos.mpr (Multiset.mem_of_le hle hx)
    rw [factors_count q, sum_eq_zero (fun i hi => ite_eq_right (fun h => ht
      (mem_image.mpr ⟨i,hi,h.symm⟩)))] at hu
    exact lt_irrefl _ hu
  intro i
  have h := Multiset.count_le_of_le (q i) hle
  simpa only [factors_count q,hq.eq_iff,sum_ite_eq,mem_univ,ite_true] using h

def FormAt (G : Chart K) (q : Ends → K) :=
  (∀ i t, G.fstForm i t = q (.inl i) - t) ∧ (∀ i t, G.sndForm i t = q (.inr i) - t)

theorem form_factors [Infinite K] {G : Chart K} {q : Ends → K}
    (h : FormAt G q) (g : Grid n d) :
    G.massPoly g = C (G.cubic * G.scalar ^ d) * factors q (cost g) := by
  apply Polynomial.funext
  intro t
  rw [Chart.massPoly_eval]
  simp only [Chart.mass,powers,h.1,h.2,factors,Fintype.prod_sum_type,Fin.prod_univ_two,cost,
    ite_true,show (1:Bit) ≠ 0 by decide,ite_false,eval_mul,eval_C,eval_pow,eval_sub,eval_X,
    mul_assoc]

theorem Pick.budget [Infinite K] {G : Chart K} {q : Ends → K} {f : K[X]}
    (p : Pick s S) (h : FormAt G q) (hq : Function.Injective q) (hd : f ∣ p.poly G) :
    (∑ i, f.roots.count (q i)) = f.natDegree ∧
    ∀ i, f.roots.count (q i) ≤ ∑ l, cost (p.g l) i := by
  simp only [Pick.poly,form_factors h,factors,prod_mul_distrib] at hd
  rw [prod_const,← map_pow,prod_comm] at hd
  simp only [prod_pow_eq_pow_sum] at hd
  exact factors_dvd hq (pow_ne_zero _ (mul_ne_zero G.cubic_ne (pow_ne_zero _ G.scalar_ne))) hd

def Fits (S : Finset (Grid n d)) (m : Ends → ℕ) : Prop :=
  ∀ p : Pick (S.image Prod.fst) S, ∀ i, m i ≤ ∑ l, cost (p.g l) i

theorem Common.budgets [Infinite (Red O)] {p : Roots (Red O)} {f : (Red O)[X]}
    (h : Common O P p f) :
    ∃ m : Ends → ℕ, (∑ i, m i) = n ∧ Fits (marks (shadow O P 64)) m ∧
      Fits (marks (shadow O P.flip 64)) (m ∘ cross) := by
  have l : FormAt p.chart p.val := ⟨p.left_fst,p.left_snd⟩
  have r : FormAt p.chart.right (p.val ∘ cross) := ⟨p.right_fst,p.right_snd⟩
  have hi : Function.Injective p.val := p.inj
  have hx : Function.Injective cross := Function.LeftInverse.injective cross_cross
  let w := anyPick (marks (shadow O P 64))
  exact ⟨fun i => f.roots.count (p.val i), (w.budget l hi (h.left w)).1.trans h.degree,
    fun v => (v.budget l hi (h.left v)).2, fun v => (v.budget r (hi.comp hx) (h.right v)).2⟩
end Tapes.Rect
