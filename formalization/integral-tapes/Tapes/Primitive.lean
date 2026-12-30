module
public import Tapes.Plates

/-! Primitive polynomial reduction and divisibility over a valuation ring. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

open Polynomial

def Flat (O : ValuationSubring L) (F : L[X]) (f : (Red O)[X]) :=
  ∀ i, Falls O (F.coeff i) (f.coeff i)

theorem primitive (O : ValuationSubring L) {F : L[X]} (hF : F ≠ 0) :
    ∃ (c : L) (f : (Red O)[X]), c ≠ 0 ∧ f ≠ 0 ∧ Flat O (C c * F) f := by
  let x : Fin (F.natDegree+1) → L := fun i => F.coeff i
  have hx : x ≠ 0 := by
    intro he
    have e : F.coeff F.natDegree = 0 := congrFun he ⟨_,Nat.lt_succ_self _⟩
    exact (leadingCoeff_ne_zero.mpr hF) e
  obtain ⟨i,a,hi,ha,h⟩ := Falls.normalize O x hx
  let y (j : ℕ) := if hj : j < F.natDegree+1 then a ⟨j,hj⟩ else 0
  let f := ∑ j ∈ range (F.natDegree+1), C (y j) * X^j
  have he (k : ℕ) : f.coeff k = y k := by
    simp only [f,finsetSum_coeff,coeff_C_mul_X_pow,sum_ite_eq,mem_range]
    split
    · rfl
    next hk => simp only [y,dite_eq_right hk]
  refine ⟨(x i)⁻¹,f,inv_ne_zero hi,?_,?_⟩
  · intro hf
    have hh := he i
    simp [hf,y,ha] at hh
    omega
  intro j
  rw [coeff_C_mul,he,mul_comm,← div_eq_mul_inv]
  by_cases hj : j < F.natDegree + 1
  · rw [show y j = a ⟨j,hj⟩ from dite_eq_left hj]
    exact h ⟨j,hj⟩
  rw [coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < j),zero_div,
    show y j = 0 from dite_eq_right hj]
  exact Falls.zero

namespace Flat
variable {F G : L[X]} {f g : (Red O)[X]}
theorem eval (h : Flat O F f) : specializes O F (fun a => f.eval a) := by
  intro a b hab
  dsimp only
  let d := F.natDegree + f.natDegree + 1
  rw [eval_eq_sum_range' (by dsimp [d]; omega : F.natDegree < d),
    eval_eq_sum_range' (by dsimp [d]; omega : f.natDegree < d)]
  exact Falls.sum _ fun i _ => (h i).mul (hab.pow i)

theorem reflect (h : Flat O F f) (n : ℕ) :
    Flat O (Polynomial.reflect n F) (Polynomial.reflect n f) := by
  intro i
  rw [coeff_reflect,coeff_reflect]
  exact h _

theorem degree (h : Flat O F f) : f.natDegree ≤ F.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  exact (h i).unique (by rw [coeff_eq_zero_of_natDegree_lt hi]; exact Falls.zero)

variable [Infinite (Red O)]
theorem divides (h : Flat O F f) (hf : f ≠ 0) (hd : F ∣ G)
    (hg : specializes O G (fun a => g.eval a)) : f ∣ g := by
  obtain ⟨Q,rfl⟩ := hd
  by_cases hq : Q = 0
  · have eg : g = 0 := by
      apply Polynomial.funext
      intro b
      obtain ⟨a,ha⟩ := Falls.lift b
      exact (hg ha).unique (by simp [hq]; exact Falls.zero)
    rw [eg]; exact dvd_zero _
  obtain ⟨c,q,hc,hq',eh⟩ := primitive O hq
  have hex : ∃ t, (f*q).eval t ≠ 0 := by
    by_contra! e
    exact mul_ne_zero hf hq' (Polynomial.funext fun t => by rw [e,eval_zero])
  obtain ⟨t,ht⟩ := hex
  obtain ⟨z,hz⟩ := Falls.lift t
  rw [eval_mul] at ht
  have e := (h.eval hz).mul (eh.eval hz)
  have he := (hg hz).div e ht
  rw [eval_mul,eval_C] at e
  have hn := e.ne ht
  rw [eval_mul,eval_mul,eval_C] at he
  let u := g.eval t / (f.eval t * q.eval t)
  have hu : Falls O c⁻¹ u := by
    have eq : F.eval z * Q.eval z / (F.eval z * (c * Q.eval z)) = c⁻¹ := by
      rw [div_eq_iff hn]
      field_simp
    rw [eq] at he
    exact he
  refine ⟨C u * q,Polynomial.funext fun b => ?_⟩
  obtain ⟨a,ha⟩ := Falls.lift b
  rw [eval_mul,eval_mul,eval_C]
  have hh := (h.eval ha).mul (hu.mul (eh.eval ha))
  rw [eval_mul,eval_C,inv_mul_cancel_left₀ hc,← eval_mul] at hh
  exact (hg ha).unique hh

theorem scalar_dvd {c : L} (hc : c ≠ 0) (h : Flat O (C c * F) f)
    (hf : f ≠ 0) (hd : F ∣ G) (hg : specializes O G (fun a => g.eval a)) : f ∣ g := by
  apply h.divides hf _ hg
  exact dvd_trans (by
    refine ⟨C c⁻¹,?_⟩
    rw [mul_comm (C c),mul_assoc,← map_mul,mul_inv_cancel₀ hc,map_one,mul_one]) hd
end Flat

end Tapes.Rect
