import SecantDegree.Energy
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Homogeneous

noncomputable section
namespace SecantDegree
open Finset MvPolynomial
open scoped Classical ComplexConjugate

variable {X A σ : Type} [Fintype X] [Fintype A]

def hist (l : A → σ) : σ →₀ ℕ := ∑ j, Finsupp.single (l j) 1

theorem hist_count (l : A → σ) (c : σ) :
    hist l c = Fintype.card {j // l j = c} := by
  simp [hist,Finsupp.single_apply,Fintype.card_subtype,eq_comm]

theorem hist_perm {l m : A → σ} (h : hist l = hist m) :
    ∃ p : Equiv.Perm A, ∀ j, m (p j) = l j := by
  let e (c : σ) := Fintype.equivOfCardEq (show Fintype.card {j // l j = c} =
      Fintype.card {j // m j = c} by rw [← hist_count,← hist_count,h])
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

theorem hist_eval (l : A → σ) (z : σ → ℂ) (a : ℂ) :
    eval z (monomial (hist l) a) = a * ∏ j, z (l j) := by
  rw [hist,monomial_sum_index,map_mul,eval_C,map_prod]
  simp [eval_monomial,Finsupp.prod_single_index]

/-- A weight constant on equal-monomial fibers factors through coefficient
extraction. No counting of stabilizers is required. -/
theorem power_test (l : X → A → σ) (f g : X → ℂ)
    (hg : ∀ x y, (∃ p : Equiv.Perm A, ∀ j, l y (p j) = l x j) → g x = g y)
    (hz : ∀ z : σ → ℂ, ∑ x, f x * ∏ j, z (l x j) = 0) :
    ∑ x, f x * g x = 0 := by
  let e x := hist (l x)
  have he : (∑ x, monomial (e x) (f x)) = 0 := by
    apply MvPolynomial.funext
    intro z
    simpa only [map_sum,e,hist_eval,map_zero] using hz z
  rw [← sum_fiberwise_of_maps_to (g := e) (t := univ.image e)
    (fun x hx => mem_image_of_mem e hx)]
  apply sum_eq_zero
  intro b hb
  obtain ⟨y,_,rfl⟩ := mem_image.mp hb
  have hc := congrArg (fun p : MvPolynomial σ ℂ => p.coeff (e y)) he
  rw [coeff_sum,AddMonoidAlgebra.coeff_zero] at hc
  simp only [coeff_monomial,eq_comm (a := e y),← sum_filter] at hc
  rw [sum_congr rfl (g := fun x => f x * g y) (fun x hx => by
    rw [hg x y (hist_perm (mem_filter.mp hx).2)]), ← sum_mul,hc]; exact zero_mul _

theorem symmetric_test (f : (A → σ) → ℂ) [Fintype σ]
    (hs : ∀ x (p : Equiv.Perm A), f (x ∘ p) = f x)
    (hz : ∀ z : σ → ℂ, ∑ x, f x * ∏ j, z (x j) = 0) : f = 0 := by
  have h := power_test id f (fun x => conj (f x)) (by
    rintro x y ⟨p,hp⟩
    have e : y ∘ p = x := funext hp
    rw [← e,hs]) hz
  by_contra hn
  have := energy_pos hn
  rw [energy,dot,h,Complex.zero_re] at this
  exact lt_irrefl _ this

end SecantDegree
