import SecantDegree.Energy

noncomputable section
namespace SecantDegree
open Finset Equiv
open scoped ComplexConjugate

variable {X J G K : Type} [Fintype X] [Fintype J] [DecidableEq J]
  [Fintype G] [Fintype K]

/-- Star transpositions, with tail transpositions displayed separately.
The coefficient index X may contain untouched ancillary registers. -/
structure StarAction (X J : Type) [DecidableEq J] where
  u : J → Perm X
  t : J → J → Perm X
  inv : ∀ i, Function.Involutive (u i)
  shift : ∀ i j, i ≠ j → ∀ x, t i j (u j x) = u j (u i x)
  cov : ∀ i j k x, t i j (u k x) = u (swap i j k) (t i j x)

namespace StarAction
variable (A : StarAction X J)

omit [Fintype J] in
private theorem block (f : X → ℂ) (s : Finset J)
    (hf : ∀ i ∈ s, ∀ j ∈ s, ∀ x, f (A.t i j x) = f x) :
    0 ≤ energy f + ∑ j ∈ s, pair f (f ∘ A.u j) := by
  let v := fun x => f x + ∑ j ∈ s, f (A.u j x)
  have hv (i) (hi : i ∈ s) : v ∘ A.u i = v := by
    funext x
    simp only [v, Function.comp_apply, ← add_sum_erase _ _ hi, A.inv i x]
    rw [add_left_comm]
    congr 2
    exact sum_congr rfl fun j hj => by
      rw [← A.shift i j (mem_erase.mp hj).1.symm, hf i hi j (mem_erase.mp hj).2]
  have h (g : X → ℂ) : pair v g = pair f g + ∑ j ∈ s, pair (f ∘ A.u j) g := by
    simp only [v, pair, dot, Function.comp_apply, map_add, map_sum, mul_add, mul_sum,
      sum_add_distrib, Complex.add_re, Complex.re_sum]
    rw [sum_comm (s := univ) (t := s)]
  have he : energy v = (s.card + 1 : ℝ) * pair v f := by
    change pair v v = _
    have h' : pair v v = pair v f + ∑ j ∈ s, pair v (f ∘ A.u j) := by
      change pair v (fun x => f x + ∑ j ∈ s, (f ∘ A.u j) x) = _
      rw [← pair_sum]
      simp only [pair,dot,add_mul,sum_add_distrib,Complex.add_re]
    rw [h', sum_congr rfl (g := fun _ => pair v f) (fun j hj => by
      rw [← pair_swap _ (A.inv j), hv j hj])]
    simp [add_mul,add_comm]
  have hn := energy_nonneg v
  rw [he] at hn
  have hp := nonneg_of_mul_nonneg_right hn (by positivity : (0 : ℝ) < s.card + 1)
  rw [h] at hp
  rw [sum_congr rfl (g := fun j => pair f (f ∘ A.u j)) (fun j _ => pair_swap _ (A.inv j) f f)] at hp
  exact hp

private theorem colors (f : X → ℂ) (c : J → K)
    (hf : ∀ i j, c i = c j → ∀ x, f (A.t i j x) = f x) :
    -(Fintype.card K : ℝ) * energy f ≤ pair f (starSum A.u f) := by
  classical
  have h := sum_nonneg (s := univ) (fun k _ =>
    A.block f (univ.filter fun i => c i = k) fun i hi j hj =>
      hf i j ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))
  rw [sum_add_distrib, sum_fiberwise univ c (fun j => pair f (f ∘ A.u j)), sum_const, card_univ, nsmul_eq_mul] at h
  unfold starSum
  change _ ≤ pair f (fun x => ∑ j, (f ∘ A.u j) x)
  rw [pair_sum univ f (fun j => f ∘ A.u j)]
  linarith

/-- Average over the finite group of symmetries fixing a chosen coordinate. -/
private def stabilizer (x : X) : Subgroup (Perm X) where
  carrier := {p | p x = x ∧ ∃ q : Perm J, ∀ j y, p (A.u j y) = A.u (q j) (p y)}
  one_mem' := ⟨rfl,1,fun _ _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨ax,q,hq⟩ ⟨bx,r,hr⟩
    exact ⟨by simp [bx,ax], q*r, fun j y => by simp [hr,hq]⟩
  inv_mem' := by
    rintro a ⟨ax,q,hq⟩
    refine ⟨by rw [Equiv.Perm.inv_eq_iff_eq, ax],q⁻¹,fun j y => ?_⟩
    apply a.injective
    simp [hq]

theorem head_bound (color : X → J → G)
    (fix : ∀ x i j, color x i = color x j → A.t i j x = x) (v : X → ℂ) :
    -(Fintype.card G : ℝ) * energy v ≤ pair v (starSum A.u v) := by
  classical
  apply spectral_bound _ A.inv
  intro f a hf ha
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hf
  let H := A.stabilizer x
  let g := fun y => ∑ p : H, f (p.val y)
  have hg : g ≠ 0 := by
    intro hz
    have e : g x = ∑ _p : H, f x := sum_congr rfl fun p _ => congrArg f p.property.1
    rw [hz, Pi.zero_apply, sum_const, card_univ, nsmul_eq_mul] at e
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hx) e.symm
  have hsym (i j) (hij : color x i = color x j) (y) : g (A.t i j y) = g y := by
    let t : H := ⟨A.t i j, fix x i j hij, swap i j, A.cov i j⟩
    exact Fintype.sum_equiv (Equiv.mulRight t) _ _ fun _ => rfl
  have eig (y) : starSum A.u g y = a * g y := by
    unfold starSum g
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    obtain ⟨q,hq⟩ := p.property.2
    rw [← ha]
    exact Fintype.sum_equiv q _ _ fun j => congrArg f (hq j y)
  have h := A.colors g (color x) hsym
  have he : pair g (starSum A.u g) = a * energy g := by
    simp only [pair, energy, dot, eig, mul_assoc, ← mul_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [he] at h
  exact le_of_mul_le_mul_right h (energy_pos hg)

theorem tail_bound (color : X → J → K)
    (stay : ∀ j x, color (A.u j x) = color x)
    (st : ∀ i j x, color (A.t i j x) = color x)
    (f : X → ℂ) (hf : ∀ i j x, color x i = color x j → f (A.t i j x) = f x) :
    -(Fintype.card K : ℝ) * energy f ≤ pair f (starSum A.u f) := by
  classical
  let g (c : J → K) (x : X) := if color x = c then f x else 0
  have h (c : J → K) := A.colors (g c) c (by
    intro i j hij x
    simp only [g,st]
    split_ifs with e
    · exact hf i j x (by rw [e,hij])
    · rfl)
  have splitPair (b : X → ℂ) :
      (∑ c : J → K, pair (g c) (fun x => if color x = c then b x else 0)) = pair f b := by
    simp only [pair, dot, Complex.re_sum]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => by simp [g, apply_ite, ite_mul]
  have s (c : J → K) : starSum A.u (g c) = fun x => if color x = c then starSum A.u f x else 0 := by
    funext x
    simp [starSum,g,stay]
  have hp := sum_le_sum (s := univ) fun c _ => h c
  simp_rw [s] at hp
  rw [← mul_sum, splitPair] at hp
  change _ * (∑ c, pair (g c) (g c)) ≤ _ at hp
  rw [show (∑ c, pair (g c) (g c)) = energy f from splitPair f] at hp
  exact hp

/-- Equation (1). The two colors describe the G and K tail basis labels. -/
theorem groupedJM (g : X → J → G) (k : X → J → K)
    (fix : ∀ x i j, g x i = g x j → A.t i j x = x)
    (stay : ∀ j x, k (A.u j x) = k x)
    (st : ∀ i j x, k (A.t i j x) = k x)
    (f : X → ℂ) (hf : ∀ i j x, k x i = k x j → f (A.t i j x) = f x) :
    -((min (Fintype.card G) (Fintype.card K) : ℕ) : ℝ) * energy f ≤ pair f (starSum A.u f) := by
  rcases le_total (Fintype.card G) (Fintype.card K) with h|h
  · rw [min_eq_left h]; exact A.head_bound g fix f
  · rw [min_eq_right h]; exact A.tail_bound k stay st f hf

end StarAction
end SecantDegree
