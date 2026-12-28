import SecantDegree.Polarization

noncomputable section
namespace SecantDegree
open Finset Equiv MvPolynomial
open scoped Classical

variable {ι : Type} [Fintype ι] {d : ι → ℕ} {k r : ℕ}

abbrev Poly {ι : Type} (d : ι → ℕ) := MvPolynomial (BasisIdx d) ℂ

def sums (d : ι → ℕ) (r : ℕ) : Set (Tensor d) :=
  {x | ∃ z v, x = secantMap d r z v}

/-- The affine Zariski closure, as the common zero set of all vanishing polynomials. -/
def secant (d : ι → ℕ) (r : ℕ) : Set (Tensor d) :=
  {x | ∀ q : Poly d, (∀ y ∈ sums d r, eval y q = 0) → eval x q = 0}

def Equation (d : ι → ℕ) (r k : ℕ) (p : Poly d) :=
  p.IsHomogeneous k ∧ ∀ x ∈ secant d r, eval x p = 0

def NoEquation (d : ι → ℕ) (r k : ℕ) := ∀ p : Poly d, Equation d r k p → p = 0

theorem closure_iff (p : Poly d) :
    (∀ x ∈ secant d r, eval x p = 0) ↔ Vanishes r (fun x => eval x p) := by
  constructor
  · intro h z v
    exact h _ (fun q hq => hq _ ⟨z,v,rfl⟩)
  · intro h x hx
    apply hx p
    rintro _ ⟨z,v,rfl⟩
    exact h z v

private theorem word_form {T : Type} [Fintype T] (x : Word d T) (c : ℂ) :
    ∃ f : Form d T, Diag univ f ∧ ∀ v, diagonal f v =
      c * ∏ j, v (fun i => x i j) := by
  let G := Perm T
  let mass (y w : Word d T) := if y = w then c / Fintype.card G else 0
  let a (p : Perm T) := move (fun _ => p) x
  let f (y : Word d T) := ∑ p : Perm T, mass y (a p)
  refine ⟨f,?_,?_⟩
  · intro q _ y
    refine Fintype.sum_equiv (Equiv.mulRight q⁻¹) _ _ fun p => ?_
    have e : move (fun _ => q) y = a p ↔ y = a (p * q⁻¹) := by
      rw [← (shuffle (d := d) (fun _ => q)).injective.eq_iff (a := y)]
      change _ ↔ move (fun _ => q) y = move (fun _ => q) (a (p * q⁻¹))
      have ha : move (fun _ => q) (a (p * q⁻¹)) = a p := by
        funext i j
        simp [a,move]
      rw [ha]
    change mass _ _ = mass y (a (p * q⁻¹))
    unfold mass
    by_cases he : y = a (p * q⁻¹)
    · rw [ite_eq_left (e.mpr he),ite_eq_left he]
    · rw [ite_eq_right (mt e.mp he),ite_eq_right he]
  · intro v
    unfold diagonal ml f
    simp_rw [sum_mul]
    rw [sum_comm]
    have h (p : Perm T) : (∑ y : Word d T,
        (mass y (a p)) * ∏ j, v (fun i => y i j)) =
        c / Fintype.card G * ∏ j, v (fun i => x i j) := by
      simp only [mass,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
      exact congrArg (c / Fintype.card G * ·) (Equiv.prod_comp p (fun j => v (fun i => x i j)))
    simp_rw [h]
    rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc]
    have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    change (Fintype.card G : ℂ) * (c / Fintype.card G) * _ = _
    rw [mul_div_cancel₀ _ hn]

theorem support_degree {σ : Type} [Fintype σ] {p : MvPolynomial σ ℂ}
    (h : p.IsHomogeneous k) {m} (hm : m ∈ p.support) : ∑ i, m i = k := by
  rw [← Finsupp.degree_eq_sum,Finsupp.degree_eq_weight_one]
  exact h (mem_support_iff.mp hm)

theorem polarization (p : Poly d) (hp : p.IsHomogeneous k) :
    ∃ f : Form d (Fin k), Diag univ f ∧ ∀ v, diagonal f v = eval v p := by
  have one (m : ↥p.support) : ∃ f : Form d (Fin k), Diag univ f ∧
      ∀ v, diagonal f v = eval v (monomial m.val (p.coeff m.val)) := by
    let e := Fintype.equivOfCardEq (show Fintype.card (Fin k) =
        Fintype.card (Σ i, Fin (m.val i)) by simp [Fintype.card_sigma,support_degree hp m.property])
    let x : Word d (Fin k) := fun i j => (e j).1 i
    obtain ⟨f,hf,h⟩ := word_form x (p.coeff m.val)
    refine ⟨f,hf,fun v => ?_⟩
    rw [h, eval_monomial,Finsupp.prod_fintype _ _ (by simp)]
    have he := Equiv.prod_comp e (fun b => v b.1)
    rw [Fintype.prod_sigma] at he
    simpa [x] using congrArg (p.coeff m.val * ·) he
  choose g hg he using one
  refine ⟨fun x => ∑ m, g m x, ?_, ?_⟩
  · intro q hq x
    exact sum_congr rfl fun m _ => hg m q hq x
  · intro v
    conv => rhs; rw [p.as_sum,← sum_attach,map_sum]
    unfold diagonal ml
    simp_rw [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun m _ => he m v

theorem exclude {n : ℕ} (plan : Plan d k n) (hr : n ≤ r) : NoEquation d r k := by
  intro p h
  obtain ⟨f,hf,e⟩ := polarization p h.1
  have z := (closure_iff p).mp h.2
  have h0 := plan.zero (Fintype.card_fin _) hr hf (by intro a v; rw [e];exact z a v)
  apply MvPolynomial.funext
  intro v
  rw [← e,h0]
  simp [diagonal,ml]

theorem elementary (d : ι → ℕ) (h : k ≤ r) : NoEquation d r k :=
  exclude (singletons d k) h

end SecantDegree
