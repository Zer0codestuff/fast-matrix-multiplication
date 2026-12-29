import SecantThreshold.Strassen

noncomputable section
namespace SecantThreshold
open Matrix Finset SecantDegree MvPolynomial

private abbrev T3 := Fin 3 × Fin 3 × Fin 3

/-- Explicit alternating symbol on Fin 3. -/
def eps3 (a : T3) : ℤ :=
  if a.1 = a.2.1 ∨ a.2.1 = a.2.2 ∨ a.1 = a.2.2 then 0
  else if (a.1 = 0 ∧ a.2.1 = 1) ∨ (a.1 = 1 ∧ a.2.1 = 2) ∨ (a.1 = 2 ∧ a.2.1 = 0) then 1 else -1

private theorem eps3_swap12 (a : T3) : eps3 (a.2.1, a.1, a.2.2) = -eps3 a := by
  rcases a with ⟨i, j, k⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

private theorem eps3_swap13 (a : T3) : eps3 (a.2.2, a.2.1, a.1) = -eps3 a := by
  rcases a with ⟨i, j, k⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

private theorem eps3_swap23 (a : T3) : eps3 (a.1, a.2.2, a.2.1) = -eps3 a := by
  rcases a with ⟨i, j, k⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

private theorem sum_eps3_invol (σ : Equiv.Perm T3) (hσ : ∀ a, eps3 (σ a) = -eps3 a)
    (f : T3 → ℂ) (hf : ∀ a, f (σ a) = f a) :
    ∑ a : T3, (eps3 a : ℂ) * f a = 0 := by
  let S := ∑ a : T3, (eps3 a : ℂ) * f a
  have eq : S = -S := by
    calc S
      _ = ∑ a : T3, (eps3 (σ a) : ℂ) * f (σ a) := (Equiv.sum_comp σ _).symm
      _ = ∑ a : T3, -((eps3 a : ℂ) * f a) := by
            refine sum_congr rfl fun a _ => ?_
            rw [hσ, Int.cast_neg, hf, neg_mul]
      _ = -S := by simp [S, sum_neg_distrib]
  change S = 0
  linear_combination eq / 2

private def sw12 : Equiv.Perm T3 :=
  { toFun := fun a => (a.2.1, a.1, a.2.2)
    invFun := fun a => (a.2.1, a.1, a.2.2)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

private def sw13 : Equiv.Perm T3 :=
  { toFun := fun a => (a.2.2, a.2.1, a.1)
    invFun := fun a => (a.2.2, a.2.1, a.1)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

private def sw23 : Equiv.Perm T3 :=
  { toFun := fun a => (a.1, a.2.2, a.2.1)
    invFun := fun a => (a.1, a.2.2, a.2.1)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- Explicit degree-4 budget-1 invariant on 3 x 3 x 3 tensors. -/
def Q4 : Poly (three 3) :=
  ∑ a : T3, ∑ b : T3, ∑ c : T3,
    C (((eps3 a * eps3 b * eps3 c : ℤ) : ℂ)) *
      (X (entry a.1 b.1 c.1) * X (entry a.2.1 b.2.1 0) *
       X (entry a.2.2 0 c.2.1) * X (entry 0 b.2.2 c.2.2))

theorem Q4_homogeneous : Q4.IsHomogeneous 4 := by
  unfold Q4
  refine IsHomogeneous.sum _ _ _ fun _ _ => IsHomogeneous.sum _ _ _ fun _ _ =>
    IsHomogeneous.sum _ _ _ fun _ _ => ?_
  apply IsHomogeneous.C_mul
  have hx (i j k : Fin 3) : (X (entry i j k) : Poly (three 3)).IsHomogeneous 1 :=
    isHomogeneous_X ℂ _
  simpa using (((hx _ _ _).mul (hx _ _ _)).mul (hx _ _ _)).mul (hx _ _ _)

private def perms3 : List (T3 × ℤ) :=
  [((0, 1, 2), 1), ((1, 2, 0), 1), ((2, 0, 1), 1),
   ((0, 2, 1), -1), ((2, 1, 0), -1), ((1, 0, 2), -1)]

private theorem sum_eps3_eq_list (f : T3 → ℤ) :
    ∑ a : T3, eps3 a * f a = (perms3.map fun t => t.2 * f t.1).sum := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_three, perms3, eps3]
  ring

private def witnessQ4Int (a b c : Fin 3) : ℤ :=
  if (a = 0 ∧ b = 0 ∧ c = 0) ∨ (a = 1 ∧ b = 1 ∧ c = 0) ∨
     (a = 2 ∧ b = 0 ∧ c = 1) ∨ (a = 0 ∧ b = 2 ∧ c = 2) then 1 else 0

private def witnessQ4 : Tensor (three 3) := fun c => (witnessQ4Int (c 0) (c 1) (c 2) : ℂ)

private theorem witnessQ4_val_int :
    (perms3.map fun a => (perms3.map fun b => (perms3.map fun c =>
      a.2 * (b.2 * (c.2 *
        (witnessQ4Int a.1.1 b.1.1 c.1.1 * witnessQ4Int a.1.2.1 b.1.2.1 0 *
         witnessQ4Int a.1.2.2 0 c.1.2.1 * witnessQ4Int 0 b.1.2.2 c.1.2.2)))).sum).sum).sum = 4 := by
  decide

private theorem entry_0 (a b c : Fin 3) : entry a b c 0 = a := rfl
private theorem entry_1 (a b c : Fin 3) : entry a b c 1 = b := rfl
private theorem entry_2 (a b c : Fin 3) : entry a b c 2 = c := rfl

theorem Q4_eval_witness : eval witnessQ4 Q4 = 4 := by
  have hterm (a b c : T3) :
      eval witnessQ4 (C (((eps3 a * eps3 b * eps3 c : ℤ) : ℂ)) *
        (X (entry a.1 b.1 c.1) * X (entry a.2.1 b.2.1 0) *
         X (entry a.2.2 0 c.2.1) * X (entry 0 b.2.2 c.2.2))) =
      ((eps3 a * (eps3 b * (eps3 c *
        (witnessQ4Int a.1 b.1 c.1 * witnessQ4Int a.2.1 b.2.1 0 *
         witnessQ4Int a.2.2 0 c.2.1 * witnessQ4Int 0 b.2.2 c.2.2))) : ℤ) : ℂ) := by
    simp only [map_mul, eval_C, eval_X, witnessQ4, entry_0, entry_1, entry_2, Int.cast_mul]
    ring
  have he : eval witnessQ4 Q4 =
      ((∑ a : T3, eps3 a * (∑ b : T3, eps3 b * (∑ c : T3, eps3 c *
        (witnessQ4Int a.1 b.1 c.1 * witnessQ4Int a.2.1 b.2.1 0 *
         witnessQ4Int a.2.2 0 c.2.1 * witnessQ4Int 0 b.2.2 c.2.2))) : ℤ) : ℂ) := by
    unfold Q4
    simp only [map_sum, hterm, Finset.mul_sum, Int.cast_sum]
  rw [he]
  have hi : (∑ a : T3, eps3 a * (∑ b : T3, eps3 b * (∑ c : T3, eps3 c *
      (witnessQ4Int a.1 b.1 c.1 * witnessQ4Int a.2.1 b.2.1 0 *
       witnessQ4Int a.2.2 0 c.2.1 * witnessQ4Int 0 b.2.2 c.2.2)))) = 4 := by
    simp_rw [sum_eps3_eq_list]
    exact witnessQ4_val_int
  rw [hi]
  norm_num

theorem Q4_ne_zero : Q4 ≠ 0 := by
  intro h
  have ev := Q4_eval_witness
  rw [h, map_zero] at ev
  norm_num at ev

private def Q4Sum (f : T3 → T3 → T3 → ℂ) : ℂ :=
  ∑ a : T3, ∑ b : T3, ∑ c : T3, ((eps3 a * eps3 b * eps3 c : ℤ) : ℂ) * f a b c

private theorem Q4Sum_add (f g : T3 → T3 → T3 → ℂ) :
    Q4Sum (fun a b c => f a b c + g a b c) = Q4Sum f + Q4Sum g := by
  simp [Q4Sum, mul_add, sum_add_distrib]

private theorem Q4Sum_smul (u : ℂ) (f : T3 → T3 → T3 → ℂ) :
    Q4Sum (fun a b c => u * f a b c) = u * Q4Sum f := by
  simp only [Q4Sum, Finset.mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

private theorem Q4Sum_vanish_a (σ : Equiv.Perm T3) (hσ : ∀ a, eps3 (σ a) = -eps3 a)
    (f : T3 → T3 → T3 → ℂ) (hf : ∀ a b c, f (σ a) b c = f a b c) : Q4Sum f = 0 := by
  unfold Q4Sum
  rw [sum_comm]
  refine sum_eq_zero fun b _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun c _ => ?_
  have eq : (∑ a : T3, ((eps3 a * eps3 b * eps3 c : ℤ) : ℂ) * f a b c) =
      (((eps3 b * eps3 c : ℤ) : ℂ)) * ∑ a : T3, (eps3 a : ℂ) * f a b c := by
    simp only [Finset.mul_sum, Int.cast_mul]
    refine sum_congr rfl fun a _ => ?_
    ring
  rw [eq, sum_eps3_invol σ hσ _ (fun a => hf a b c), mul_zero]

private theorem Q4Sum_vanish_b (σ : Equiv.Perm T3) (hσ : ∀ b, eps3 (σ b) = -eps3 b)
    (f : T3 → T3 → T3 → ℂ) (hf : ∀ a b c, f a (σ b) c = f a b c) : Q4Sum f = 0 := by
  unfold Q4Sum
  refine sum_eq_zero fun a _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun c _ => ?_
  have eq : (∑ b : T3, ((eps3 a * eps3 b * eps3 c : ℤ) : ℂ) * f a b c) =
      (((eps3 a * eps3 c : ℤ) : ℂ)) * ∑ b : T3, (eps3 b : ℂ) * f a b c := by
    simp only [Finset.mul_sum, Int.cast_mul]
    refine sum_congr rfl fun b _ => ?_
    ring
  rw [eq, sum_eps3_invol σ hσ _ (fun b => hf a b c), mul_zero]

private theorem Q4Sum_vanish_c (σ : Equiv.Perm T3) (hσ : ∀ c, eps3 (σ c) = -eps3 c)
    (f : T3 → T3 → T3 → ℂ) (hf : ∀ a b c, f a b (σ c) = f a b c) : Q4Sum f = 0 := by
  unfold Q4Sum
  refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
  have eq : (∑ c : T3, ((eps3 a * eps3 b * eps3 c : ℤ) : ℂ) * f a b c) =
      (((eps3 a * eps3 b : ℤ) : ℂ)) * ∑ c : T3, (eps3 c : ℂ) * f a b c := by
    simp only [Finset.mul_sum, Int.cast_mul]
    refine sum_congr rfl fun c _ => ?_
    ring
  rw [eq, sum_eps3_invol σ hσ _ (fun c => hf a b c), mul_zero]

theorem Q4_budget : Budget 1 Q4 := by
  intro T v
  let t1 (a b c : T3) := T (entry a.1 b.1 c.1)
  let t2 (a b : T3) := T (entry a.2.1 b.2.1 0)
  let t3 (a c : T3) := T (entry a.2.2 0 c.2.1)
  let t4 (b c : T3) := T (entry 0 b.2.2 c.2.2)
  let r1 (a b c : T3) := v 0 a.1 * v 1 b.1 * v 2 c.1
  let r2 (a b : T3) := v 0 a.2.1 * v 1 b.2.1 * v 2 (0 : Fin 3)
  let r3 (a c : T3) := v 0 a.2.2 * v 1 (0 : Fin 3) * v 2 c.2.1
  let r4 (b c : T3) := v 0 (0 : Fin 3) * v 1 b.2.2 * v 2 c.2.2
  let c0 := Q4Sum (fun a b c => t1 a b c * t2 a b * t3 a c * t4 b c)
  let c1 := Q4Sum (fun a b c =>
    r1 a b c * t2 a b * t3 a c * t4 b c + t1 a b c * r2 a b * t3 a c * t4 b c +
    t1 a b c * t2 a b * r3 a c * t4 b c + t1 a b c * t2 a b * t3 a c * r4 b c)
  refine ⟨Polynomial.C c0 + Polynomial.C c1 * Polynomial.X, ?_, ?_⟩
  · exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  · intro z
    have hz12 (x3 : Fin 3 → T3 → ℂ) (x4 : T3 → T3 → ℂ) :
        Q4Sum (fun a b c => r1 a b c * r2 a b * x3 a.2.2 c * x4 b c) = 0 :=
      Q4Sum_vanish_a sw12 eps3_swap12 _ fun a b c => by
        simp only [sw12, Equiv.coe_fn_mk, r1, r2]; ring
    have hz13 (x2 : Fin 3 → T3 → ℂ) (x4 : T3 → T3 → ℂ) :
        Q4Sum (fun a b c => r1 a b c * x2 a.2.1 b * r3 a c * x4 b c) = 0 :=
      Q4Sum_vanish_a sw13 eps3_swap13 _ fun a b c => by
        simp only [sw13, Equiv.coe_fn_mk, r1, r3]; ring
    have hz23 (x1 : Fin 3 → T3 → T3 → ℂ) (x4 : T3 → T3 → ℂ) :
        Q4Sum (fun a b c => x1 a.1 b c * r2 a b * r3 a c * x4 b c) = 0 :=
      Q4Sum_vanish_a sw23 eps3_swap23 _ fun a b c => by
        simp only [sw23, Equiv.coe_fn_mk, r2, r3]; ring
    have hz14 (x2 : T3 → Fin 3 → ℂ) (x3 : T3 → T3 → ℂ) :
        Q4Sum (fun a b c => r1 a b c * x2 a b.2.1 * x3 a c * r4 b c) = 0 :=
      Q4Sum_vanish_b sw13 eps3_swap13 _ fun a b c => by
        simp only [sw13, Equiv.coe_fn_mk, r1, r4]; ring
    have hz24 (x1 : T3 → Fin 3 → T3 → ℂ) (x3 : T3 → T3 → ℂ) :
        Q4Sum (fun a b c => x1 a b.1 c * r2 a b * x3 a c * r4 b c) = 0 :=
      Q4Sum_vanish_b sw23 eps3_swap23 _ fun a b c => by
        simp only [sw23, Equiv.coe_fn_mk, r2, r4]; ring
    have hz34 (x1 : T3 → T3 → Fin 3 → ℂ) (x2 : T3 → T3 → ℂ) :
        Q4Sum (fun a b c => x1 a b c.1 * x2 a b * r3 a c * r4 b c) = 0 :=
      Q4Sum_vanish_c sw23 eps3_swap23 _ fun a b c => by
        simp only [sw23, Equiv.coe_fn_mk, r3, r4]; ring
    have heval : eval (T + z • rankOne v) Q4 =
        Q4Sum (fun a b c =>
          (t1 a b c + z * r1 a b c) * (t2 a b + z * r2 a b) *
          (t3 a c + z * r3 a c) * (t4 b c + z * r4 b c)) := by
      unfold Q4 Q4Sum
      simp only [map_sum, map_mul, eval_C, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        rankOne, Fin.prod_univ_three, entry_0, entry_1, entry_2, t1, t2, t3, t4, r1, r2, r3, r4]
    have hexp :
        Q4Sum (fun a b c =>
          (t1 a b c + z * r1 a b c) * (t2 a b + z * r2 a b) *
          (t3 a c + z * r3 a c) * (t4 b c + z * r4 b c)) =
        Q4Sum (fun a b c =>
          (t1 a b c * t2 a b * t3 a c * t4 b c) +
          z * (r1 a b c * t2 a b * t3 a c * t4 b c + t1 a b c * r2 a b * t3 a c * t4 b c +
               t1 a b c * t2 a b * r3 a c * t4 b c + t1 a b c * t2 a b * t3 a c * r4 b c) +
          z^2 * (r1 a b c * r2 a b * t3 a c * t4 b c) +
          z^2 * (r1 a b c * t2 a b * r3 a c * t4 b c) +
          z^2 * (t1 a b c * r2 a b * r3 a c * t4 b c) +
          z^2 * (r1 a b c * t2 a b * t3 a c * r4 b c) +
          z^2 * (t1 a b c * r2 a b * t3 a c * r4 b c) +
          z^2 * (t1 a b c * t2 a b * r3 a c * r4 b c) +
          z^3 * (r1 a b c * r2 a b * r3 a c * t4 b c) +
          z^3 * (r1 a b c * r2 a b * t3 a c * r4 b c) +
          z^3 * (r1 a b c * t2 a b * r3 a c * r4 b c) +
          z^3 * (t1 a b c * r2 a b * r3 a c * r4 b c) +
          z^4 * (r1 a b c * r2 a b * r3 a c * r4 b c)) := by
      unfold Q4Sum
      refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
      ring
    rw [heval, hexp]
    simp only [Q4Sum_add, Q4Sum_smul]
    have h1 : Q4Sum (fun a b c => r1 a b c * r2 a b * t3 a c * t4 b c) = 0 :=
      hz12 (fun i c => T (entry i 0 c.2.1)) t4
    have h2 : Q4Sum (fun a b c => r1 a b c * t2 a b * r3 a c * t4 b c) = 0 :=
      hz13 (fun i b => T (entry i b.2.1 0)) t4
    have h3 : Q4Sum (fun a b c => t1 a b c * r2 a b * r3 a c * t4 b c) = 0 :=
      hz23 (fun i b c => T (entry i b.1 c.1)) t4
    have h4 : Q4Sum (fun a b c => r1 a b c * t2 a b * t3 a c * r4 b c) = 0 :=
      hz14 (fun a j => T (entry a.2.1 j 0)) t3
    have h5 : Q4Sum (fun a b c => t1 a b c * r2 a b * t3 a c * r4 b c) = 0 :=
      hz24 (fun a j c => T (entry a.1 j c.1)) t3
    have h6 : Q4Sum (fun a b c => t1 a b c * t2 a b * r3 a c * r4 b c) = 0 :=
      hz34 (fun a b k => T (entry a.1 b.1 k)) t2
    have h7 : Q4Sum (fun a b c => r1 a b c * r2 a b * r3 a c * t4 b c) = 0 :=
      hz12 (fun i c => v 0 i * v 1 (0 : Fin 3) * v 2 c.2.1) t4
    have h8 : Q4Sum (fun a b c => r1 a b c * r2 a b * t3 a c * r4 b c) = 0 :=
      hz12 (fun i c => T (entry i 0 c.2.1)) r4
    have h9 : Q4Sum (fun a b c => r1 a b c * t2 a b * r3 a c * r4 b c) = 0 :=
      hz13 (fun i b => T (entry i b.2.1 0)) r4
    have h10 : Q4Sum (fun a b c => t1 a b c * r2 a b * r3 a c * r4 b c) = 0 :=
      hz23 (fun i b c => T (entry i b.1 c.1)) r4
    have h11 : Q4Sum (fun a b c => r1 a b c * r2 a b * r3 a c * r4 b c) = 0 :=
      hz12 (fun i c => v 0 i * v 1 (0 : Fin 3) * v 2 c.2.1) r4
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
      Polynomial.eval_X]
    simp only [mul_zero, add_zero]
    have hc0 : Q4Sum (fun a b c => t1 a b c * t2 a b * t3 a c * t4 b c) = c0 := rfl
    have hc1 : c1 =
        Q4Sum (fun a b c => r1 a b c * t2 a b * t3 a c * t4 b c) +
        Q4Sum (fun a b c => t1 a b c * r2 a b * t3 a c * t4 b c) +
        Q4Sum (fun a b c => t1 a b c * t2 a b * r3 a c * t4 b c) +
        Q4Sum (fun a b c => t1 a b c * t2 a b * t3 a c * r4 b c) := by
      simp only [c1, Q4Sum_add]
    rw [hc0, hc1]
    ring

private theorem Budget.mono {D : Fin 3 → ℕ} {a b : ℕ} {F : Poly D}
    (hab : a ≤ b) (h : Budget a F) : Budget b F := by
  intro T v
  obtain ⟨g, hg, e⟩ := h T v
  exact ⟨g, hg.trans hab, e⟩

/-- Unconditional lower bound P_a(3) >= floor(9*a/2) for every integer a >= 0. -/
theorem dim_three_lower (a : ℕ) :
    ∃ F : Poly (three 3), F ≠ 0 ∧ F.IsHomogeneous (9 * a / 2) ∧ Budget a F := by
  by_cases he : a % 2 = 0
  · refine ⟨(G 3) ^ (a / 2), pow_ne_zero _ (G_ne_zero (by decide)), ?_, ?_⟩
    · have hdeg : 3 * 3 * (a / 2) = 9 * a / 2 := by omega
      exact hdeg ▸ (G_homogeneous 3).pow (a / 2)
    · exact ((G_budget 3).pow (a / 2)).mono (by omega)
  · refine ⟨(G 3) ^ (a / 2) * Q4, mul_ne_zero (pow_ne_zero _ (G_ne_zero (by decide))) Q4_ne_zero,
      ?_, ?_⟩
    · have hdeg : 3 * 3 * (a / 2) + 4 = 9 * a / 2 := by omega
      exact hdeg ▸ ((G_homogeneous 3).pow (a / 2)).mul Q4_homogeneous
    · exact (((G_budget 3).pow (a / 2)).mul Q4_budget).mono (by omega)

/-- Unconditional vanishing order m along any affine line through a sum of 4 pure tensors. -/
def VanishesOrderOnSigma4 (m : ℕ) (F : Poly (three 3)) : Prop :=
  ∀ (Y : Tensor (three 3)) (w : Fin 4 → ℂ) (v : Fin 4 → Factors (three 3)),
    ∃ g : Polynomial ℂ, ∀ t : ℂ,
      eval (t • Y + secantMap (three 3) 4 w v) F = t ^ m * g.eval t

private def scaleFirst (c : ℂ) (v : Factors (three 3)) : Factors (three 3) :=
  Fin.cases (c • v 0) (fun i => v i.succ)

private theorem rankOne_scaleFirst (c : ℂ) (v : Factors (three 3)) :
    rankOne (scaleFirst c v) = c • rankOne v := by
  have h0 : scaleFirst c v 0 = c • v 0 := rfl
  have h1 : scaleFirst c v 1 = v 1 := rfl
  have h2 : scaleFirst c v 2 = v 2 := rfl
  funext x
  simp only [rankOne, Fin.prod_univ_three, h0, h1, h2, Pi.smul_apply, smul_eq_mul]
  ring

set_option maxHeartbeats 400000 in
theorem vanish_order_sigma4 {p a : ℕ} {F : Poly (three 3)}
    (hh : F.IsHomogeneous p) (hb : Budget a F) :
    VanishesOrderOnSigma4 (p - 4 * a) F := by
  intro Y w v
  let φ : BasisIdx (three 3) → MvPolynomial (Fin 5) ℂ := fun c =>
    X 0 * C (Y c) + ∑ j : Fin 4, X j.succ * C (w j * rankOne (v j) c)
  let H : MvPolynomial (Fin 5) ℂ := aeval φ F
  have hhom : H.IsHomogeneous p := by
    have hφ : ∀ c, (φ c).IsHomogeneous 1 := fun c => by
      refine ((isHomogeneous_X ℂ 0).mul (isHomogeneous_C _ _)).add
        (IsHomogeneous.sum _ _ _ fun j _ => ?_)
      exact (isHomogeneous_X ℂ j.succ).mul (isHomogeneous_C _ _)
    have has : H = ∑ m ∈ F.support, C (F.coeff m) * ∏ c : BasisIdx (three 3), (φ c) ^ m c := by
      unfold H
      conv_lhs => rw [F.as_sum]
      simp only [map_sum, aeval_monomial, algebraMap_eq]
      refine sum_congr rfl fun m _ => ?_
      congr 1
      exact Finsupp.prod_fintype _ _ (fun _ => pow_zero _)
    rw [has]
    refine IsHomogeneous.sum _ _ _ fun m hm => ?_
    apply IsHomogeneous.C_mul
    have hprod := IsHomogeneous.prod univ (fun c => (φ c) ^ m c) (fun c => m c)
      (fun c _ => by simpa using (hφ c).pow (m c))
    rwa [support_degree hh hm] at hprod
  have hevalH (y : Fin 5 → ℂ) :
      eval y H = eval (y 0 • Y + ∑ j : Fin 4, (y j.succ * w j) • rankOne (v j)) F := by
    have hgen : ∀ P : Poly (three 3), eval y (aeval φ P) = eval (fun c => eval y (φ c)) P := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C c => simp
      | add p1 p2 ih1 ih2 => simp [ih1, ih2]
      | mul_X p1 c ih => simp [ih]
    rw [show H = aeval φ F from rfl, hgen]
    apply congrArg (fun T => eval T F)
    funext c
    simp [φ, Finset.sum_apply, mul_assoc]
  have hdeg_var (j : Fin 4) (m : Fin 5 →₀ ℕ) (hm : m ∈ H.support) : m j.succ ≤ a := by
    by_contra! hgt
    let d := m j.succ
    let Pd : MvPolynomial (Fin 5) ℂ :=
      ∑ m' ∈ H.support with m' j.succ = d, monomial (m'.erase j.succ) (H.coeff m')
    have hPd_ne : Pd ≠ 0 := by
      intro hz
      have hcoeff := congrArg (fun P => P.coeff (m.erase j.succ)) hz
      simp only [Pd, coeff_sum, coeff_monomial, AddMonoidAlgebra.coeff_zero] at hcoeff
      rw [Finset.sum_eq_single m] at hcoeff
      · simp at hcoeff
        exact (mem_support_iff.mp hm) hcoeff
      · intro m' hm' hne
        have heq : m'.erase j.succ ≠ m.erase j.succ := by
          intro h
          apply hne
          ext i
          by_cases hi : i = j.succ
          · subst hi; exact (mem_filter.mp hm').2
          · have := congrArg (fun f : Fin 5 →₀ ℕ => f i) h
            simpa [Finsupp.erase_ne hi] using this
        simp [heq.symm]
      · intro hm_not
        exact (hm_not (mem_filter.mpr ⟨hm, rfl⟩)).elim
    have hPd_zero : Pd = 0 := by
      apply MvPolynomial.funext
      intro y
      rw [map_zero]
      let Qy : Polynomial ℂ :=
        ∑ m' ∈ H.support,
          Polynomial.C (H.coeff m' * ∏ i ∈ univ.erase j.succ, y i ^ m' i) *
            Polynomial.X ^ (m' j.succ)
      let T0 : Tensor (three 3) :=
        y 0 • Y + ∑ i ∈ univ.erase j, (y i.succ * w i) • rankOne (v i)
      obtain ⟨g, hga, hg⟩ := hb T0 (scaleFirst (w j) (v j))
      have hQy_eval (z : ℂ) : Qy.eval z = g.eval z := by
        have h1 : Qy.eval z = eval (Function.update y j.succ z) H := by
          rw [MvPolynomial.eval_eq']
          simp only [Qy, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X]
          refine sum_congr rfl fun m' _ => ?_
          rw [← Finset.mul_prod_erase univ _ (mem_univ j.succ)]
          have hprod : ∏ i ∈ univ.erase j.succ, (Function.update y j.succ z i) ^ m' i =
              ∏ i ∈ univ.erase j.succ, y i ^ m' i :=
            prod_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]
          rw [hprod, Function.update_self]
          ring
        rw [h1, hevalH]
        have h0 : Function.update y j.succ z 0 = y 0 :=
          Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
        have hsum : (∑ i : Fin 4, (Function.update y j.succ z i.succ * w i) • rankOne (v i)) =
            (∑ i ∈ univ.erase j, (y i.succ * w i) • rankOne (v i)) +
              z • rankOne (scaleFirst (w j) (v j)) := by
          rw [← Finset.add_sum_erase univ _ (mem_univ j), add_comm]
          congr 1
          · refine sum_congr rfl fun i hi => ?_
            have hne : i.succ ≠ j.succ := fun e => (mem_erase.mp hi).1 (Fin.succ_injective _ e)
            rw [Function.update_of_ne hne]
          · rw [Function.update_self, rankOne_scaleFirst, smul_smul]
        rw [h0, hsum, ← add_assoc]
        exact hg z
      have hpeq : Qy = g := Polynomial.funext hQy_eval
      have hcoef : Qy.coeff d = 0 := by
        rw [hpeq]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hga hgt)
      have heval_Pd : eval y Pd = Qy.coeff d := by
        unfold Pd Qy
        rw [map_sum, Finset.sum_filter]
        change _ = (Polynomial.lcoeff ℂ d) _
        rw [map_sum]
        refine sum_congr rfl fun m' _ => ?_
        change (if m' j.succ = d then eval y (monomial (m'.erase j.succ) (H.coeff m')) else 0) =
          (Polynomial.C (H.coeff m' * ∏ i ∈ univ.erase j.succ, y i ^ m' i) *
            Polynomial.X ^ (m' j.succ)).coeff d
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases hmj : m' j.succ = d
        · rw [ite_eq_left hmj, ite_eq_left hmj.symm, mul_one, eval_monomial]
          congr 1
          rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            ← Finset.mul_prod_erase univ _ (mem_univ j.succ), Finsupp.erase_same, pow_zero, one_mul]
          exact prod_congr rfl fun i hi => by rw [Finsupp.erase_ne (mem_erase.mp hi).1]
        · rw [ite_eq_right hmj, ite_eq_right (Ne.symm hmj), mul_zero]
      rw [heval_Pd, hcoef]
    exact hPd_ne hPd_zero
  have hm0 (m : Fin 5 →₀ ℕ) (hm : m ∈ H.support) : p - 4 * a ≤ m 0 := by
    have hsum : ∑ i : Fin 5, m i = p := support_degree hhom hm
    rw [Fin.sum_univ_five] at hsum
    have h1 : m 1 ≤ a := hdeg_var 0 m hm
    have h2 : m 2 ≤ a := hdeg_var 1 m hm
    have h3 : m 3 ≤ a := hdeg_var 2 m hm
    have h4 : m 4 ≤ a := hdeg_var 3 m hm
    omega
  refine ⟨∑ m ∈ H.support, Polynomial.C (H.coeff m) * Polynomial.X ^ (m 0 - (p - 4 * a)), ?_⟩
  intro t
  let ft : Fin 5 → ℂ := Fin.cons t (fun _ : Fin 4 => (1 : ℂ))
  have hev : eval (t • Y + secantMap (three 3) 4 w v) F = eval ft H := by
    rw [hevalH]
    apply congrArg (fun T => eval T F)
    funext c
    simp [ft, secantMap, Finset.sum_apply]
  rw [hev, MvPolynomial.eval_eq']
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Finset.mul_sum]
  have hf0 : ft 0 = t := rfl
  have hf1 : ft 1 = 1 := rfl
  have hf2 : ft 2 = 1 := rfl
  have hf3 : ft 3 = 1 := rfl
  have hf4 : ft 4 = 1 := rfl
  refine sum_congr rfl fun m hm => ?_
  rw [Fin.prod_univ_five, hf0, hf1, hf2, hf3, hf4]
  simp only [one_pow, mul_one]
  rw [mul_comm (t ^ (p - 4 * a)), mul_assoc, ← pow_add, Nat.sub_add_cancel (hm0 m hm)]

private theorem eval_smul_hom {p : ℕ} {F : Poly (three 3)} (hh : F.IsHomogeneous p)
    (t : ℂ) (T : Tensor (three 3)) : eval (t • T) F = t ^ p * eval T F := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine sum_congr rfl fun m hm => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, support_degree hh hm]
  ring

/-- Divisibility by (G 3)^(p - 4*a) immediately yields p <= floor(9*a/2). -/
theorem dim_three_upper_of_div {p a : ℕ} {F : Poly (three 3)}
    (hne : F ≠ 0) (hh : F.IsHomogeneous p) (hdiv : (G 3) ^ (p - 4 * a) ∣ F) :
    p ≤ 9 * a / 2 := by
  obtain ⟨H, hFH⟩ := hdiv
  have ex : ∃ T : Tensor (three 3), eval T F ≠ 0 := by
    by_contra! hz
    exact hne (MvPolynomial.funext fun T => by rw [hz T, map_zero])
  obtain ⟨T, hT⟩ := ex
  let P1 : Polynomial ℂ := Polynomial.C (eval T F) * Polynomial.X ^ p
  let P2 : Polynomial ℂ :=
    Polynomial.C (eval T (G 3) ^ (p - 4 * a)) * Polynomial.X ^ (9 * (p - 4 * a)) *
      ∑ m ∈ H.support, Polynomial.C (H.coeff m * ∏ c, T c ^ m c) *
        Polynomial.X ^ (∑ c, m c)
  have hpeq : P1 = P2 := by
    apply Polynomial.funext
    intro t
    have h1 : eval (t • T) F = P1.eval t := by
      rw [eval_smul_hom hh]
      simp only [P1, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      ring
    have h2 : eval (t • T) ((G 3) ^ (p - 4 * a)) =
        (Polynomial.C (eval T (G 3) ^ (p - 4 * a)) * Polynomial.X ^ (9 * (p - 4 * a))).eval t := by
      have hg : ((G 3) ^ (p - 4 * a)).IsHomogeneous (9 * (p - 4 * a)) :=
        (G_homogeneous 3).pow (p - 4 * a)
      rw [eval_smul_hom hg, map_pow]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      ring
    have h3 : eval (t • T) H =
        (∑ m ∈ H.support, Polynomial.C (H.coeff m * ∏ c, T c ^ m c) *
          Polynomial.X ^ (∑ c, m c)).eval t := by
      rw [MvPolynomial.eval_eq']
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Pi.smul_apply, smul_eq_mul, mul_pow,
        Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      refine sum_congr rfl fun m _ => ?_
      ring
    calc P1.eval t
      _ = eval (t • T) F := h1.symm
      _ = eval (t • T) ((G 3) ^ (p - 4 * a)) * eval (t • T) H := by rw [hFH, map_mul]
      _ = P2.eval t := by simp only [P2, Polynomial.eval_mul, h2, h3]
  have hP1_ne : P1 ≠ 0 := by
    intro hz
    have := congrArg (fun Q : Polynomial ℂ => Q.eval 1) hz
    simp [P1, hT] at this
  have hdeg1 : P1.natDegree = p := by
    simp [P1, Polynomial.natDegree_C_mul_X_pow _ _ hT]
  have hdivX : Polynomial.X ^ (9 * (p - 4 * a)) ∣ P1 := by
    rw [hpeq]
    refine ⟨Polynomial.C (eval T (G 3) ^ (p - 4 * a)) *
      ∑ m ∈ H.support, Polynomial.C (H.coeff m * ∏ c, T c ^ m c) *
        Polynomial.X ^ (∑ c, m c), ?_⟩
    simp only [P2]
    ring
  have hle : 9 * (p - 4 * a) ≤ p := by
    have := Polynomial.natDegree_le_of_dvd hdivX hP1_ne
    rwa [Polynomial.natDegree_X_pow, hdeg1] at this
  omega

/-- Smooth hypersurface divisibility for the degree-9 Strassen hypersurface V(G 3) = sigma_4. -/
def StrassenDivisibility : Prop :=
  ∀ {p m : ℕ} {F : Poly (three 3)},
    F ≠ 0 → F.IsHomogeneous p → VanishesOrderOnSigma4 m F → (G 3) ^ m ∣ F

/-- Exact characterization P_a(3) = floor(9*a/2) for every a >= 0. -/
theorem dim_three_exact (hdiv : StrassenDivisibility) (a : ℕ) :
    (∃ F : Poly (three 3), F ≠ 0 ∧ F.IsHomogeneous (9 * a / 2) ∧ Budget a F) ∧
    (∀ p : ℕ, ∀ F : Poly (three 3), F ≠ 0 → F.IsHomogeneous p → Budget a F → p ≤ 9 * a / 2) :=
  ⟨dim_three_lower a, fun _ _ hne hh hb =>
    dim_three_upper_of_div hne hh (hdiv hne hh (vanish_order_sigma4 hh hb))⟩

end SecantThreshold
