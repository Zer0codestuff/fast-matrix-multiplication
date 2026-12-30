module
public import StrongListColoring.Omega

/-! A recursive polynomial inverse on the bracket filtration. -/
@[expose] public section
noncomputable section
namespace StrongListColoring

open MvPolynomial
open scoped Classical
variable {K V : Type*} [Field K]

theorem omega_sub (u v : V) (a b : ℕ) (f g : MvPolynomial V K) :
    Ω u v a b (f-g) = Ω u v a b f - Ω u v a b g := by
  simp only [Ω, map_sub]
  ring

theorem omega_scale (u v : V) (a b : ℕ) (c : K) (f : MvPolynomial V K) :
    Ω u v a b (C c * f) = C c * Ω u v a b f := by
  simp only [Ω, pderiv_C_mul]
  ring

theorem Bounded.vanish {d : V → ℕ} {f : MvPolynomial V K} (hf : Bounded d f)
    {i : V} (hi : d i = 0) : pderiv i f = 0 := by
  ext m
  rw [coeff_pderiv]
  have h : m + Finsupp.single i 1 ∉ f.support := by
    intro hm
    have := (monomial_le_degreeOf i hm).trans (hf i)
    simp [hi] at this
  simp [notMem_support_iff.mp h]

theorem omega_boundary {d : V → ℕ} {f : MvPolynomial V K} (hf : Bounded d f)
    {u v : V} (h : d u = 0 ∨ d v = 0) : Ω u v (d u) (d v) f = 0 := by
  rcases h with h | h
  · rw [Ω, pderiv_comm u v, hf.vanish h]
    simp [h]
  · simp [Ω, hf.vanish h, h]

def T (u v : V) (a b : ℕ) (f : MvPolynomial V K) := Ω u v (a+1) (b+1) (M u v f)

theorem T_sub (u v : V) (a b : ℕ) (f g : MvPolynomial V K) :
    T u v a b (f-g) = T u v a b f - T u v a b g := by rw [T, M, mul_sub, omega_sub]; rfl

theorem T_scale (u v : V) (a b : ℕ) (c : K) (f : MvPolynomial V K) :
    T u v a b (C c * f) = C c * T u v a b f := by rw [T, M, mul_left_comm, omega_scale]; rfl

/-- Polynomials generated from the identity by subtraction, scaling and multiplication by T. -/
inductive PolynomialIn (A : MvPolynomial V K → MvPolynomial V K) :
    (MvPolynomial V K → MvPolynomial V K) → Prop where
  | id : PolynomialIn A (fun x => x)
  | sub {B F} : PolynomialIn A B → PolynomialIn A F → PolynomialIn A (fun x => B x - F x)
  | scale (c : K) {B} : PolynomialIn A B → PolynomialIn A (fun x => C c * B x)
  | step {B} : PolynomialIn A B → PolynomialIn A (fun x => A (B x))

theorem PolynomialIn.comp {A B F : MvPolynomial V K → MvPolynomial V K}
    (hB : PolynomialIn A B) (hF : PolynomialIn A F) :
    PolynomialIn A (fun x => B (F x)) := by
  induction hB with
  | id => exact hF
  | sub _ _ hg hh => exact hg.sub hh
  | scale c _ hg => exact hg.scale c
  | step _ hg => exact hg.step

theorem PolynomialIn.commutes {B : MvPolynomial V K → MvPolynomial V K}
    {u v : V} {a b : ℕ} (h : PolynomialIn (T u v a b) B) (f : MvPolynomial V K) :
    T u v a b (B f) = B (T u v a b f) := by
  induction h with
  | id => rfl
  | sub _ _ hg hh => rw [T_sub, hg, hh]
  | scale c _ hg => rw [T_scale, hg]
  | step _ hg => exact congrArg (T u v a b) hg

def eigen (K : Type*) [Field K] (a b j : ℕ) : K :=
  ((j + 1) * (a + b + j + 2) : ℕ)

theorem filtration {u v : V} (huv : u ≠ v) (a b j : ℕ) (f : MvPolynomial V K) :
    T u v (a+j) (b+j) (D K u v ^ j * f) =
      C (eigen K a b j) * (D K u v ^ j * f) + D K u v ^ (j+1) * Ω u v a b f := by
  rw [T, M, ← mul_assoc, ← pow_succ', Nat.add_assoc a, Nat.add_assoc b, omega_power huv]
  rw [eigen, map_natCast]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
    Nat.cast_ofNat]
  ring

variable {p : ℕ} [Fact p.Prime]

theorem cast_pos_ne_zero {n : ℕ} (h : 0 < n) (hp : n < p) : (n : ZMod p) ≠ 0 :=
  fun hz => hp.not_ge (Nat.le_of_dvd h ((ZMod.natCast_eq_zero_iff ..).mp hz))

theorem eigen_ne_zero {a b j : ℕ} (h : a + j + (b+j) + 2 < p) :
    eigen (ZMod p) a b j ≠ 0 := by
  rw [eigen, Nat.cast_mul]
  exact mul_ne_zero (cast_pos_ne_zero (by omega) (by omega)) (cast_pos_ne_zero (by omega) (by omega))

theorem lower_degrees {u v : V} (huv : u ≠ v) (d : V → ℕ) (hu : d u ≠ 0) (hv : d v ≠ 0) :
    ∃ e, d = raise u v e ∧ d u = e u + 1 ∧ d v = e v + 1 := by
  let e (i : V) := d i - if i = u ∨ i = v then 1 else 0
  refine ⟨e, ?_, ?_, ?_⟩
  · funext i
    by_cases h : i = u
    · subst i; simp [e, raise, bump, huv]; omega
    by_cases g : i = v
    · subst i; simp [e, raise, bump, huv.symm]; omega
    simp [e, raise, bump, h, g]
  · simp [e]; omega
  · simp [e]; omega

/-- At step j, invert on D^j times the space of the remaining degrees d. -/
theorem inverse_filtered {u v : V} (huv : u ≠ v) (d : V → ℕ) (j : ℕ)
    (hp : d u + j + (d v + j) + 2 < p) :
    ∃ B : MvPolynomial V (ZMod p) → MvPolynomial V (ZMod p),
      PolynomialIn (T u v (d u+j) (d v+j)) B ∧
      ∀ f, Bounded d f →
        B (T u v (d u+j) (d v+j) (D (ZMod p) u v ^ j * f)) = D (ZMod p) u v ^ j * f := by
  let c := eigen (ZMod p) (d u) (d v) j
  have hc : c ≠ 0 := eigen_ne_zero hp
  have cancel (x : MvPolynomial V (ZMod p)) : C c⁻¹ * (C c * x) = x := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
  by_cases h : d u = 0 ∨ d v = 0
  · refine ⟨_, .scale c⁻¹ .id, fun f hf => ?_⟩
    rw [filtration huv, omega_boundary hf h, mul_zero, add_zero, cancel]
  push Not at h
  obtain ⟨e, he, hu, hv⟩ := lower_degrees huv d h.1 h.2
  obtain ⟨B, hB, hleft⟩ := inverse_filtered huv e (j+1) (by omega)
  rw [show e u + (j+1) = d u + j by omega,
      show e v + (j+1) = d v + j by omega] at hB hleft
  refine ⟨_, .scale c⁻¹ (.sub .id (hB.comp (.sub (.step .id) (.scale c .id)))), ?_⟩
  intro f hf
  let x := D (ZMod p) u v ^ j * f
  let y := D (ZMod p) u v ^ (j+1) * Ω u v (d u) (d v) f
  let A := T (K := ZMod p) u v (d u+j) (d v+j)
  have hy : B (A y) = y := by
    apply hleft
    rw [hu, hv]
    exact Bounded.omega (he ▸ hf)
  have hx : A x = C c * x + y := filtration huv _ _ _ _
  have aux : A (A x) - C c * A x = A y := by
    change T _ _ _ _ _ - C c * T _ _ _ _ _ = _
    rw [← T_scale, ← T_sub]
    change A (A x - C c * x) = _
    rw [hx, add_sub_cancel_left]
  change C c⁻¹ * (A x - B (A (A x) - C c * A x)) = x
  rw [aux, hy, hx, add_sub_cancel_right, cancel]
termination_by d u
decreasing_by omega

theorem polynomialInverse {u v : V} (huv : u ≠ v) (d : V → ℕ) (hp : d u + d v + 2 < p) :
    ∃ B : MvPolynomial V (ZMod p) → MvPolynomial V (ZMod p),
      PolynomialIn (T u v (d u) (d v)) B ∧
      ∀ f, Bounded d f → B (T u v (d u) (d v) f) = f ∧ T u v (d u) (d v) (B f) = f := by
  obtain ⟨B,hB,h⟩ := inverse_filtered huv d 0 hp
  simp only [pow_zero, one_mul, Nat.add_zero] at h
  exact ⟨B,hB, fun f hf => ⟨h f hf, (hB.commutes f).trans (h f hf)⟩⟩

end StrongListColoring
