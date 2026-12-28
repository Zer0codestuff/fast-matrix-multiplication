module

public import BinaryMatroid.Uniform
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace BinaryMatroid
open Finset

abbrev Cube (n : ℕ) := Word Bit n
variable {n m h j : ℕ} {F : Type}

/-- Each factor is the affine literal z or 1-z in zero-one coordinates. -/
def term (S : Finset (Fin n)) (v u : Cube n) : ℝ :=
  ∏ i ∈ S, if u i = v i then 1 else 0

theorem literal_affine (u v : Bit) :
    (if u = v then (1 : ℝ) else 0) = if v = 1 then (u.val : ℝ) else 1 - (u.val : ℝ) := by
  have cases : ∀ b : Bit, b = 0 ∨ b = 1 := by decide
  rcases cases u with rfl | rfl <;> rcases cases v with rfl | rfl <;> norm_num [show (1 : Bit).val = 1 by decide]

/-- Linear combinations of squarefree products of at most j affine literals. -/
def polys (n j : ℕ) := Submodule.span ℝ
  {f : Cube n → ℝ | ∃ S : Finset (Fin n), S.card ≤ j ∧ ∃ v, f = term S v}

def block (i : Fin m) (h : ℕ) : Finset (Fin (m*h)) :=
  univ.image fun l : Fin h => finProdFinEquiv (i,l)

theorem block_card (i : Fin m) : (block i h).card = h := by
  unfold block
  rw [card_image_of_injective _ (fun _ _ he => congrArg Prod.snd (finProdFinEquiv.injective he))]
  simp

def polynomial (m h : ℕ) (η : ℝ) (v : Cube (m*h)) (u : Cube (m*h)) : ℝ :=
  (∑ i : Fin m, (1 - term (block i h) v u)) / m - η

theorem degree_bound (hj : h ≤ j) (η : ℝ) (v : Cube (m*h)) :
    polynomial m h η v ∈ polys (m*h) j := by
  let L := polys (m*h) j
  have one : (fun _ => (1 : ℝ)) ∈ L := by
    exact Submodule.subset_span ⟨∅,by simp,v,by ext; simp [term]⟩
  have t : ∀ i : Fin m, term (block i h) v ∈ L :=
    fun i => Submodule.subset_span ⟨_,(block_card _).le.trans hj,_,rfl⟩
  have hs : (∑ i : Fin m, ((fun _ => (1 : ℝ)) - term (block i h) v)) ∈ L :=
    L.sum_mem fun i _ => L.sub_mem one (t i)
  have e := L.sub_mem (L.smul_mem (m : ℝ)⁻¹ hs) (L.smul_mem η one)
  convert e using 1
  ext u
  simp [polynomial,Finset.sum_apply,div_eq_inv_mul]

theorem polynomial_eval (bin : F ≃ Word Bit h) (x y : Word F m) (η : ℝ) :
    polynomial m h η (serialize bin y) (serialize bin x) = (dist x y : ℝ) / m - η := by
  classical
  have t (i : Fin m) :
      1 - term (block i h) (serialize bin y) (serialize bin x) =
        if x i ≠ y i then (1 : ℝ) else 0 := by
    have e : (∀ j ∈ block i h, serialize bin x j = serialize bin y j) ↔ x i = y i := by
      rw [block, Finset.forall_mem_image]
      simp only [Finset.mem_univ,forall_const,serialize,Equiv.symm_apply_apply]
      exact funext_iff.symm.trans bin.injective.eq_iff
    rw [term, prod_boole]
    by_cases hxy : x i = y i <;> simp [e,hxy]
  simp_rw [polynomial,t]
  rw [sum_boole]
  have e : dist x y = (univ.filter fun i => x i ≠ y i).card := by
    rw [dist, ← Set.ncard_coe_finset]
    congr 1
    ext
    simp
  rw [e]

def kernel (r : ℝ) (v u : Bit) : ℝ := if u = v then 1-(1-r)/2 else (1-r)/2

/-- Independent bit flips at rate (1-r)/2, as a finite expectation. -/
def noise (r : ℝ) (v : Cube n) : (Cube n → ℝ) →ₗ[ℝ] ℝ :=
  ∑ u : Cube n, (∏ i, kernel r (v i) (u i)) • LinearMap.proj u

theorem noise_apply (r : ℝ) (v : Cube n) (f : Cube n → ℝ) :
    noise r v f = ∑ u, (∏ i, kernel r (v i) (u i)) * f u := by
  simp [noise]

theorem kernel_sum (r : ℝ) (v : Bit) : ∑ u, kernel r v u = 1 := by
  have eq : (univ : Finset Bit) = {0,1} := by decide
  have hv : v = 0 ∨ v = 1 := by revert v; decide
  rcases hv with rfl | rfl <;> simp [eq,kernel]

theorem noise_term (r : ℝ) (v : Cube n) (S : Finset (Fin n)) :
    noise r v (term S v) = (1-(1-r)/2)^S.card := by
  let g (i : Fin n) (u : Bit) :=
    kernel r (v i) u * (if i ∈ S then if u = v i then (1 : ℝ) else 0 else 1)
  have gs (i : Fin n) : ∑ u, g i u = if i ∈ S then 1-(1-r)/2 else 1 := by
    by_cases hi : i ∈ S
    · simp [g,hi,mul_ite,kernel]
    · simp [g,hi,kernel_sum]
  calc
    _ = ∑ u : Cube n, ∏ i, g i (u i) := by
      rw [noise_apply]
      apply sum_congr rfl
      intro u _
      simp only [g, prod_mul_distrib, prod_ite_mem, univ_inter, term]
    _ = ∏ i, ∑ u, g i u := (Fintype.prod_sum g).symm
    _ = _ := by simp [gs, prod_ite_mem]

theorem noise_const (r : ℝ) (v : Cube n) (c : ℝ) : noise r v (fun _ => c) = c := by
  have e : (fun _ : Cube n => c) = c • term ∅ v := by ext; simp [term]
  rw [e,map_smul,noise_term]
  simp

theorem noise_polynomial (hm : 0 < m) (η r : ℝ) (v : Cube (m*h)) :
    noise r v (polynomial m h η v) = 1-(1-(1-r)/2)^h-η := by
  have eq : polynomial m h η v =
      (m : ℝ)⁻¹ • (∑ i : Fin m, ((fun _ => (1 : ℝ)) - term (block i h) v)) -
        (fun _ => η) := by ext; simp [polynomial, Finset.sum_apply,div_eq_inv_mul]
  rw [eq,map_sub,map_smul,map_sum,noise_const]
  simp only [map_sub,noise_const,noise_term,block_card,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,smul_eq_mul]
  rw [inv_mul_cancel_left₀ (by positivity : (m : ℝ) ≠ 0)]

def rho (h : ℕ) (η : ℝ) := Real.sqrt (1-η/h)

theorem correlation (hh : 2 ≤ h) {η : ℝ} (he : 0 < η) (hu : η ≤ 1) :
    0 < rho h η ∧ rho h η < 1 ∧ (rho h η)^2 = 1-η/h ∧
      (1-(rho h η)^2)/2 = η/(2*h) := by
  have hh' : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have ht : (0 : ℝ) < h := by linarith
  have hd : 0 < 1-η/h := sub_pos.mpr ((div_lt_iff₀ ht).mpr (by linarith))
  have hs : (rho h η)^2 = 1-η/h := Real.sq_sqrt hd.le
  refine ⟨Real.sqrt_pos.mpr hd, ?_,hs,by rw [hs]; ring⟩
  nlinarith [div_pos he ht]

theorem mismatch_bound (hh : 2 ≤ h) {η : ℝ} (he : 0 < η) (hu : η ≤ 1) :
    1-(1-η/(2*h))^h ≤ η/2 := by
  have hh' : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have ht : (0 : ℝ) < h := by linarith
  have ha : η/(2*h) ≤ 2 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2*h)).mpr (by linarith)
  have e := one_add_mul_le_pow (a := -(η/(2*h))) (by linarith) h
  rw [← sub_eq_add_neg, mul_neg, show (h : ℝ) * (η / (2*h)) = η/2 by field_simp] at e
  linarith

theorem noisy_column (hm : 0 < m) (hh : 2 ≤ h) {η : ℝ} (he : 0 < η) (hu : η ≤ 1)
    (v : Cube (m*h)) :
    noise ((rho h η)^2) v (polynomial m h η v) ≤ -(η/2) := by
  rw [noise_polynomial hm, (correlation hh he hu).2.2.2]
  linarith [mismatch_bound hh he hu]

def avg {Y : Type} [Fintype Y] (f : Y → ℝ) := (∑ y, f y) / Fintype.card Y

theorem noisy_average {Y : Type} [Fintype Y] [Nonempty Y]
    (hm : 0 < m) (hh : 2 ≤ h) {η : ℝ} (he : 0 < η) (hu : η ≤ 1)
    (v : Y → Cube (m*h)) :
    avg (fun y => noise ((rho h η)^2) (v y) (polynomial m h η (v y))) ≤ -(η/2) := by
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Fintype.card_pos (α := Y)) : (0 : ℝ) < Fintype.card Y)).mpr
  refine le_trans (b := ∑ _y : Y, -(η/2)) (sum_le_sum fun y _ => noisy_column hm hh he hu (v y)) ?_
  simp [mul_comm]

end BinaryMatroid
