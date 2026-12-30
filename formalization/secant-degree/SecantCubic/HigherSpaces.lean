import SecantCubic.Polarization
import SecantThreshold.Flattening
import SecantThreshold.Phase
import Mathlib.LinearAlgebra.Matrix.Rank

noncomputable section

namespace SecantCubic

open Finset Matrix MvPolynomial Filter
open scoped Kronecker

section HigherOrderSpaces

/-- Order-`k` balanced Segre tensor space `(Fin k -> Fin d) -> ℂ`. -/
abbrev SegreTensor (k d : ℕ) := (Fin k → Fin d) → ℂ
abbrev SegreFactors (k d : ℕ) := Fin k → Fin d → ℂ
abbrev SegrePoly (k d : ℕ) := MvPolynomial (Fin k → Fin d) ℂ

def segrePure {k d : ℕ} (v : SegreFactors k d) : SegreTensor k d :=
  fun idx => ∏ j : Fin k, v j (idx j)

def segreSecantSum {k d : ℕ} (r : ℕ) (z : Fin r → ℂ) (v : Fin r → SegreFactors k d) :
    SegreTensor k d :=
  fun idx => ∑ i : Fin r, z i * segrePure (v i) idx

def SegreEquation (k d r p : ℕ) (P : SegrePoly k d) : Prop :=
  P.IsHomogeneous p ∧ ∀ (z : Fin r → ℂ) (v : Fin r → SegreFactors k d),
    eval (segreSecantSum r z v) P = 0

def SegreNoEquation (k d r p : ℕ) : Prop :=
  ∀ P : SegrePoly k d, SegreEquation k d r p P → P = 0

def segreAlpha (k d r : ℕ) : WithTop ℕ :=
  sInf { q : WithTop ℕ | ∃ n : ℕ, q = n ∧ ∃ P : SegrePoly k d, P ≠ 0 ∧ SegreEquation k d r n P }

/-- Order-`k` Veronese symmetric tensor space `MonotoneTuple d k -> ℂ`. -/
abbrev VeroneseTensor (k d : ℕ) := MonotoneTuple d k → ℂ
abbrev VeronesePoly (k d : ℕ) := MvPolynomial (MonotoneTuple d k) ℂ

def veronesePure {k d : ℕ} (v : Fin d → ℂ) : VeroneseTensor k d :=
  fun idx => ∏ j : Fin k, v (idx.val j)

def veroneseSecantSum {k d : ℕ} (r : ℕ) (z : Fin r → ℂ) (v : Fin r → Fin d → ℂ) :
    VeroneseTensor k d :=
  fun idx => ∑ i : Fin r, z i * veronesePure (v i) idx

def VeroneseEquation (k d r p : ℕ) (P : VeronesePoly k d) : Prop :=
  P.IsHomogeneous p ∧ ∀ (z : Fin r → ℂ) (v : Fin r → Fin d → ℂ),
    eval (veroneseSecantSum r z v) P = 0

def VeroneseNoEquation (k d r p : ℕ) : Prop :=
  ∀ P : VeronesePoly k d, VeroneseEquation k d r p P → P = 0

def veroneseAlpha (k d r : ℕ) : WithTop ℕ :=
  sInf { q : WithTop ℕ | ∃ n : ℕ, q = n ∧ ∃ P : VeronesePoly k d, P ≠ 0 ∧ VeroneseEquation k d r n P }

/-- Singleton bound for order-`k` Segre: `alpha_r >= r + 1` (reuses `SecantDegree.elementary`). -/
theorem segre_elementary (k d r p : ℕ) (hp : p ≤ r) : SegreNoEquation k d r p := by
  intro P ⟨hPhom, hPvan⟩
  exact SecantDegree.elementary (fun _ : Fin k => d) hp P
    ⟨hPhom, (SecantDegree.closure_iff P).mpr hPvan⟩

/-- Pure degree-`k` monomial vectors span `VeroneseTensor k d`. -/
theorem span_veronesePure_eq_top (k d : ℕ) :
    Submodule.span ℂ (Set.range (veronesePure (k := k) (d := d))) = ⊤ := by
  classical
  rw [eq_top_iff]
  by_contra hnot
  have hne : Submodule.span ℂ (Set.range (veronesePure (k := k) (d := d))) ≠ ⊤ := fun h => hnot h.ge
  obtain ⟨φ, hφne, hφ0⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
  let c : MonotoneTuple d k → ℂ := fun idx => φ (Pi.single idx 1)
  have hφ_eq : ∀ x : VeroneseTensor k d, φ x = ∑ idx : MonotoneTuple d k, c idx * x idx := by
    intro x
    have hx : x = ∑ idx : MonotoneTuple d k, x idx • Pi.single idx (1 : ℂ) := by
      ext idx; simp [Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    refine sum_congr rfl fun idx _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have hz : ∀ v : Fin d → ℂ, ∑ x, c x * ∏ j, v (x.val j) = 0 := by
    intro v
    rw [← show φ (veronesePure v) = ∑ x, c x * ∏ j, v (x.val j) from hφ_eq _]
    exact hφ0 (Submodule.subset_span (Set.mem_range_self v))
  have hc : ∀ idx, c idx = 0 := by
    intro idx
    have H := SecantDegree.power_test (fun x : MonotoneTuple d k => x.val)
      c (fun x => if x = idx then 1 else 0) (by
        rintro x y ⟨π, hπ⟩
        have hxy : y.val ∘ π = x.val := funext hπ
        have hsort := sortTuple_comp_perm y.val π
        rw [hxy] at hsort
        have sorted (u : MonotoneTuple d k) : sortTuple u.val = u := by
          apply Subtype.ext
          simp [sortTuple, Tuple.sort_eq_refl_iff_monotone.mpr u.property]
        rw [sorted, sorted] at hsort
        rw [hsort]) hz
    simpa using H
  apply hφne
  apply LinearMap.ext
  intro x
  rw [hφ_eq]
  simp [hc]

/-- Affine degree-2 monomial vectors `veronesePure (k := 2) (1, x_1, ..., x_{d-1})`
already span `VeroneseTensor 2 d` for every `d >= 1` (used in the `(2, k-2)` catalecticant!). -/
theorem span_affine_veroneseTwo_eq_top {d : ℕ} (hd : 1 ≤ d) :
    Submodule.span ℂ { y : VeroneseTensor 2 d | ∃ v : Fin d → ℂ, v ⟨0, hd⟩ = 1 ∧ y = veronesePure v } = ⊤ := by
  classical
  let e : Fin d → ℂ := fun _ => 1
  let U := Submodule.span ℂ { y : VeroneseTensor 2 d | ∃ v : Fin d → ℂ,
    v ⟨0, hd⟩ = 1 ∧ y = veronesePure v }
  have mem (v : Fin d → ℂ) (h : v ⟨0, hd⟩ = 1) :
      veronesePure (k := 2) v ∈ U := Submodule.subset_span ⟨v, h, rfl⟩
  apply eq_top_iff.mpr
  rw [← span_veronesePure_eq_top]
  apply Submodule.span_le.mpr
  rintro _ ⟨v, rfl⟩
  let z := v ⟨0, hd⟩
  by_cases hz : z = 0
  · have hid : veronesePure (k := 2) v = (2 : ℂ)⁻¹ •
        (veronesePure (k := 2) (e + v) + veronesePure (k := 2) (e - v)) - veronesePure e := by
      funext i
      simp only [veronesePure, Fin.prod_univ_two, Pi.smul_apply, smul_eq_mul, Pi.add_apply,
        Pi.sub_apply]
      ring
    rw [hid]
    have hv : v ⟨0, hd⟩ = 0 := hz
    exact U.sub_mem (U.smul_mem _ (U.add_mem (mem _ (by simp [e, hv])) (mem _ (by simp [e, hv]))))
      (mem e rfl)
  · have hid : veronesePure (k := 2) v = (z ^ 2) • veronesePure (k := 2) (z⁻¹ • v) := by
      funext i
      simp only [veronesePure, Fin.prod_univ_two, Pi.smul_apply, smul_eq_mul]
      field_simp
    rw [hid]
    exact U.smul_mem _ (mem _ (inv_mul_cancel₀ hz))

end HigherOrderSpaces

end SecantCubic
