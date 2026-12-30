import Foundation
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Predecessor flag for a codimension-one diagonal growth space.
This is standalone abstract linear algebra.  No matrix-multiplication
support bound is used on a projected tensor. -/

namespace M3CriticalFive
open M3Foundation
variable {K I : Type*} [Field K] [Fintype I]

/-- Same coordinate multiplication linear map as the verified conductor
primitive, isolated here to keep the abstract code import closure small. -/
def diagMul (x : I→K) : (I→K)→ₗ[K](I→K) where
  toFun d := x*d
  map_add' d e := mul_add _ _ _
  map_smul' c d := by
    funext i
    simp [Pi.mul_apply,Pi.smul_apply,mul_left_comm]

def predecessor (S : Submodule K (I→K)) (x : I→K) : ℕ → Submodule K (I→K)
  | 0 => S
  | n+1 => S ⊓ (predecessor S x n).comap (diagMul x)

theorem mem_predecessor_iff (S : Submodule K (I→K)) (x v : I→K) (n : ℕ) :
    v ∈ predecessor S x n ↔ ∀ j ≤ n, x^j * v ∈ S := by
  induction n generalizing v with
  | zero =>
    simp [predecessor]
  | succ n ih =>
    change (v∈S ∧ x*v∈predecessor S x n) ↔ _
    rw [ih]
    constructor
    · rintro ⟨hv,h⟩ j hj
      cases j with
      | zero => simpa using hv
      | succ j =>
        simpa [pow_succ,mul_assoc] using h j (by omega)
    · intro h
      refine ⟨by simpa using h 0 (by omega),?_⟩
      intro j hj
      simpa [pow_succ,mul_assoc] using h (j+1) (by omega)

theorem predecessor_antitone (S : Submodule K (I→K)) (x : I→K) :
    Antitone (predecessor S x) := by
  intro m n hmn v hv
  apply (mem_predecessor_iff S x v m).mpr
  intro j hj
  exact (mem_predecessor_iff S x v n).mp hv j (hj.trans hmn)

theorem predecessor_le (S : Submodule K (I→K)) (x : I→K) (n : ℕ) :
    predecessor S x n ≤ S := predecessor_antitone S x (Nat.zero_le n)

theorem predecessor_stable (S : Submodule K (I→K)) (x : I→K) (n : ℕ)
    (he : predecessor S x n = predecessor S x (n+1)) :
    ∀ v∈predecessor S x n, x*v∈predecessor S x n := by
  intro v hv
  have hh : v∈predecessor S x (n+1) := he ▸ hv
  exact hh.2

theorem exit_function
    (S R : Submodule K (I→K)) (hSR : S≤R)
    (hd : Module.finrank K R=Module.finrank K S+1) :
    ∃ ℓ : Module.Dual K (I→K), ∀ v∈R, ℓ v=0 ↔ v∈S := by
  classical
  have hlt : S<R := by
    apply lt_of_le_of_ne hSR
    intro he
    rw [he] at hd
    omega
  obtain ⟨w,hw,hwn⟩:=exists_mem_notMem_of_lt hlt
  obtain ⟨f,hfw,hfS⟩:=Submodule.exists_le_ker_of_notMem hwn
  have hspan : S⊔K∙w=R := by
    apply Submodule.eq_of_le_of_finrank_le
      (sup_le hSR ((Submodule.span_singleton_le_iff_mem _ _).mpr hw))
    rw [Submodule.finrank_sup_span_singleton hwn,hd]
  refine ⟨f,fun v hv=>⟨?_,fun h=>LinearMap.mem_ker.mp (hfS h)⟩⟩
  intro hf
  rw [← hspan] at hv
  obtain ⟨s,hs,w',hw',h⟩:=Submodule.mem_sup.mp hv
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hw'
  have he : v=s+c • w := by rw [hc]; exact h.symm
  have hfs : f s=0 := LinearMap.mem_ker.mp (hfS hs)
  rw [he,map_add,map_smul,hfs,zero_add,smul_eq_mul] at hf
  have hc0 : c=0 := (mul_eq_zero.mp hf).resolve_right hfw
  simpa [he,hc0] using hs

theorem predecessor_next_kernel
    (S R : Submodule K (I→K)) (hSR : S≤R) (x : I→K)
    (hx : ∀ v∈S, x*v∈R)
    (ℓ : Module.Dual K (I→K)) (hℓ : ∀ v∈R, ℓ v=0 ↔ v∈S)
    (n : ℕ) :
    predecessor S x (n+1) =
      predecessor S x n ⊓ (ℓ.comp (diagMul (x^(n+1)))).ker := by
  ext v
  constructor
  · intro hv
    refine ⟨predecessor_antitone S x (by omega) hv,?_⟩
    apply LinearMap.mem_ker.mpr
    change ℓ (x^(n+1)*v)=0
    have hm : x^(n+1)*v∈S :=
      (mem_predecessor_iff S x v (n+1)).mp hv (n+1) le_rfl
    exact (hℓ _ (hSR hm)).mpr hm
  · rintro ⟨hv,hker⟩
    apply (mem_predecessor_iff S x v (n+1)).mpr
    intro j hj
    by_cases h : j≤n
    · exact (mem_predecessor_iff S x v n).mp hv j h
    · have he : j=n+1 := by omega
      subst j
      have hm : x^n*v∈S := (mem_predecessor_iff S x v n).mp hv n le_rfl
      have hr : x^(n+1)*v∈R := by
        simpa [pow_succ',mul_assoc] using hx _ hm
      exact (hℓ _ hr).mp (LinearMap.mem_ker.mp hker)

theorem predecessor_drop
    (S R : Submodule K (I→K)) (hSR : S≤R) (x : I→K)
    (hx : ∀ v∈S, x*v∈R) (hd : Module.finrank K R=Module.finrank K S+1)
    (n : ℕ) :
    Module.finrank K (predecessor S x n) ≤
      Module.finrank K (predecessor S x (n+1))+1 := by
  obtain ⟨ℓ,hℓ⟩:=exit_function S R hSR hd
  let D := predecessor S x n
  let F : D→ₗ[K]K := (ℓ.comp (diagMul (x^(n+1)))).comp D.subtype
  have he : F.ker.map D.subtype=predecessor S x (n+1) := by
    rw [predecessor_next_kernel S R hSR x hx ℓ hℓ n]
    ext v
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.property,hz⟩
    · rintro ⟨hv,hker⟩
      exact ⟨⟨v,hv⟩,hker,rfl⟩
  have hk := (Submodule.equivMapOfInjective D.subtype Subtype.val_injective F.ker).finrank_eq
  rw [he] at hk
  have hr := LinearMap.finrank_range_add_finrank_ker F
  have hr1 := Submodule.finrank_le F.range
  rw [Module.finrank_self] at hr1
  change Module.finrank K D ≤ _
  omega

#print axioms mem_predecessor_iff
#print axioms predecessor_stable
#print axioms exit_function
#print axioms predecessor_next_kernel
#print axioms predecessor_drop
end M3CriticalFive
