import Foundation
import CriticalPredecessor
/-! Anchor-coordinate complements for stationary words. The complement
is preserved by every diagonal multiplier, with no quotient transport. -/
open scoped BigOperators
namespace M3Pointcap
open M3Foundation
variable {K I A X : Type*} [Field K] [Fintype I] [Fintype A] [DecidableEq A]
variable [AddCommGroup X] [Module K X]

def diagonalLin (m : I→K) : (I→K)→ₗ[K] (I→K) where
  toFun x i := m i*x i
  map_add' x y := by funext i; simp [mul_add]
  map_smul' c x := by funext i; simp [mul_left_comm]

def diagonalEquiv (m : I→K) (hm : ∀ i,m i≠0) : (I→K)≃ₗ[K] (I→K) where
  toLinearMap := diagonalLin m
  invFun x i := (m i)⁻¹*x i
  left_inv x := by funext i; change (m i)⁻¹*(m i*x i)=x i; rw [← mul_assoc,inv_mul_cancel₀ (hm i),one_mul]
  right_inv x := by funext i; change m i*((m i)⁻¹*x i)=x i; rw [← mul_assoc,mul_inv_cancel₀ (hm i),one_mul]

def anchorProjection (s : A→I) (w : A→I→K) : (I→K)→ₗ[K] (I→K) where
  toFun x := ∑ a,x (s a) • w a
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c x := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    simp only [RingHom.id_apply]
    ring

theorem anchorProjection_at (s : A→I) (w : A→I→K)
    (h : ∀ a b,w a (s b)=if a=b then 1 else 0) (x : I→K) (b : A) :
    anchorProjection s w x (s b)=x (s b) := by
  classical
  simp [anchorProjection,Finset.sum_apply,h,mul_ite]

theorem anchorProjection_idempotent (s : A→I) (w : A→I→K)
    (h : ∀ a b,w a (s b)=if a=b then 1 else 0) (x : I→K) :
    anchorProjection s w (anchorProjection s w x)=anchorProjection s w x := by
  change ∑ a,anchorProjection s w x (s a) • w a=∑ a,x (s a) • w a
  simp_rw [anchorProjection_at s w h]

theorem anchorProjection_commutes (s : A→I) (w : A→I→K)
    (m : I→K) (h : ∀ a j,w a j≠0→m j=m (s a)) (x : I→K) :
    anchorProjection s w (diagonalLin m x)=diagonalLin m (anchorProjection s w x) := by
  funext j
  change (∑ a,(m (s a)*x (s a)) • w a) j=m j*(∑ a,x (s a) • w a) j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases hz : w a j=0
  · simp [hz]
  · rw [h a j hz]; ring

theorem anchorProjection_range_le (s : A→I) (w : A→I→K)
    (D : Submodule K (I→K)) (hw : ∀ a,w a∈D) : (anchorProjection s w).range≤D := by
  rintro y ⟨x,rfl⟩
  exact D.sum_mem (fun a ha => D.smul_mem _ (hw a))

theorem anchor_split (s : A→I) (w : A→I→K)
    (h : ∀ a b,w a (s b)=if a=b then 1 else 0)
    (D : Submodule K (I→K)) (hw : ∀ a,w a∈D) :
    (anchorProjection s w).range ⊔ (D⊓(anchorProjection s w).ker)=D := by
  let L := anchorProjection s w
  have hL : L.range≤D := anchorProjection_range_le s w D hw
  apply le_antisymm (sup_le hL inf_le_left)
  intro x hx
  have ha : L x∈L.range := ⟨x,rfl⟩
  have hb : x-L x∈D⊓L.ker := ⟨D.sub_mem hx (hL ha),LinearMap.mem_ker.mpr (by rw [map_sub,anchorProjection_idempotent s w h,sub_self])⟩
  have hh := Submodule.add_mem_sup ha hb
  simpa [add_comm,sub_add_cancel] using hh

theorem anchor_disjoint (s : A→I) (w : A→I→K)
    (h : ∀ a b,w a (s b)=if a=b then 1 else 0) :
    Disjoint (anchorProjection s w).range (anchorProjection s w).ker := by
  rw [Submodule.disjoint_def]
  rintro y ⟨x,rfl⟩ hy
  have he := LinearMap.mem_ker.mp hy
  rw [anchorProjection_idempotent s w h] at he
  exact he

/-- If the range contains every single-class section of D, the anchor
complement contains no nonzero invariant subspace for a multiplier that
separates the equality classes. -/
theorem anchor_no_invariant (p : I→X→ₗ[K] K) (s : A→I) (w : A→I→K)
    (h : ∀ a b,w a (s b)=if a=b then 1 else 0)
    (D : Submodule K (I→K)) (m : I→K)
    (hsep : ∀ i j,m i=m j↔p i=p j)
    (hcomplete : ∀ i x,x∈D→classMask p i x=x→x∈(anchorProjection s w).range)
    (H : Submodule K (I→K)) (hH : H≤D⊓(anchorProjection s w).ker)
    (hinv : ∀ x∈H,diagonalLin m x∈H) : H=⊥ := by
  classical
  let p' : I→K→ₗ[K] K := fun i => m i • LinearMap.id
  have heq (i j : I) : p' i=p' j↔p i=p j := by
    rw [← hsep]
    constructor
    · intro he
      have hh := LinearMap.congr_fun he 1
      simpa [p'] using hh
    · intro he; simp [p',he]
  have hmask (i : I) (x : I→K) : classMask p' i x=classMask p i x := by
    funext j
    simp [classMask,heq]
  have hInv : DiagInvariant p' H := by
    intro a x hx
    have hh := H.smul_mem a (hinv x hx)
    convert hh using 1
    funext j
    change m j*a*x j=a*(m j*x j)
    ring
  apply le_antisymm _ bot_le
  intro x hx
  change x=0
  funext i
  have hc := classMask_mem hInv i x hx
  rw [hmask] at hc
  have hcm := hH hc
  have hy := hcomplete i (classMask p i x) hcm.1 (classProj_idempotent p i x)
  have hzero := Submodule.disjoint_def.mp (anchor_disjoint s w h) _ hy hcm.2
  have hh := congrFun hzero i
  simpa [classMask] using hh

#print axioms anchorProjection_idempotent
#print axioms anchorProjection_commutes
#print axioms anchor_split
#print axioms anchor_no_invariant
end M3Pointcap
