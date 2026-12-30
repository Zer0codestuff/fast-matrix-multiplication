import StationaryAnchors
import GenericAvoidance
/-! Dimension bound for invariant stationary sections, and a single
invertible multiplier which separates all normalized equality classes. -/
open scoped BigOperators
namespace M3Pointcap
open M3Foundation M3Conductor
variable {K I A X : Type*} [Field K] [Fintype I] [Fintype A] [DecidableEq A]
variable [AddCommGroup X] [Module K X]

theorem anchor_range_finrank_le (s : A→I) (w : A→I→K) :
    Module.finrank K (anchorProjection s w).range≤Fintype.card A := by
  have hh := Submodule.finrank_mono (anchorProjection_range_le s w (Submodule.span K (Set.range w))
    (fun a => Submodule.subset_span ⟨a,rfl⟩))
  exact hh.trans (finrank_range_le_card w)

theorem invariant_stationary_finrank_le
    (p : I→X→ₗ[K] K) (s : A→I) (w : A→I→K)
    (h : ∀ a b,w a (s b)=if a=b then 1 else 0) (D : Submodule K (I→K))
    (hw : ∀ a,w a∈D) (hinv : DiagInvariant p D)
    (hcomplete : ∀ i x,x∈D→classMask p i x=x→x∈(anchorProjection s w).range) :
    Module.finrank K D≤Fintype.card A := by
  classical
  let L := anchorProjection s w
  have hbot : D⊓L.ker=⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    change x=0
    have hLx : L x=0 := LinearMap.mem_ker.mp hx.2
    have hzero (a : A) : x (s a)=0 := by
      have hh := congrFun hLx (s a)
      rw [show L=anchorProjection s w from rfl,anchorProjection_at s w h] at hh
      exact hh
    funext i
    let y := classMask p i x
    have hy : y∈D := classMask_mem hinv i x hx.1
    have hyr : y∈L.range := hcomplete i y hy (classProj_idempotent p i x)
    have hyk : y∈L.ker := by
      apply LinearMap.mem_ker.mpr
      change ∑ a,y (s a) • w a=0
      apply Finset.sum_eq_zero
      intro a ha
      simp [y,classMask,hzero]
    have hy0 := Submodule.disjoint_def.mp (anchor_disjoint s w h) y hyr hyk
    have hh := congrFun hy0 i
    simpa [y,classMask] using hh
  have hsplit := anchor_split s w h D hw
  change L.range⊔(D⊓L.ker)=D at hsplit
  rw [hbot,sup_bot_eq] at hsplit
  rw [← hsplit]
  exact anchor_range_finrank_le s w

theorem diagonal_separator [Infinite K] (p : I→X→ₗ[K] K) (x₀ : X)
    (h1 : ∀ i,p i x₀=1) :
    ∃ x : X,(∀ i,p i x≠0)∧∀ i j,p i x=p j x↔p i=p j := by
  classical
  let Bad := {ij : I×I // p ij.1≠p ij.2}
  let L : Sum I Bad→X→ₗ[K] K := Sum.elim p (fun ij=>p ij.val.1-p ij.val.2)
  have hL (j : Sum I Bad) : L j≠0 := by
    cases j with
    | inl i =>
      intro he
      have hh := LinearMap.congr_fun he x₀
      change p i x₀=0 at hh
      exact one_ne_zero ((h1 i).symm.trans hh)
    | inr ij => exact sub_ne_zero.mpr ij.property
  obtain ⟨x,hx⟩ := exists_avoid_fintype (fun j=>(L j).ker)
    (fun j=>fun he=>hL j (LinearMap.ker_eq_top.mp he))
  refine ⟨x,fun i he=>hx (Sum.inl i) (LinearMap.mem_ker.mpr he),?_⟩
  intro i j
  constructor
  · intro he
    by_contra hn
    let k : Bad := ⟨(i,j),hn⟩
    apply hx (Sum.inr k)
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr he)
  · intro he; rw [he]

#print axioms anchor_range_finrank_le
#print axioms invariant_stationary_finrank_le
#print axioms diagonal_separator
end M3Pointcap
