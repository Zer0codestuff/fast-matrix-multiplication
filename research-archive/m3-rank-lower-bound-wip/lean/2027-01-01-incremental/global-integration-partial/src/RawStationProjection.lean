import CriticalPairProjection

/-! Exact field-polymorphic variant of the corresponding previously audited cubic-source body. -/
noncomputable section
namespace M3Integration.RawStation
open Classical Module M3Foundation M3Native M3Conductor M3Atoms
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]

theorem criticalPair_projection_pencil (M : Submodule K (I→K)) (d0 d1 : I→K)
    (hd1 : d1≠0) (hd0 : d0∉K∙d1)
    (hnz : ∀ m∈M,∀ d∈Submodule.span K {d0,d1},m≠0→d≠0→m*d≠0) :
    let L := (criticalPairMap M d0 d1).ker
    let A := (LinearMap.fst K M M).comp L.subtype
    let B := (LinearMap.snd K M M).comp L.subtype
    ∀ x y : K,x≠0∨y≠0→Function.Injective (x • A+y • B) := by
  intro L A B x y hxy
  have hz (v : L) (hv : (x • A+y • B) v=0) : v=0 := by
    by_contra hv0
    have hvval : v.val≠0 := fun h=>hv0 (Subtype.ext h)
    obtain ⟨hA,hB⟩ := criticalPairMap_no_dependent_columns M d0 d1 hd1 hd0 hnz v.val v.property hvval
    change A v≠0 at hA
    change B v∉K∙A v at hB
    change x • A v+y • B v=0 at hv
    have hy : y≠0 := by
      intro hzero
      rw [hzero,zero_smul,add_zero] at hv
      exact (hxy.resolve_right (fun h=>h hzero)) ((smul_eq_zero.mp hv).resolve_right hA)
    have he : y • B v=-(x • A v) := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hv)
    have hm : y • B v∈K∙A v := by rw [he]; exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    exact hB ((Submodule.smul_mem_iff _ hy).mp hm)
  intro v w he
  apply sub_eq_zero.mp
  apply hz
  rw [map_sub,he,sub_self]



set_option pp.fullNames true
#print axioms criticalPair_projection_pencil
end M3Integration.RawStation
