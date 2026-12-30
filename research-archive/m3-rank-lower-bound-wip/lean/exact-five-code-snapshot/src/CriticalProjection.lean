import CriticalFiber

/-! Projection is multiplicative when both factors are projected to the
same coordinate set.  These bounds handle one large invariant fiber and
the local square bound when the invariant end contains 1. -/
namespace M3CriticalFive
open scoped BigOperators
variable {K I : Type*} [Field K] [Fintype I]

theorem projection_map_mul_both (M N : Submodule K (I→K)) (s:Set I) :
    (M*N).map (MMRank.coordinateProjection K s) =
      M.map (MMRank.coordinateProjection K s)*N.map (MMRank.coordinateProjection K s) := by
  classical
  rw [MMRank.coordinateProjection_map_mul]
  let P := MMRank.coordinateProjection K s
  apply le_antisymm
  · apply Submodule.mul_le.mpr
    rintro u hu v ⟨z,hz,rfl⟩
    have hh := Submodule.mul_mem_mul (M:=M.map P) (N:=N.map P)
      (show P u∈M.map P from ⟨u,hu,rfl⟩) (show P z∈N.map P from ⟨z,hz,rfl⟩)
    convert hh using 1
    funext i
    by_cases hi:i∈s <;> simp [P,hi,Pi.mul_apply]
  · apply Submodule.mul_le.mpr
    rintro u ⟨z,hz,rfl⟩ v ⟨w,hw,rfl⟩
    have hh := Submodule.mul_mem_mul (M:=M) (N:=N.map P)
      hz (show P w∈N.map P from ⟨w,hw,rfl⟩)
    convert hh using 1
    funext i
    by_cases hi:i∈s <;> simp [P,hi,Pi.mul_apply]

theorem projection_top_rank (s:Set I) :
    Module.finrank K ((⊤:Submodule K (I→K)).map (MMRank.coordinateProjection K s))=Nat.card s := by
  classical
  rw [MMRank.coordinateProjection_map_eq_section _ _ (by simp)]
  let N := MMRank.coordinateSection K (⊤:Submodule K (I→K)) s
  let L : N→ₗ[K](s→K) := MMRank.coordinateRestriction N s
  have hi : Function.Injective L := by
    intro u v huv
    apply Subtype.ext
    funext i
    by_cases h : i∈s
    · exact congrFun huv ⟨i,h⟩
    · exact ((MMRank.mem_coordinateSection.mp u.property).2 i h).trans
        (((MMRank.mem_coordinateSection.mp v.property).2 i h).symm)
  have hs : Function.Surjective L := by
    intro z
    let v : I→K := fun i=>if hi:i∈s then z ⟨i,hi⟩ else 0
    refine ⟨⟨v,MMRank.mem_coordinateSection.mpr ⟨Submodule.mem_top,fun i hi=>by simp [v,hi]⟩⟩,?_⟩
    funext i
    simp [L,v,i.property]
  have hh := (LinearEquiv.ofBijective L ⟨hi,hs⟩).finrank_eq
  rw [Module.finrank_fintype_fun_eq_card] at hh
  exact hh.trans (Nat.card_eq_fintype_card).symm

theorem projection_finrank_le (D:Submodule K (I→K)) (s:Set I) :
    Module.finrank K (D.map (MMRank.coordinateProjection K s)) ≤ Module.finrank K D := by
  let L : D→ₗ[K](I→K) := (MMRank.coordinateProjection K s).comp D.subtype
  have he : L.range=D.map (MMRank.coordinateProjection K s) := by
    ext z
    constructor
    · rintro ⟨u,rfl⟩; exact ⟨u.val,u.property,rfl⟩
    · rintro ⟨u,hu,rfl⟩; exact ⟨⟨u,hu⟩,rfl⟩
  rw [← he]
  have hh := LinearMap.finrank_range_add_finrank_ker L
  omega

theorem projection_compl_kills_fiber (G:Submodule K (I→K)) (x:I→K) (a:K)
    (hG:G≤fiberSection (⊤:Submodule K (I→K)) x a) :
    G.map (MMRank.coordinateProjection K (fiberSet x a)ᶜ)=⊥ := by
  classical
  apply eq_bot_iff.mpr
  rintro _ ⟨u,hu,rfl⟩
  rw [Submodule.mem_bot]
  funext i
  by_cases hi:i∈fiberSet x a
  · simp [hi]
  · have hz := (MMRank.mem_coordinateSection.mp (hG hu)).2 i hi
    simp [hi,hz]

theorem powerSpan_projection_fiber_le (x f:I→K) (a:K) (d:ℕ) :
    (powerSpan x f d).map (MMRank.coordinateProjection K (fiberSet x a)) ≤
      K∙(MMRank.coordinateProjection K (fiberSet x a) f) := by
  classical
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro z ⟨j,rfl⟩
  apply Submodule.mem_span_singleton.mpr
  refine ⟨a^j.val,?_⟩
  funext i
  by_cases hi:i∈fiberSet x a
  · have h:x i=a:=hi
    simp [hi,h,Pi.mul_apply,Pi.pow_apply,Pi.smul_apply,smul_eq_mul]
  · simp [hi]

set_option backward.isDefEq.respectTransparency false in
theorem flag_fiber_projection_rank {S R:Submodule K (I→K)} {x:I→K}
    (F:GrowthFlag S R x) (a:↥(fiberValues x)) :
    Module.finrank K (R.map (MMRank.coordinateProjection K (fiberSet x a.val))) ≤
      Module.finrank K (fiberSection F.G x a.val)+1 := by
  rw [show R.map (MMRank.coordinateProjection K (fiberSet x a.val))=(F.G⊔powerSpan x F.seed (F.d+1)).map (MMRank.coordinateProjection K (fiberSet x a.val)) from congrArg (fun E:Submodule K (I→K)=>E.map (MMRank.coordinateProjection K (fiberSet x a.val))) F.span_R,Submodule.map_sup,
      MMRank.coordinateProjection_map_eq_section _ _ (fiber_projection_stable F.G x F.invariant a)]
  have hle := powerSpan_projection_fiber_le x F.seed a.val (F.d+1)
  have hh := Submodule.finrank_mono hle
  have hs : Module.finrank K (K∙(MMRank.coordinateProjection K (fiberSet x a.val) F.seed))≤1 := by
    by_cases hz : MMRank.coordinateProjection K (fiberSet x a.val) F.seed=0
    · rw [hz,Submodule.span_zero_singleton,finrank_bot]; decide
    · rw [finrank_span_singleton hz]
  have hm := Submodule.finrank_add_le_finrank_add_finrank (fiberSection F.G x a.val)
    ((powerSpan x F.seed (F.d+1)).map (MMRank.coordinateProjection K (fiberSet x a.val)))
  exact hm.trans (Nat.add_le_add_left (hh.trans hs) _)

theorem fiber_positive_of_one (G:Submodule K (I→K)) (x:I→K)
    (hx:∀ v∈G,x*v∈G) (h1:(1:I→K)∈G) (a:↥(fiberValues x)) :
    0<Module.finrank K (fiberSection G x a.val) := by
  classical
  let z:=MMRank.coordinateProjection K (fiberSet x a.val) (1:I→K)
  have hz : z∈fiberSection G x a.val :=
    MMRank.mem_coordinateSection.mpr ⟨fiber_projection_stable G x hx a 1 h1,fun i hi=>by simp [z,hi]⟩
  have hz0:z≠0 := by
    obtain ⟨i,hi,he⟩:=Finset.mem_image.mp a.property
    intro h
    have hh:=congrFun h i
    have hmem:i∈fiberSet x a.val:=he
    simpa [z,hmem] using hh
  by_contra! h
  have he : fiberSection G x a.val=⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have hmem : z∈(⊥:Submodule K (I→K)) := he ▸ hz
  rw [Submodule.mem_bot] at hmem
  exact hz0 hmem

#print axioms projection_map_mul_both
#print axioms projection_top_rank
#print axioms flag_fiber_projection_rank
#print axioms fiber_positive_of_one
end M3CriticalFive
