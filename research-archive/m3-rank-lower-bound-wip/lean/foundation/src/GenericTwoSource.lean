import GlobalRowCap
/-! Pointwise dependence for two linear maps, and the generic
two-dimensional evaluation guard. -/
open scoped BigOperators
namespace M3Native
open M3Pointcap M3Foundation
variable {K X P : Type*} [Field K] [AddCommGroup X] [Module K X]

def crossProp (u v : P→K) : Prop :=
  ∀ i j,u i*v j=u j*v i

theorem crossProp_scale {a b : P→K} (ha : a≠0) (h : crossProp a b) :
    ∃ c : K,b=c • a := by
  obtain ⟨c,hc⟩ := proportional_of_cross ha h
  exact ⟨c,funext hc⟩

private theorem scale_compare (a b : P→K) (ha : a≠0) (hb : b∉K ∙ a)
    (c d e : K) (h : c • a+d • b=e • (a+b)) : c=d := by
  have he : (d-e) • b=(e-c) • a := by
    funext p
    have hh := congrFun h p
    change c*a p+d*b p=e*(a p+b p) at hh
    change (d-e)*b p=(e-c)*a p
    linear_combination hh
  have hde : d=e := by
    by_contra hn
    apply hb
    refine Submodule.mem_span_singleton.mpr ⟨(e-c)/(d-e),?_⟩
    funext p
    have hh := congrFun he p
    change (d-e)*b p=(e-c)*a p at hh
    change (e-c)/(d-e)*a p=b p
    field_simp [sub_ne_zero.mpr hn]
    linear_combination -hh
  rw [hde,sub_self,zero_smul] at he
  have hce : e=c := by
    have hz : (e-c) • a=0 := he.symm
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right ha)
  exact hce.symm.trans hde.symm

/-- A locally dependent pair of nonzero maps is either proportional or
has a common fixed one-dimensional image. No field cardinality condition. -/
theorem pointwise_dependent_maps (A B : X→ₗ[K] (P→K)) (hA : A≠0)
    (h : ∀ x,crossProp (A x) (B x)) :
    (∃ c : K,B=c • A) ∨
      (∃ a : P→K,a≠0 ∧ ∀ x,A x∈K ∙ a ∧ B x∈K ∙ a) := by
  have hn : ∃ x,A x≠0 := by
    by_contra hn
    push Not at hn
    exact hA (LinearMap.ext (fun x => hn x))
  obtain ⟨x,hx⟩ := hn
  obtain ⟨c,hc⟩ := crossProp_scale hx (h x)
  by_cases hout : ∃ y,A y∉K ∙ A x
  · obtain ⟨y,hy⟩ := hout
    have hy0 : A y≠0 := fun he => hy (he.symm ▸ Submodule.zero_mem _)
    obtain ⟨d,hd⟩ := crossProp_scale hy0 (h y)
    have hxy : A (x+y)≠0 := by
      intro he
      apply hy
      refine Submodule.mem_span_singleton.mpr ⟨-1,?_⟩
      rw [map_add] at he
      exact by simpa using (eq_neg_of_add_eq_zero_right he).symm
    obtain ⟨e,he⟩ := crossProp_scale hxy (h (x+y))
    rw [map_add,map_add,hc,hd] at he
    have hcd := scale_compare (A x) (A y) hx hy c d e he
    left
    refine ⟨c,?_⟩
    apply LinearMap.ext
    intro z
    change B z=c • A z
    by_cases hz : A z=0
    · have hzx : A (x+z)≠0 := by
        rw [map_add,hz,add_zero]
        exact hx
      obtain ⟨k,hk⟩ := crossProp_scale hzx (h (x+z))
      have hzy : A (y+z)≠0 := by
        rw [map_add,hz,add_zero]
        exact hy0
      obtain ⟨l,hl⟩ := crossProp_scale hzy (h (y+z))
      rw [map_add,map_add,hz,add_zero,hc] at hk
      rw [map_add,map_add,hz,add_zero,hd,← hcd] at hl
      have he' : B z∈K ∙ A x := by
        have hh := (Submodule.span K ({A x} : Set (P→K))).sub_mem
          (Submodule.mem_span_singleton.mpr ⟨k,rfl⟩) (Submodule.mem_span_singleton.mpr ⟨c,rfl⟩)
        rw [← hk,add_sub_cancel_left] at hh
        exact hh
      have hy' : B z∈K ∙ A y := by
        have hh := (Submodule.span K ({A y} : Set (P→K))).sub_mem
          (Submodule.mem_span_singleton.mpr ⟨l,rfl⟩) (Submodule.mem_span_singleton.mpr ⟨c,rfl⟩)
        rw [← hl,add_sub_cancel_left] at hh
        exact hh
      obtain ⟨l',hl'⟩ := Submodule.mem_span_singleton.mp hy'
      by_cases hl0 : l'=0
      · rw [← hl',hl0,zero_smul,hz,smul_zero]
      · apply False.elim
        apply hy
        have hh := (Submodule.span K ({A x} : Set (P→K))).smul_mem (l')⁻¹ he'
        rw [← hl',smul_smul,inv_mul_cancel₀ hl0,one_smul] at hh
        exact hh
    · obtain ⟨k,hk⟩ := crossProp_scale hz (h z)
      by_cases hzx : A z∈K ∙ A x
      · have hzy : A z∉K ∙ A y := by
          intro hm
          obtain ⟨l,hl⟩ := Submodule.mem_span_singleton.mp hm
          have hl0 : l≠0 := by intro he; exact hz (by rw [← hl,he,zero_smul])
          apply hy
          have hh := (Submodule.span K ({A x} : Set (P→K))).smul_mem l⁻¹ hzx
          rw [← hl,smul_smul,inv_mul_cancel₀ hl0,one_smul] at hh
          exact hh
        have hsum : A (y+z)≠0 := by
          intro he; apply hzy
          rw [map_add] at he
          exact Submodule.mem_span_singleton.mpr ⟨-1,by simpa using (eq_neg_of_add_eq_zero_right he).symm⟩
        obtain ⟨l,hl⟩ := crossProp_scale hsum (h (y+z))
        rw [map_add,map_add,hd,hk] at hl
        have hdk := scale_compare (A y) (A z) hy0 hzy d k l hl
        rw [hk,← hdk,← hcd]
      · have hsum : A (x+z)≠0 := by
          intro he; apply hzx
          rw [map_add] at he
          exact Submodule.mem_span_singleton.mpr ⟨-1,by simpa using (eq_neg_of_add_eq_zero_right he).symm⟩
        obtain ⟨l,hl⟩ := crossProp_scale hsum (h (x+z))
        rw [map_add,map_add,hc,hk] at hl
        have hck := scale_compare (A x) (A z) hx hzx c k l hl
        rw [hk,← hck]
  · push Not at hout
    right
    refine ⟨A x,hx,fun z => ⟨hout z,?_⟩⟩
    by_cases hz : A z=0
    · have hzx : A (x+z)≠0 := by rw [map_add,hz,add_zero]; exact hx
      obtain ⟨l,hl⟩ := crossProp_scale hzx (h (x+z))
      rw [map_add,map_add,hz,add_zero,hc] at hl
      have hh := (Submodule.span K ({A x} : Set (P→K))).sub_mem
        (Submodule.mem_span_singleton.mpr ⟨l,rfl⟩) (Submodule.mem_span_singleton.mpr ⟨c,rfl⟩)
      rw [← hl,add_sub_cancel_left] at hh
      exact hh
    · obtain ⟨l,hl⟩ := crossProp_scale hz (h z)
      rw [hl]
      exact Submodule.smul_mem _ _ (hout z)

#print axioms pointwise_dependent_maps
end M3Native
