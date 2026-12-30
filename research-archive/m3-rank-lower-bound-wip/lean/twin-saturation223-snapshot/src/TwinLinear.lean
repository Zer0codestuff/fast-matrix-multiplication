import PlaneEightCompanion

/-! Elementary line intersection and span budgets for the twin split.
All dimensions are of physical literal spaces. -/
open scoped BigOperators Matrix
namespace M3Twin
open M3Foundation M3Conductor M3Native M3Atoms M3SharpPlane M3PlaneFilter
variable {K : Type*} [Field K] [IsAlgClosed K]

theorem two_forms_common_line
    (p w a u : Fin 3→K) (hpa:dotProduct p a≠0) (hwa:dotProduct w a=0)
    (hw:w≠0) (hu:u≠0) (hpu:dotProduct p u=0) (hwu:dotProduct w u=0) :
    ∀ x:Fin 3→K,dotProduct p x=0→dotProduct w x=0→x∈K∙u := by
  let f := (dotLin w).prod (dotLin p)
  have hw' : dotLin w≠0 := fun h=>hw (dotLin_injective (by simpa using h))
  have hnp : ∀ c:K,dotLin p≠c • dotLin w := by
    intro c he
    have hh := LinearMap.congr_fun he a
    change dotProduct p a=c*dotProduct w a at hh
    rw [hwa,mul_zero] at hh
    exact hpa hh
  have hsurj := pairForm_surjective (dotLin w) (dotLin p) hw' hnp
  have he := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hsurj,finrank_top,Module.finrank_prod,
    Module.finrank_self,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at he
  have hdim : Module.finrank K f.ker=1 := by omega
  have huf : u∈f.ker := by
    apply LinearMap.mem_ker.mpr
    change (dotProduct w u,dotProduct p u)=(0,0)
    simp [hwu,hpu]
  have hspan : K∙u=f.ker := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr huf)
    (by rw [hdim,finrank_span_singleton hu])
  intro x hpx hwx
  rw [hspan]
  apply LinearMap.mem_ker.mpr
  change (dotProduct w x,dotProduct p x)=(0,0)
  simp [hwx,hpx]

theorem dual_station_directions
    (p a w₀ w₁:Fin 3→K) (hpa:dotProduct p a≠0)
    (h₀:dotProduct w₀ a=0) (h₁:dotProduct w₁ a=0)
    (hw₁:w₁≠0) (hne:w₀∉K∙w₁) :
    ∃ u v:Fin 3→K,
      dotProduct p u=0 ∧ dotProduct p v=0 ∧
      dotProduct w₀ u=1 ∧ dotProduct w₁ u=0 ∧
      dotProduct w₀ v=0 ∧ dotProduct w₁ v=1 := by
  have hli : LinearIndependent K (![w₀,w₁] : Fin 2→Fin 3→K) := by
    apply linearIndependent_fin2.mpr
    exact ⟨hw₁,fun c hc=>hne (Submodule.mem_span_singleton.mpr ⟨c,hc⟩)⟩
  obtain ⟨x,y,hx₀,hx₁,hy₀,hy₁⟩ := dual_pair w₀ w₁ hli
  let u := x-(dotProduct p x/dotProduct p a) • a
  let v := y-(dotProduct p y/dotProduct p a) • a
  refine ⟨u,v,?_,?_,?_,?_,?_,?_⟩
  · simp [u,dotProduct_sub,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ hpa]
  · simp [v,dotProduct_sub,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ hpa]
  · rw [dotProduct_comm] at hx₀
    simp [u,dotProduct_sub,dotProduct_smul,h₀,hx₀]
  · rw [dotProduct_comm] at hx₁
    simp [u,dotProduct_sub,dotProduct_smul,h₁,hx₁]
  · rw [dotProduct_comm] at hy₀
    simp [v,dotProduct_sub,dotProduct_smul,h₀,hy₀]
  · rw [dotProduct_comm] at hy₁
    simp [v,dotProduct_sub,dotProduct_smul,h₁,hy₁]

/-- The two projected-five bounds imply the six-dimensional sum by
submodularity alone: their common intersection contains the literal
group span of dimension at least four. -/
theorem point_union_finrank_le_six
    (G : Submodule K (Matrix (Fin 3) (Fin 3) K)) (q r:Fin 3→K)
    (hG:4≤Module.finrank K G)
    (h1:Module.finrank K (pointBank q ⊔ G : Submodule K (Matrix (Fin 3) (Fin 3) K))≤5)
    (h2:Module.finrank K (rowOnlyBank (K∙r) ⊔ G : Submodule K (Matrix (Fin 3) (Fin 3) K))≤5) :
    Module.finrank K (pointBank q ⊔ rowOnlyBank (K∙r) ⊔ G :
      Submodule K (Matrix (Fin 3) (Fin 3) K))≤6 := by
  let A:=pointBank (Q:=Fin 3) q
  let B:=rowOnlyBank (P:=Fin 3) (K∙r)
  let X:=A⊔G
  let Y:=B⊔G
  have heq : X⊔Y=A⊔B⊔G := by
    change (A⊔G)⊔(B⊔G)=A⊔B⊔G
    apply le_antisymm
    · exact sup_le (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
        (sup_le (le_sup_right.trans le_sup_left) le_sup_right)
    · exact sup_le (sup_le (le_sup_left.trans le_sup_left)
        (le_sup_left.trans le_sup_right)) (le_sup_right.trans le_sup_left)
  have hInter:=Submodule.finrank_mono (show G≤X⊓Y from le_inf le_sup_right le_sup_right)
  have hsum:=Submodule.finrank_sup_add_finrank_inf_eq X Y
  have hrankeq:=congrArg (fun Z:Submodule K (Matrix (Fin 3) (Fin 3) K)=>Module.finrank K Z) heq
  change Module.finrank K X≤5 at h1
  change Module.finrank K Y≤5 at h2
  change Module.finrank K (A⊔B⊔G : Submodule K _)≤6
  omega

#print axioms two_forms_common_line
#print axioms dual_station_directions
#print axioms point_union_finrank_le_six
end M3Twin
