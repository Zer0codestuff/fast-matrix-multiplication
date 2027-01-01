import NativeFourSupport

/-! A nonzero source and its annihilating row have a transverse
annihilator pair. Their two independent rows span the full source
annihilator, with no characteristic restriction. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor Module
variable {K:Type*} [Field K]

theorem tangent_annihilator_pair
    (eta f theta:Fin 3→K) (heta:eta≠0) (hf:f≠0)
    (hfe:dotProduct f eta=0) (hft:dotProduct f theta=0)
    (ht:theta∉K∙eta) :
    ∃ g:Fin 3→K,dotProduct g eta=0∧dotProduct g theta≠0∧
      ∀ df:Fin 3→K,dotProduct df eta=0→∃ a b:K,df=a • f+b • g := by
  obtain ⟨F,hF,hker⟩:=Submodule.exists_le_ker_of_notMem ht
  obtain ⟨g,hg⟩:=dotLin_surjective F
  have hge:dotProduct g eta=0:=by
    have hh:=LinearMap.mem_ker.mp (hker (Submodule.mem_span_singleton_self eta))
    rwa [←hg] at hh
  have hgt:dotProduct g theta≠0:=by
    intro hz
    exact hF (by rw [←hg];exact hz)
  let H:Submodule K (Fin 3→K):=(dotLin eta).ker
  have hH:Module.finrank K H=2:=by
    have hh:=nonzeroForm_ker_finrank (dotLin eta) (fun hz=>heta (dotLin_injective (by simpa using hz)))
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    change Module.finrank K H+1=3 at hh
    omega
  have hfH:f∈H:=by
    apply LinearMap.mem_ker.mpr
    change dotProduct eta f=0
    rw [dotProduct_comm,hfe]
  have hgH:g∈H:=by
    apply LinearMap.mem_ker.mpr
    change dotProduct eta g=0
    rw [dotProduct_comm,hge]
  have hnot:g∉K∙f:=by
    intro hmem
    obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp hmem
    apply hgt
    rw [←ha,smul_dotProduct,hft,smul_zero]
  have hline:K∙f≤H:=(Submodule.span_singleton_le_iff_mem _ _).mpr hfH
  have hline':K∙g≤H:=(Submodule.span_singleton_le_iff_mem _ _).mpr hgH
  have hdim:Module.finrank K (↥((K∙f:Submodule K (Fin 3→K))⊔K∙g))=2:=by
    rw [Submodule.finrank_sup_span_singleton hnot,finrank_span_singleton hf]
  have he:((K∙f:Submodule K (Fin 3→K))⊔K∙g)=H:=
    Submodule.eq_of_le_of_finrank_le (sup_le hline hline') (by omega)
  refine ⟨g,hge,hgt,?_⟩
  intro df hdf
  have hdfH:df∈H:=by
    apply LinearMap.mem_ker.mpr
    change dotProduct eta df=0
    rw [dotProduct_comm,hdf]
  rw [←he] at hdfH
  obtain ⟨x,hx,y,hy,hxy⟩:=Submodule.mem_sup.mp hdfH
  obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp hx
  obtain ⟨b,hb⟩:=Submodule.mem_span_singleton.mp hy
  exact ⟨a,b,by rw [ha,hb,hxy]⟩

theorem tangent_choose_direction
    (eta f:Fin 3→K) (heta:eta≠0) (hf:f≠0) (hfe:dotProduct f eta=0) :
    ∃ theta:Fin 3→K,dotProduct f theta=0∧theta∉K∙eta := by
  let H:Submodule K (Fin 3→K):=(dotLin f).ker
  have hH:Module.finrank K H=2:=by
    have hh:=nonzeroForm_ker_finrank (dotLin f) (fun hz=>hf (dotLin_injective (by simpa using hz)))
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    change Module.finrank K H+1=3 at hh
    omega
  have hn:¬H≤K∙eta:=by
    intro he
    have hh:=Submodule.finrank_mono he
    rw [hH,finrank_span_singleton heta] at hh
    omega
  by_contra! h
  exact hn (fun x hx=>h x (LinearMap.mem_ker.mp hx))

theorem tangent_varying_row_scalar
    (eta kappa f df:Fin 3→K)
    (heta:eta≠0) (hk:kappa∉K∙eta) (hf:f≠0)
    (hfe:dotProduct f eta=0) (hfk:dotProduct f kappa=0)
    (hde:dotProduct df eta=0) (hdk:dotProduct df kappa=0) :
    ∃ a:K,df=a • f := by
  obtain ⟨g,hge,hgk,hspan⟩:=tangent_annihilator_pair eta f kappa heta hf hfe hfk hk
  obtain ⟨a,b,hab⟩:=hspan df hde
  have hh:=hdk
  rw [hab,add_dotProduct,smul_dotProduct,smul_dotProduct,hfk,smul_zero,zero_add] at hh
  have hb: b=0:=(smul_eq_zero.mp hh).resolve_right hgk
  exact ⟨a,by rw [hab,hb,zero_smul,add_zero]⟩

set_option pp.fullNames true
#print axioms tangent_annihilator_pair
#print axioms tangent_choose_direction
#print axioms tangent_varying_row_scalar
end M3Integration
