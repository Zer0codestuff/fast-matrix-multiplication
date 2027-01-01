import BinaryConductorPencil

/-! The original exact pencil chain, with range inequality supplied
directly by coordinate multiplication over the rational field. -/
noncomputable section
namespace M3Integration
open Classical Module M3Atoms
open scoped Matrix BigOperators
variable {K V W:Type*} [Field K]
variable [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem binary_pencil_chain_of_range_ne [Nontrivial V]
    (A B : V→ₗ[K] W)
    (hV : Module.finrank K V=2) (hW : Module.finrank K W=3)
    (hNe:A.range≠B.range)
    (hfull : ∀ x y : K, x≠0 ∨ y≠0 → Function.Injective (x • A+y • B)) :
    ∃ v w : V, v≠0 ∧ w∉K∙v ∧ A w=B v ∧ B w∉A.range := by
  classical
  have ha : Function.Injective A := by simpa using hfull 1 0 (Or.inl one_ne_zero)
  have hb : Function.Injective B := by simpa using hfull 0 1 (Or.inr one_ne_zero)
  have har : Module.finrank K A.range=2 := by
    rw [← (LinearEquiv.ofInjective A ha).finrank_eq,hV]
  have hbr : Module.finrank K B.range=2 := by
    rw [← (LinearEquiv.ofInjective B hb).finrank_eq,hV]
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq A.range B.range
  have hsup : Module.finrank K (↑(A.range⊔B.range : Submodule K W) : Type _)≤3 := by
    simpa [hW] using Submodule.finrank_le (A.range⊔B.range : Submodule K W)
  have hnon : A.range⊓B.range≠⊥ := by
    intro hz
    rw [hz,finrank_bot,har,hbr] at hdim
    omega
  obtain ⟨a,haAB,ha0⟩ := (Submodule.ne_bot_iff _).mp hnon
  obtain ⟨v,hv⟩ := haAB.2
  obtain ⟨w,hw⟩ := haAB.1
  have hv0 : v≠0 := by
    intro hz
    apply ha0
    rw [← hv,hz,map_zero]
  have haw : A w=B v := hw.trans hv.symm
  have hwn : w∉K∙v := by
    intro hh
    obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp hh
    have hzero : ((-z) • A+(1:K) • B) v=(((-z) • A+(1:K) • B) 0) := by
      simp only [LinearMap.add_apply,LinearMap.smul_apply,one_smul,map_zero,smul_zero,add_zero]
      rw [← haw,← hz,map_smul,neg_smul,neg_add_cancel]
    exact hv0 ((hfull (-z) 1 (Or.inr one_ne_zero)) hzero)
  have hVtop : K∙v⊔K∙w=⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Submodule.finrank_sup_span_singleton hwn,finrank_span_singleton hv0,hV]
  refine ⟨v,w,hv0,hwn,haw,?_⟩
  intro hBw
  have hBv : B v∈A.range := ⟨w,haw⟩
  have hle : B.range≤A.range := by
    intro x hx
    obtain ⟨z,rfl⟩ := hx
    have hz : z∈K∙v⊔K∙w := hVtop.symm ▸ Submodule.mem_top
    obtain ⟨x,hx,y,hy,hxy⟩ := Submodule.mem_sup.mp hz
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨d,hd⟩ := Submodule.mem_span_singleton.mp hy
    rw [← hxy,← hc,← hd,map_add,map_smul,map_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hBv)
      (Submodule.smul_mem _ _ hBw)
  have hEq : B.range=A.range := Submodule.eq_of_le_of_finrank_le hle (by rw [har,hbr])
  exact hNe hEq.symm

theorem binary_pencil_chain_spans_of_range_ne [Nontrivial V]
    (A B : V→ₗ[K] W)
    (hV : Module.finrank K V=2) (hW : Module.finrank K W=3)
    (hNe:A.range≠B.range)
    (hfull : ∀ x y : K, x≠0 ∨ y≠0 → Function.Injective (x • A+y • B)) :
    ∃ v w : V,A w=B v ∧ (K∙(A v)⊔K∙(A w)⊔K∙(B w)=⊤) := by
  obtain ⟨v,w,hv,hw,hchain,houtside⟩ := binary_pencil_chain_of_range_ne A B hV hW hNe hfull
  refine ⟨v,w,hchain,?_⟩
  have ha : Function.Injective A := by simpa using hfull 1 0 (Or.inl one_ne_zero)
  have hv0 : A v ≠ 0 := by
    intro hz
    exact hv (ha (hz.trans A.map_zero.symm))
  have hw0 : A w∉K∙(A v) := by
    intro hz
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hz
    apply hw
    refine Submodule.mem_span_singleton.mpr ⟨c,ha ?_⟩
    rw [map_smul]
    exact hc
  have h01 : K∙(A v)⊔K∙(A w)≤A.range := sup_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨v,rfl⟩)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨w,rfl⟩)
  have hz : B w∉K∙(A v)⊔K∙(A w) := fun h=>houtside (h01 h)
  apply Submodule.eq_top_of_finrank_eq
  rw [Submodule.finrank_sup_span_singleton hz,Submodule.finrank_sup_span_singleton hw0,
      finrank_span_singleton hv0,hW]


set_option pp.fullNames true
#print axioms binary_pencil_chain_of_range_ne
#print axioms binary_pencil_chain_spans_of_range_ne
end M3Integration
