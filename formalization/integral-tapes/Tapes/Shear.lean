module
public import Tapes.Replace

/-! Two inverse elementary changes of basis put both high rays in a marked presentation. -/
@[expose] public section
noncomputable section
namespace Tapes.Cycle
open Matrix Finset
open scoped Classical
variable {K V T : Type} [Field K] [AddCommGroup V] [Module K V]
variable {A B C D : Site K V T}

section
variable {A B C D : Site K V Tri} {s : Tri}

theorem Good.other (g : Good A) (s : Tri) : ∃ t, t ≠ s ∧ Apart K (A.tag s) (A.tag t) := by
  by_contra! h
  apply g.many
  refine ⟨A.tag s,fun t => ?_⟩
  by_cases e : t = s
  · exact ⟨1,by rw [e,one_smul]⟩
  exact notApart (fun a => h t e (a.flip (g.sound s)))

theorem Good.collision (g : Good A) {i j : Tri} (h : ¬Apart K (A.tag i) (A.tag j))
    (ij : i ≠ j) (si : s ≠ i) (sj : s ≠ j) : Repeat A s := by
  obtain ⟨z,hz⟩ := notApart h
  have hs : Apart K (A.tag s) (A.tag j) := by
    by_contra e
    apply g.many
    refine ⟨A.tag j,fun t => ?_⟩
    rcases exhaust si sj ij t with rfl|rfl|rfl
    · exact notApart e
    · exact ⟨z,hz⟩
    · exact ⟨1,one_smul _ _⟩
  obtain ⟨a,hs',hj⟩ := hs.read
  constructor
  · refine ⟨a,fun t => ?_⟩
    rcases exhaust si sj ij t with rfl|rfl|rfl <;> simp [hs',hj,← hz,si,sj]
  intro u v hu hv
  have e : ¬Apart K (A.tag j) (A.tag i) := fun he => h (he.flip (g.sound i))
  have U : u = i ∨ u = j := (exhaust si sj ij u).resolve_left hu
  have V : v = i ∨ v = j := (exhaust si sj ij v).resolve_left hv
  rcases U with rfl|rfl <;> rcases V with rfl|rfl <;>
    first | assumption | exact fun he => he (Submodule.mem_span_singleton_self _)

theorem Good.cases (g : Good A) : Distinct A ∨ ∃ s, Repeat A s := by
  by_cases h : Distinct A
  · exact Or.inl h
  unfold Distinct at h
  push Not at h
  obtain ⟨i,j,hij,e⟩ := h
  obtain ⟨s,hi,hj⟩ := three hij
  exact Or.inr ⟨s,g.collision e hij hi hj⟩

theorem Named.all {A : Site K V Tri} {s : Tri} (h : Named A s) (o : Off A s) :
    ∀ t, Named A t := by
  intro t
  by_cases ht : t = s
  · rwa [ht]
  obtain ⟨u,ut,us⟩ := three ht
  obtain ⟨a,h₁,h₂⟩ := (o t u ht us ut.symm).read
  obtain ⟨b,hb⟩ := h
  refine ⟨a - a (A.tag s) • b,fun v => ?_⟩
  rw [LinearMap.sub_apply, LinearMap.smul_apply,hb,smul_eq_mul]
  rcases exhaust ht ut.symm us.symm v with rfl|rfl|rfl <;> split_ifs <;> simp_all

def Aligned (K : Type) [Field K] [Module K V] (x y z : V) :=
  (∃ f : Form K V, f x = 1 ∧ f y = 0 ∧ f z = 0) ∨
    (∃ a : K, a • y = x) ∨ (∃ a : K, a • z = x)

theorem Good.aligned (g : Good A) (h : Aligned K (A.tag 0) (A.tag 1) (A.tag 2)) :
    Marked A 0 ∨ Repeat A 0 := by
  rcases g.cases with d|⟨t,ht⟩
  · left
    left
    rcases h with ⟨f,hf,h1,h2⟩|h|h
    · apply Named.all _ (d.off 0)
      refine ⟨f,fun u => ?_⟩
      rcases tri_cases u with rfl|rfl|rfl <;> simp [hf,h1,h2]
    · exact False.elim (d 0 1 (by decide) (Submodule.mem_span_singleton.mpr h))
    exact False.elim (d 0 2 (by decide) (Submodule.mem_span_singleton.mpr h))
  by_cases h : t = 0
  · exact Or.inr (h ▸ ht)
  exact Or.inl (Or.inr ⟨t,h,ht⟩)

theorem align (x y z : V) (h : Apart K x z) :
    ∃ r : K, ∀ q : K, Aligned K x (y + r • z) (z - q • (y + r • z)) := by
  by_cases hh : x ∈ Submodule.span K ({y,z} : Set V)
  · obtain ⟨a,b,e⟩ := Submodule.mem_span_pair.mp hh
    have ha : a ≠ 0 := by
      intro ez
      apply h
      exact Submodule.mem_span_singleton.mpr ⟨b,by simpa [ez] using e⟩
    refine ⟨b/a,fun q => Or.inr (Or.inl ⟨a,?_⟩)⟩
    rw [smul_add,smul_smul,mul_div_cancel₀ _ ha,e]
  obtain ⟨f,fx,ker⟩ := Submodule.exists_le_ker_of_notMem hh
  have fy : f y = 0 := ker (Submodule.subset_span (by simp))
  have fz : f z = 0 := ker (Submodule.subset_span (by simp))
  refine ⟨0,fun q => Or.inl ⟨(f x)⁻¹ • f,?_⟩⟩
  simp [fx,fy,fz]

theorem alignOther (K : Type) [Field K] [Module K V] (x y z : V) :
    ∃ q : K, Aligned K x (y + q • z) z := by
  by_cases h : Apart K x z
  · obtain ⟨q,hq⟩ := align x y z h
    exact ⟨q,by simpa using hq 0⟩
  exact ⟨0,Or.inr (Or.inr (notApart h))⟩

theorem repeatedPair (A : Site K V Tri) {s i : Tri} (ha : Repeat A s) (hi : s ≠ i) :
    Repeat (A.withTags ![A.tag s,A.tag i,A.tag i]) 0 := by
  obtain ⟨a,h⟩ := ha.1
  constructor
  · refine ⟨a,fun t => ?_⟩
    rcases tri_cases t with rfl|rfl|rfl <;> simp [h s,h i,hi]
  intro t u ht hu e
  apply e
  have hv : (![A.tag s,A.tag i,A.tag i] : Tri → V) t = A.tag i := by
    rcases tri_cases t with rfl|rfl|rfl <;> first | contradiction | rfl
  have hw : (![A.tag s,A.tag i,A.tag i] : Tri → V) u = A.tag i := by
    rcases tri_cases u with rfl|rfl|rfl <;> first | contradiction | rfl
  rw [Site.withTags_tag,hv,hw]
  exact Submodule.mem_span_singleton_self _

end
end Tapes.Cycle
