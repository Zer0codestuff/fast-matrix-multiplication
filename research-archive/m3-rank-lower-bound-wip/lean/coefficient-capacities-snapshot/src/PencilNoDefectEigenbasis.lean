import NativePencilRegular
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
/-! Absence of ker/range intersection at every eigenvalue forces an
eigenbasis over the algebraic closure, with no Jordan normal-form import. -/
namespace M3Native
variable {K V : Type*} [Field K] [IsAlgClosed K]
  [AddCommGroup V] [Module K V] [Module.Finite K V]

theorem pow_ker_eq_ker_of_no_overlap (A : Module.End K V)
    (h : A.ker⊓A.range=(⊥ : Submodule K V)) (n:ℕ) (x:V) (hx : (A^n) x=0) : A x=0 := by
  induction n generalizing x with
  | zero =>
    have he : x=0 := by simpa using hx
    rw [he,map_zero]
  | succ n ih =>
    have hAx : (A^n) (A x)=0 := by
      simpa only [pow_succ,Module.End.mul_apply] using hx
    have he : A (A x)=0 := ih (A x) hAx
    have hm : A x∈A.ker⊓A.range := ⟨LinearMap.mem_ker.mpr he,⟨x,rfl⟩⟩
    rwa [h,Submodule.mem_bot] at hm

theorem maxGenEigenspace_eq_of_no_defect (A : Module.End K V)
    (h : ∀ c:K,(A-c • 1).ker⊓(A-c • 1).range=(⊥ : Submodule K V)) (c:K) :
    A.maxGenEigenspace c=A.eigenspace c := by
  apply le_antisymm
  · intro x hx
    obtain ⟨n,_,hn⟩:=Module.End.mem_genEigenspace.mp hx
    rw [Module.End.eigenspace_def]
    exact LinearMap.mem_ker.mpr (pow_ker_eq_ker_of_no_overlap _ (h c) n x (LinearMap.mem_ker.mp hn))
  · exact (A.genEigenspace c).mono le_top

theorem eigenspace_span_of_no_defect (A : Module.End K V)
    (h : ∀ c:K,(A-c • 1).ker⊓(A-c • 1).range=(⊥ : Submodule K V)) :
    (⨆ c:K,A.eigenspace c)=⊤ := by
  simpa only [maxGenEigenspace_eq_of_no_defect A h] using Module.End.iSup_maxGenEigenspace_eq_top A

theorem eigenbasis_of_no_defect (A : Module.End K V)
    (h : ∀ c:K,(A-c • 1).ker⊓(A-c • 1).range=(⊥ : Submodule K V)) :
    ∃ b : Module.Basis (Fin (Module.finrank K V)) K V,∃ lam : Fin (Module.finrank K V)→K,
      ∀ i,A (b i)=lam i • b i := by
  classical
  let E : Set V := {v | ∃ lam:K,A v=lam • v}
  have he : Submodule.span K E=⊤ := by
    apply eq_top_iff.mpr
    rw [← eigenspace_span_of_no_defect A h]
    apply iSup_le
    intro c v hv
    exact Submodule.subset_span ⟨c,Module.End.mem_eigenspace_iff.mp hv⟩
  obtain ⟨f,hf,hspan,hli⟩:=Submodule.exists_fun_fin_finrank_span_eq K E
  have hd : Module.finrank K (Submodule.span K E)=Module.finrank K V := by rw [he,finrank_top]
  let e:=finCongr hd.symm
  have hspan' : Submodule.span K (Set.range (f ∘ e))=⊤ := by
    rw [Set.range_comp,Set.range_eq_univ.mpr e.surjective,Set.image_univ,hspan,he]
  let b:=Module.Basis.mk (hli.comp _ e.injective) (by rw [hspan'])
  have hlam (i : Fin (Module.finrank K V)) : ∃ lam:K,A (b i)=lam • b i := by
    simpa [b,E] using hf (e i)
  choose lam hlam using hlam
  exact ⟨b,lam,hlam⟩

/-- The diagonalizable property descends through a surjective
intertwiner. This uses only spans of ordinary eigenspaces. -/
theorem eigenspace_span_of_surjective_intertwiner
    {W : Type*} [AddCommGroup W] [Module K W]
    (A : Module.End K V) (B : Module.End K W) (q : V →ₗ[K] W)
    (hq : Function.Surjective q) (hAB : q.comp A=B.comp q)
    (hA : (⨆ c:K,A.eigenspace c)=⊤) :
    (⨆ c:K,B.eigenspace c)=⊤ := by
  have he : (⨆ c:K,A.eigenspace c).map q=⊤ := by
    rw [hA,Submodule.map_top,LinearMap.range_eq_top.mpr hq]
  apply eq_top_iff.mpr
  rw [← he,Submodule.map_iSup]
  apply iSup_le
  intro c
  rintro _ ⟨x,hx,rfl⟩
  apply Submodule.mem_iSup_of_mem c
  apply Module.End.mem_eigenspace_iff.mpr
  have hx' := Module.End.mem_eigenspace_iff.mp hx
  calc
    B (q x)=q (A x) := (LinearMap.congr_fun hAB x).symm
    _=c • q x := by rw [hx',map_smul]

theorem no_defect_of_eigenspace_span (A : Module.End K V)
    (hA : (⨆ c:K,A.eigenspace c)=⊤) (c:K) :
    (A-c • 1).ker⊓(A-c • 1).range=(⊥ : Submodule K V) := by
  let R := ⨆ d ∈ ({c}ᶜ : Set K), A.eigenspace d
  have hd : Disjoint (A.eigenspace c) R :=
    A.eigenspaces_iSupIndep.disjoint_biSup (by simp)
  have he : (A-c • 1).range≤R := by
    rw [← Submodule.map_top,← hA,Submodule.map_iSup]
    apply iSup_le
    intro d
    rintro _ ⟨x,hx,rfl⟩
    have hh := Module.End.mem_eigenspace_iff.mp hx
    by_cases hdc:d=c
    · have hzero : (A-c • 1) x=0 := by
        change A x-c • x=0
        rw [hh,hdc,sub_self]
      rw [hzero]
      exact R.zero_mem
    · apply Submodule.mem_iSup_of_mem d
      apply Submodule.mem_iSup_of_mem (by simpa using hdc : d∈({c}ᶜ : Set K))
      change A x-c • x∈A.eigenspace d
      rw [hh,← sub_smul]
      exact Submodule.smul_mem _ _ hx
  rw [← Module.End.eigenspace_def]
  exact (hd.mono_right he).eq_bot

/-- Absence of defect is inherited by restrictions to invariant
subspaces, since the intersection embeds into the ambient one. -/
theorem no_defect_restrict (A : Module.End K V) (H : Submodule K V)
    (hH : Set.MapsTo A H H)
    (hA : ∀ c:K,(A-c • 1).ker⊓(A-c • 1).range=(⊥ : Submodule K V))
    (c:K) :
    (A.restrict hH-c • 1).ker⊓(A.restrict hH-c • 1).range=
      (⊥ : Submodule K H) := by
  apply eq_bot_iff.mpr
  intro x hx
  have h1 : (A-c • 1) x.val=0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx.1)
  obtain ⟨y,hy⟩ := hx.2
  have h2 : (A-c • 1) y.val=x.val := congrArg Subtype.val hy
  have hm : x.val ∈ (A-c • 1).ker⊓(A-c • 1).range :=
    ⟨LinearMap.mem_ker.mpr h1,⟨y.val,h2⟩⟩
  rw [hA,Submodule.mem_bot] at hm
  rw [Submodule.mem_bot]
  exact Subtype.ext hm

theorem simultaneous_pair_eigenbasis_of_no_defect (A B : Module.End K V)
    (hc : Commute A B)
    (hA : ∀ c:K,(A-c • 1).ker⊓(A-c • 1).range=(⊥ : Submodule K V))
    (hB : ∀ c:K,(B-c • 1).ker⊓(B-c • 1).range=(⊥ : Submodule K V)) :
    ∃ b : Module.Basis (Fin (Module.finrank K V)) K V,
      ∃ lam μ : Fin (Module.finrank K V)→K,
        (∀ i,A (b i)=lam i • b i) ∧ (∀ i,B (b i)=μ i • b i) := by
  classical
  let E : Set V := {v | ∃ lam μ:K,A v=lam • v ∧ B v=μ • v}
  have he : Submodule.span K E=⊤ := by
    apply eq_top_iff.mpr
    rw [← eigenspace_span_of_no_defect A hA]
    apply iSup_le
    intro c
    let H:=A.eigenspace c
    have hinv : Set.MapsTo B H H := by
      intro x hx
      apply Module.End.mem_eigenspace_iff.mpr
      have hh := Module.End.mem_eigenspace_iff.mp hx
      have hc' : A (B x)=B (A x) := LinearMap.congr_fun hc.eq x
      rw [hc',hh,map_smul]
    let B' : Module.End K H := B.restrict hinv
    have h' : (⨆ d:K,B'.eigenspace d)=⊤ :=
      eigenspace_span_of_no_defect B' (no_defect_restrict B H hinv hB)
    have hmap : (⨆ d:K,B'.eigenspace d).map H.subtype=H := by
      rw [h',Submodule.map_top,Submodule.range_subtype]
    change H≤Submodule.span K E
    rw [← hmap,Submodule.map_iSup]
    apply iSup_le
    intro d
    rintro _ ⟨x,hx,rfl⟩
    apply Submodule.subset_span
    refine ⟨c,d,Module.End.mem_eigenspace_iff.mp x.property,?_⟩
    exact congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hx)
  obtain ⟨f,hf,hspan,hli⟩:=Submodule.exists_fun_fin_finrank_span_eq K E
  have hd : Module.finrank K (Submodule.span K E)=Module.finrank K V := by rw [he,finrank_top]
  let e:=finCongr hd.symm
  have hspan' : Submodule.span K (Set.range (f ∘ e))=⊤ := by
    rw [Set.range_comp,Set.range_eq_univ.mpr e.surjective,Set.image_univ,hspan,he]
  let b:=Module.Basis.mk (hli.comp _ e.injective) (by rw [hspan'])
  have hlam (i : Fin (Module.finrank K V)) : ∃ lam μ:K,
      A (b i)=lam • b i ∧ B (b i)=μ • b i := by
    simpa [b,E] using hf (e i)
  choose lam μ hlam hμ using hlam
  exact ⟨b,lam,μ,hlam,hμ⟩

#print axioms pow_ker_eq_ker_of_no_overlap
#print axioms eigenbasis_of_no_defect
#print axioms eigenspace_span_of_surjective_intertwiner
#print axioms no_defect_of_eigenspace_span
#print axioms no_defect_restrict
#print axioms simultaneous_pair_eigenbasis_of_no_defect
end M3Native
