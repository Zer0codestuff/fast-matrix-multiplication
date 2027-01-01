import PolynomialRankOpen

/-! Simultaneously freeze every literal subfamily rank on a nonempty
polynomial open. This lets a single ground specialization certify the
projective support partition and all MDS ranks of the rational source. -/
noncomputable section
open Classical
open scoped BigOperators
namespace M3Integration
open MvPolynomial Module
variable {K σ I J:Type*} [Field K] [Finite σ] [Fintype I] [Fintype J] [DecidableEq J]

theorem polynomial_all_subset_ranks_open (M:I→J→MvPolynomial σ K) :
    ∃ p:MvPolynomial σ K,p≠0 ∧ ∀ eta:σ→K,MvPolynomial.eval eta p≠0→
      ∀ H:Finset J,
      Module.finrank K (Submodule.span K (Set.range fun j:↥H=>specializedColumns M eta j.val))=
      Module.finrank (PolyFraction σ K) (Submodule.span (PolyFraction σ K)
        (Set.range fun j:↥H=>symbolicColumns M j.val)) := by
  have hex(H:Finset J):∃ q:MvPolynomial σ K,q≠0∧∀ eta:σ→K,eval eta q≠0→
      Module.finrank K (Submodule.span K (Set.range fun j:↥H=>specializedColumns M eta j.val))=
      Module.finrank (PolyFraction σ K) (Submodule.span (PolyFraction σ K)
        (Set.range fun j:↥H=>symbolicColumns M j.val)) :=
    polynomial_column_span_open (fun i (j:↥H)=>M i j.val)
  choose q hq hOpen using hex
  let p:=∏ H:Finset J,q H
  have hp:p≠0:=Finset.prod_ne_zero_iff.mpr (fun H _=>hq H)
  refine ⟨p,hp,?_⟩
  intro eta hη H
  change eval eta (∏ H:Finset J,q H)≠0 at hη
  rw [map_prod] at hη
  exact hOpen H eta ((Finset.prod_ne_zero_iff.mp hη) H (Finset.mem_univ _))

theorem singleton_span_rank_zero_iff
    {F X:Type*} [Field F] [AddCommGroup X] [Module F X] [Module.Finite F X]
    (x:X) : Module.finrank F (F∙x)=0↔x=0 := by
  constructor
  · intro h
    have hb: F∙x=⊥:=Submodule.finrank_eq_zero.mp h
    have hm:=Submodule.mem_span_singleton_self x (R:=F)
    rwa [hb,Submodule.mem_bot] at hm
  · rintro rfl
    rw [Submodule.span_zero_singleton,finrank_bot]

theorem pair_span_rank_one_iff
    {F X:Type*} [Field F] [AddCommGroup X] [Module F X] [Module.Finite F X]
    (x y:X) (hx:x≠0) :
    Module.finrank F (Submodule.span F {x,y})=1↔y∈F∙x := by
  have hle:F∙x≤Submodule.span F {x,y}:=Submodule.span_mono (by intro a ha;simp_all)
  constructor
  · intro h
    have he:F∙x=Submodule.span F {x,y}:=Submodule.eq_of_le_of_finrank_le hle (by rw [h,finrank_span_singleton hx])
    rw [he]
    exact Submodule.subset_span (by simp)
  · intro hy
    have he:Submodule.span F {x,y}=F∙x:=by
      apply le_antisymm
      · apply Submodule.span_le.mpr
        intro m hm
        rcases Set.mem_insert_iff.mp hm with hm|hm
        · rw [hm];exact Submodule.mem_span_singleton_self x
        · rw [Set.mem_singleton_iff.mp hm];exact hy
      · exact hle
    rw [he,finrank_span_singleton hx]

theorem finite_pair_family_span
    {F X A:Type*} [Field F] [AddCommGroup X] [Module F X] [DecidableEq A]
    (a:A→X) (i j:A) :
    Submodule.span F (Set.range fun k:↥({i,j}:Finset A)=>a k.val)=Submodule.span F {a i,a j} := by
  congr 1
  ext m
  constructor
  · rintro ⟨k,rfl⟩
    rcases Finset.mem_insert.mp k.property with h|h
    · simp [h]
    · simp [Finset.mem_singleton.mp h]
  · intro h
    rcases Set.mem_insert_iff.mp h with rfl|h
    · exact ⟨⟨i,by simp⟩,rfl⟩
    · rw [Set.mem_singleton_iff] at h
      exact ⟨⟨j,by simp⟩,h.symm⟩

theorem finite_single_family_span
    {F X A:Type*} [Field F] [AddCommGroup X] [Module F X] [DecidableEq A]
    (a:A→X) (i:A) :
    Submodule.span F (Set.range fun k:↥({i}:Finset A)=>a k.val)=F∙a i := by
  congr 1
  ext m
  constructor
  · rintro ⟨j,rfl⟩
    simp [Finset.mem_singleton.mp j.property]
  · intro h
    rw [Set.mem_singleton_iff] at h
    exact ⟨⟨i,by simp⟩,h.symm⟩

set_option pp.fullNames true
#print axioms polynomial_all_subset_ranks_open
#print axioms singleton_span_rank_zero_iff
#print axioms pair_span_rank_one_iff
#print axioms finite_pair_family_span
#print axioms finite_single_family_span
end M3Integration
