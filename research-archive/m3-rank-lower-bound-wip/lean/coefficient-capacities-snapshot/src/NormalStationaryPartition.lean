import NormalStationaryClasses
import MMRank.ConnectivityCost
/-! Finite normalized mask partition: independent coordinate sections
count the number of active one-dimensional physical test groups. -/
namespace M3Foundation
open scoped BigOperators Matrix
open M3Conductor M3Native M3Pointcap
variable {K I:Type*} [Field K] [Fintype I] [Infinite K]

noncomputable def allMaskClasses (p:I→(Fin 3→K)→ₗ[K]K):Finset ((Fin 3→K)→ₗ[K]K):=by
  classical
  exact Finset.univ.image p

noncomputable def activeMaskClasses (p:I→(Fin 3→K)→ₗ[K]K) (D:Submodule K (I→K)):
    Finset ((Fin 3→K)→ₗ[K]K):=by
  classical
  exact (allMaskClasses p).filter (fun f=>MMRank.coordinateSection K D (maskClassSet p f)≠⊥)

theorem activeMaskClasses_card
    (p:I→(Fin 3→K)→ₗ[K]K) (D:Submodule K (I→K)) (hinv:DiagInvariant p D)
    (hOne:∀ f∈activeMaskClasses p D,Module.finrank K (MMRank.coordinateSection K D (maskClassSet p f))=1) :
    (activeMaskClasses p D).card=Module.finrank K D := by
  classical
  let F:=allMaskClasses p
  let b:↥F→Set I:=fun f=>maskClassSet p f.val
  have hd:Pairwise (fun i j:↥F=>Disjoint (b i) (b j)):=by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro k hki hkj
    have hi:p k=i.val:=hki
    have hj:p k=j.val:=hkj
    exact hij (Subtype.ext (hi.symm.trans hj))
  have hc:∀ i:I,∃ f:↥F,i∈b f:=by
    intro i
    refine ⟨⟨p i,?_⟩,rfl⟩
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hs:∀ f:↥F,∀ x∈D,MMRank.coordinateProjection K (b f) x∈D:=by
    intro f x hx
    obtain ⟨i,hi,he⟩:=Finset.mem_image.mp f.property
    have heq:MMRank.coordinateProjection K (b f) x=classMask p i x:=by
      funext j
      by_cases hj:p j=f.val
      · have hb:j∈b f:=hj
        rw [← he] at hj
        simp [MMRank.coordinateProjection_apply,hb,classMask,hj]
      · have hb:j∉b f:=hj
        rw [← he] at hj
        simp [MMRank.coordinateProjection_apply,hb,classMask,hj]
    rw [heq]
    exact classMask_mem hinv i x hx
  have hsum:=MMRank.finrank_iSup_eq_sum_of_iSupIndep
    (fun f:↥F=>MMRank.coordinateSection K D (b f)) (MMRank.coordinateSections_iSupIndep D b hd)
  rw [MMRank.coordinateSections_iSup_eq D b hd hc hs] at hsum
  have heq (f:↥F):Module.finrank K (MMRank.coordinateSection K D (b f))=
      if f.val∈activeMaskClasses p D then 1 else 0:=by
    split_ifs with h
    · exact hOne f.val h
    · have hz:MMRank.coordinateSection K D (b f)=⊥:=by
        by_contra hn
        exact h (Finset.mem_filter.mpr ⟨f.property,hn⟩)
      rw [hz,finrank_bot]
  simp_rw [heq] at hsum
  have hsub:activeMaskClasses p D⊆F:=Finset.filter_subset _ _
  have hcard:(Finset.univ.filter (fun f:↥F=>f.val∈activeMaskClasses p D)).card=(activeMaskClasses p D).card:=by
    apply Finset.card_bij (fun f _=>f.val)
    · intro f hf; exact (Finset.mem_filter.mp hf).2
    · intro f1 hf1 f2 hf2 he; exact Subtype.ext he
    · intro f hf
      exact ⟨⟨f,hsub hf⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩,rfl⟩
  rw [← Finset.sum_filter] at hsum
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at hsum
  rw [hcard] at hsum
  exact hsum.symm

theorem stationary_group_support_disjoint
    (p:I→(Fin 3→K)→ₗ[K]K) (D:Submodule K (I→K))
    (G:↥(activeMaskClasses p D)→Finset I)
    (hG:∀ f i,i∈G f→p i=f.val) :Pairwise fun f g=>Disjoint (G f) (G g) := by
  intro f g hfg
  apply Finset.disjoint_left.mpr
  intro i hi hg
  exact hfg (Subtype.ext ((hG f i hi).symm.trans (hG g i hg)))

variable {J:Type*} [Fintype J]

theorem distinct_group_saving_count (G:J→Finset I)
    (hDisj:Pairwise fun i j=>Disjoint (G i) (G j))
    (hLo:∀ j,2≤(G j).card) (hHi:∀ j,(G j).card≤3)
    (b:ℕ) (hBudget:∑ j,(G j).card≤b) :
    3*Fintype.card J≤b+(Finset.univ.filter (fun j=>(G j).card=2)).card := by
  classical
  have hlocal(j:J):3=(G j).card+(if (G j).card=2 then 1 else 0):=by
    have hl:=hLo j
    have hh:=hHi j
    split_ifs <;> omega
  have he:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun j _=>hlocal j)
  rw [Finset.sum_add_distrib] at he
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at he
  rw [← Finset.sum_filter] at he
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at he
  omega

#print axioms activeMaskClasses_card
#print axioms stationary_group_support_disjoint
#print axioms distinct_group_saving_count
end M3Foundation
