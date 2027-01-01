import FourFixedLowFactorDichotomy

/-! Independent swaps of the two linear factors in each quadratic
produce four literal factor-slot assignments. A rank-three common
factor bank fixes a projective chart for each assignment. -/
noncomputable section
namespace M3Integration
open Classical Module MvPolynomial M3Atoms
open scoped Matrix BigOperators
variable {K X J:Type*} [Field K] [Fintype X]

def fourSwap (u:Fin 2×Fin 2):Fin 4→Fin 4:=
  ![if u.1=0 then 0 else 1,if u.1=0 then 1 else 0,
    if u.2=0 then 2 else 3,if u.2=0 then 3 else 2]

theorem fourSwap_bijective (u:Fin 2×Fin 2):Function.Bijective (fourSwap u):=by
  rcases u with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> decide +revert

theorem four_factor_assignment_dichotomy
    (f:J→Fin 3→PolyLine K X) (p:Fin 4→PolyLine K X)
    (hRank:Module.finrank K (Submodule.span K (Set.range p))≤3)
    (tag:J→Fin 2×Fin 2) (c:J→Fin 4→K) (hc:∀j l,c j l≠0)
    (h:∀j l,confluentFourFrame (f j 0) (f j 1) (f j 2) l=c j l • p (fourSwap (tag j) l)):
    (∃L:Submodule K (PolyLine K X),Module.finrank K L≤2∧∀j k,f j k∈L)∨
      (∃t:J→Fin 2×Fin 2,∀i j,t i=t j→∃z:K,∀k,f j k=z • f i k) := by
  let S:=Submodule.span K (Set.range p)
  by_cases hs:Module.finrank K S≤2
  · left
    refine ⟨S,hs,?_⟩
    intro j k
    have hh:=confluentFourFrame_row_span (f j 0) (f j 1) (f j 2) S
      (fun l=>by rw [h];exact S.smul_mem _ (Submodule.subset_span ⟨_,rfl⟩))
    fin_cases k <;> first | exact hh.1 | exact hh.2.1 | exact hh.2.2
  · right
    refine ⟨tag,?_⟩
    intro i j he
    let q:=p∘fourSwap (tag i)
    have hq:Set.range q=Set.range p:=by
      rw [Set.range_comp,(fourSwap_bijective (tag i)).surjective.range_eq,Set.image_univ]
    have hqRank:Module.finrank K (Submodule.span K (Set.range q))=3:=by
      rw [hq];change Module.finrank K S=3;change Module.finrank K S≤3 at hRank;omega
    obtain ⟨z,h0,h1,h2⟩:=four_factor_same_assignment q hqRank (f i 0) (f i 1) (f i 2)
      (f j 0) (f j 1) (f j 2) (c i) (c j) (hc i) (h i) (fun l=>by rw [h j l,←he];rfl)
    exact ⟨z,fun k=>by fin_cases k <;> assumption⟩

set_option pp.fullNames true
#print axioms fourSwap_bijective
#print axioms four_factor_assignment_dichotomy
end M3Integration
