import PolynomialLowRankFactor
import Mathlib.Algebra.Polynomial.Roots

/-! Elementary root-count terminal for the nonsymmetric defect-one,
one-dimensional physical quotient. No algebraic-curve classification. -/
open scoped BigOperators
namespace M3Integration
open Polynomial
variable {K:Type*} [Field K] [DecidableEq K]

theorem adjugate_nodeBudget_impossible {J:Type*} [Fintype J] [DecidableEq J]
    (t:J→K) (ht:Function.Injective t) (hn:8≤Fintype.card J)
    (P:Finset J) (hP:6≤P.card)
    (g:K[X]) (hg:g≠0) (u v:Fin 3→K[X])
    (hu:∃ i,u i≠0) (hv:∃ j,0<(v j).natDegree)
    (hdeg:∀ i j,(g*u i*v j).natDegree≤4)
    (hproj:(P.filter (fun j=>g.eval (t j)≠0)).card≤3)
    (hregular:(∀ i,(u i).natDegree=0)→
      (Finset.univ.filter (fun j:J=>g.eval (t j)≠0)).card≤3) : False := by
  classical
  let R:Finset J:=Finset.univ.filter (fun j=>g.eval (t j)=0)
  have hR:R.card≤g.natDegree := by
    let S:=R.image t
    have hsub:S.val⊆g.roots := by
      intro z hz
      obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp (show z∈S from hz)
      exact (Polynomial.mem_roots hg).mpr ((Finset.mem_filter.mp hj).2)
    have h:=Polynomial.card_le_degree_of_subset_roots (Z:=S) hsub
    change (R.image t).card≤g.natDegree at h
    rw [Finset.card_image_of_injective _ ht] at h
    exact h
  have hprojRoot:(P.filter (fun j=>g.eval (t j)=0)).card≤R.card :=
    Finset.card_le_card (fun j hj=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩)
  have hsplit:=Finset.card_filter_add_card_filter_not (s:=P) (p:=fun j=>g.eval (t j)=0)
  change (P.filter (fun j=>g.eval (t j)=0)).card+(P.filter (fun j=>g.eval (t j)≠0)).card=P.card at hsplit
  have hg3:3≤g.natDegree := by omega
  obtain ⟨q,hq⟩:=hv
  have hq0:v q≠0:=by intro he;simp [he] at hq
  have hconst:∀ i,(u i).natDegree=0 := by
    intro i
    by_cases h0:u i=0
    · simp [h0]
    · have h:=polynomial_rankone_degree_budget g hg u v 4 hdeg i q h0 hq0
      omega
  obtain ⟨i,hi⟩:=hu
  have hg4:=polynomial_rankone_degree_budget g hg u v 4 hdeg i q hi hq0
  have hsplitAll:=Finset.card_filter_add_card_filter_not (s:=(Finset.univ:Finset J)) (p:=fun j=>g.eval (t j)=0)
  have hreg:=hregular hconst
  change R.card+(Finset.univ.filter (fun j:J=>g.eval (t j)≠0)).card = _ at hsplitAll
  rw [Finset.card_univ] at hsplitAll
  omega

set_option pp.fullNames true
#print axioms adjugate_nodeBudget_impossible
end M3Integration
