import FiniteNormalGeometry
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! A spanning polynomial curve in K³ has arbitrarily many sampled
directions with every at-most-three subset linearly independent.
The construction avoids finitely many roots, not a geometric
genericity or separability assumption. -/
open scoped BigOperators
namespace M3Integration
open M3Foundation M3Conductor M3Native Module Polynomial
variable {K:Type*} [Field K] [Infinite K]
noncomputable local instance : DecidableEq K := Classical.decEq K

def evalCurve (p:Fin 3→Polynomial K) (t:K) : Fin 3→K :=
  fun i=>(p i).eval t

theorem curve_preimage_small_span_finite
    (p:Fin 3→Polynomial K)
    (htop:Submodule.span K (Set.range (evalCurve p))=⊤)
    (H:Finset K) (hH:H.card≤2) :
    {t:K | evalCurve p t∈Submodule.span K (evalCurve p '' (H:Set K))}.Finite := by
  classical
  let L:=Submodule.span K (evalCurve p '' (H:Set K))
  have hL:Module.finrank K L≤2 := by
    have he:Set.range (fun j:{j // j∈H}=>evalCurve p j.val)=evalCurve p '' (H:Set K) := by
      ext z
      constructor
      · rintro ⟨j,rfl⟩
        exact ⟨j.val,j.property,rfl⟩
      · rintro ⟨t,ht,rfl⟩
        exact ⟨⟨t,ht⟩,rfl⟩
    have hh:=finrank_range_le_card (R:=K) (fun j:{j // j∈H}=>evalCurve p j.val)
    rw [Fintype.card_coe] at hh
    change Module.finrank K (Submodule.span K (Set.range fun j:{j // j∈H}=>evalCurve p j.val))≤H.card at hh
    rw [he] at hh
    exact hh.trans hH
  have hproper:L≠⊤ := by
    intro he
    rw [he,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hL
    omega
  have hex:∃ x:Fin 3→K,x∉L := by
    by_contra! h
    apply hproper
    exact top_le_iff.mp (fun x _=>h x)
  obtain ⟨x,hx⟩:=hex
  obtain ⟨f,hfx,hker⟩:=Submodule.exists_le_ker_of_notMem hx
  obtain ⟨c,hc⟩:=dotLin_surjective f
  let q:Polynomial K:=∑ i:Fin 3,C (c i)*p i
  have he (t:K):q.eval t=f (evalCurve p t) := by
    rw [←hc]
    change (Polynomial.evalRingHom t) q=dotProduct c (evalCurve p t)
    simp [q,evalCurve,dotProduct,map_sum]
  have hq:q≠0 := by
    intro hz
    have hl:Submodule.span K (Set.range (evalCurve p))≤f.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨t,rfl⟩
      exact LinearMap.mem_ker.mpr (by rw [←he,hz,eval_zero])
    rw [htop] at hl
    exact hfx (LinearMap.mem_ker.mp (hl Submodule.mem_top))
  apply (Polynomial.finite_setOf_isRoot hq).subset
  intro t ht
  change q.eval t=0
  rw [he]
  exact LinearMap.mem_ker.mp (hker ht)

def SmallCurveIndependent (p:Fin 3→Polynomial K) (T:Finset K) : Prop :=
  ∀ H:Finset K,H⊆T→H.card≤3→LinearIndepOn K (evalCurve p) (H:Set K)

theorem extend_smallCurveIndependent
    (p:Fin 3→Polynomial K)
    (htop:Submodule.span K (Set.range (evalCurve p))=⊤)
    (T A:Finset K) (hT:SmallCurveIndependent p T) :
    ∃ t:K,t∉T ∧ t∉A ∧ SmallCurveIndependent p (insert t T) := by
  classical
  let J:={H // H∈T.powerset.filter (fun H=>H.card≤2)}
  let bad:Set K:=⋃ H:J,{t:K|evalCurve p t∈Submodule.span K (evalCurve p '' (H.val:Set K))}
  have hbad:bad.Finite := by
    letI : Fintype J:=inferInstanceAs (Fintype {H // H∈T.powerset.filter (fun H=>H.card≤2)})
    apply Set.finite_iUnion
    intro H
    exact curve_preimage_small_span_finite p htop H.val (Finset.mem_filter.mp H.property).2
  obtain ⟨t,ht⟩:=((hbad.union T.finite_toSet).union A.finite_toSet).infinite_compl.nonempty
  have htT:t∉T:=fun he=>ht (Or.inl (Or.inr he))
  have htA:t∉A:=fun he=>ht (Or.inr he)
  refine ⟨t,htT,htA,?_⟩
  intro H hH hcard
  by_cases hmem:t∈H
  · let G:=H.erase t
    have hGT:G⊆T := by
      intro i hi
      obtain ⟨hit,hiH⟩:=Finset.mem_erase.mp hi
      exact (Finset.mem_insert.mp (hH hiH)).resolve_left hit
    have hGcard:G.card≤2 := by
      have hh:=Finset.card_erase_add_one hmem
      change G.card+1=H.card at hh
      omega
    let j:J:=⟨G,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hGT,hGcard⟩⟩
    have hn:evalCurve p t∉Submodule.span K (evalCurve p '' (G:Set K)) := by
      intro h
      exact ht (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨j,h⟩)))
    have hli:=hT G hGT (by omega)
    have hli':LinearIndepOn K (evalCurve p) (insert t (G:Set K)):=hli.insert hn
    rw [←Finset.coe_insert,Finset.insert_erase hmem] at hli'
    exact hli'
  · apply hT H _ hcard
    intro i hi
    exact (Finset.mem_insert.mp (hH hi)).resolve_left (fun h=>hmem (h ▸ hi))

theorem polynomial_curve_MDS_sample
    (p:Fin 3→Polynomial K)
    (htop:Submodule.span K (Set.range (evalCurve p))=⊤)
    (A:Finset K) (m:Nat) :
    ∃ T:Finset K,T.card=m ∧ Disjoint T A ∧ SmallCurveIndependent p T := by
  classical
  induction m with
  | zero =>
      refine ⟨∅,rfl,Finset.disjoint_empty_left A,?_⟩
      intro H hH hcard
      have hHe:H=∅:=Finset.subset_empty.mp hH
      rw [hHe,Finset.coe_empty]
      exact linearIndependent_empty_type
  | succ m ih =>
      obtain ⟨T,hcard,hdis,hT⟩:=ih
      obtain ⟨t,htT,htA,ht⟩:=extend_smallCurveIndependent p htop T A hT
      exact ⟨insert t T,by rw [Finset.card_insert_of_notMem htT,hcard],
        Finset.disjoint_insert_left.mpr ⟨htA,hdis⟩,ht⟩

#print axioms curve_preimage_small_span_finite
#print axioms extend_smallCurveIndependent
#print axioms polynomial_curve_MDS_sample
end M3Integration
