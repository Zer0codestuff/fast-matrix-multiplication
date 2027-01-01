import PolynomialMDSsample
import ConicRowplaneFour

/-! Finite-preimage avoidance version of MDS sampling. The row curve
need not be polynomial or separable; any nonzero fibre choice works. -/
open scoped BigOperators Matrix
namespace M3Integration
open Module
variable {K:Type*} [Field K] [IsAlgClosed K]
noncomputable local instance : DecidableEq K := Classical.decEq K

def SmallIndependentMap (b:K→Fin 3→K) (T:Finset K) : Prop :=
  ∀ H:Finset K,H⊆T→H.card≤3→LinearIndepOn K b (H:Set K)

theorem extend_finiteAvoidance_MDS (b:K→Fin 3→K)
    (hfinite:∀ H:Finset K,H.card≤2→
      {t:K | b t∈Submodule.span K (b '' (H:Set K))}.Finite)
    (T:Finset K) (hT:SmallIndependentMap b T) :
    ∃ t:K,t∉T ∧ SmallIndependentMap b (insert t T) := by
  classical
  let J:={H // H∈T.powerset.filter (fun H=>H.card≤2)}
  let bad:Set K:=⋃ H:J,{t:K|b t∈Submodule.span K (b '' (H.val:Set K))}
  have hbad:bad.Finite := by
    letI : Fintype J:=inferInstanceAs (Fintype {H // H∈T.powerset.filter (fun H=>H.card≤2)})
    apply Set.finite_iUnion
    intro H
    exact hfinite H.val (Finset.mem_filter.mp H.property).2
  obtain ⟨t,ht⟩:=(hbad.union T.finite_toSet).infinite_compl.nonempty
  have htT:t∉T:=fun he=>ht (Or.inr he)
  refine ⟨t,htT,?_⟩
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
    have hn:b t∉Submodule.span K (b '' (G:Set K)) := by
      intro h
      exact ht (Or.inl (Set.mem_iUnion.mpr ⟨j,h⟩))
    have hli:=hT G hGT (by omega)
    have hli':LinearIndepOn K b (insert t (G:Set K)):=hli.insert hn
    rw [←Finset.coe_insert,Finset.insert_erase hmem] at hli'
    exact hli'
  · apply hT H _ hcard
    intro i hi
    exact (Finset.mem_insert.mp (hH hi)).resolve_left (fun h=>hmem (h ▸ hi))

theorem finiteAvoidance_MDS_sample (b:K→Fin 3→K)
    (hfinite:∀ H:Finset K,H.card≤2→
      {t:K | b t∈Submodule.span K (b '' (H:Set K))}.Finite) (m:Nat) :
    ∃ T:Finset K,T.card=m ∧ SmallIndependentMap b T := by
  classical
  induction m with
  | zero=>
    refine ⟨∅,rfl,?_⟩
    intro H hH hcard
    have he:H=∅:=Finset.subset_empty.mp hH
    rw [he,Finset.coe_empty]
    exact linearIndependent_empty_type
  | succ m ih=>
    obtain ⟨T,hcard,hT⟩:=ih
    obtain ⟨t,ht,hnew⟩:=extend_finiteAvoidance_MDS b hfinite T hT
    exact ⟨insert t T,by rw [Finset.card_insert_of_notMem ht,hcard],hnew⟩

theorem finiteAvoidance_of_conic_fibres
    (E:Submodule K (MatThree K)) (he:Module.finrank K E=5)
    (F:MatThree K→ₗ[K] Matrix (Fin 2) (Fin 2) K) (hF:normalDetGuard (frobNormalBank E) F)
    (A:(Fin 3→K)≃ₗ[K](Fin 3→K)) (b:K→Fin 3→K)
    (hb:∀ t,b t≠0) (hE:∀ t,Matrix.vecMulVec (A (affineQuad t)) (b t)∈E)
    (G:Finset K) (hG:G.card≤2) :
    {t:K | b t∈Submodule.span K (b '' (G:Set K))}.Finite := by
  classical
  let H:=Submodule.span K (b '' (G:Set K))
  have hH:Module.finrank K H≤2 := by
    have he':Set.range (fun j:{j // j∈G}=>b j.val)=b '' (G:Set K) := by
      ext v
      constructor
      · rintro ⟨j,rfl⟩;exact ⟨j.val,j.property,rfl⟩
      · rintro ⟨t,ht,rfl⟩;exact ⟨⟨t,ht⟩,rfl⟩
    have h:=finrank_range_le_card (R:=K) (fun j:{j // j∈G}=>b j.val)
    rw [he',Fintype.card_coe] at h
    exact h.trans hG
  by_contra hn
  let J:=↥{t:K | b t∈H}
  letI : Infinite J:=Set.infinite_coe_iff.mpr hn
  let t:Fin 4→K:=fun i=>((Infinite.natEmbedding J) i.val).val
  have ht:Function.Injective t := by
    intro i j h
    exact Fin.ext ((Infinite.natEmbedding J).injective (Subtype.ext h))
  exact rankone_conic_four_outside_rowplane E he F hF A t ht (b ∘ t)
    (fun i=>hb (t i)) (fun i=>hE (t i)) H hH (fun i=>((Infinite.natEmbedding J) i.val).property)

#print axioms finiteAvoidance_MDS_sample
#print axioms finiteAvoidance_of_conic_fibres
end M3Integration
