import ProjectedDyadBank
import ZeroFreeHankelDichotomy
import ConicAffineChart
import ConicFiveUniqueness
/-! Project a node, apply the actual 3×3 Hankel classification, and
compare five shared affine nodes. The entire MDS3×4 critical dyad bank
then lies on one nonzero quadratic conic in the first factor. -/
open scoped BigOperators Matrix
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3SharpPlane Module
variable {K J : Type*} [Field K] [IsAlgClosed K] [Fintype J] [DecidableEq J]

theorem projected_bank_affine_conic (a:J→Fin 3→K) (b:J→Fin 4→K) (j0:J)
    (ha : ∀ j,a j≠0) (hb : ∀ j,b j≠0) (hcount:8≤Fintype.card J)
    (haRank:∀ H:Finset J,min 3 H.card≤Module.finrank K (selectedSpan (K:=K) a H))
    (hbRank:∀ H:Finset J,min 4 H.card≤Module.finrank K (selectedSpan (K:=K) b H))
    (hspan:Module.finrank K (Submodule.span K (Set.range fun j=>Matrix.vecMulVec (a j) (b j)))=6) :
    ∃ A:(Fin 3→K)≃ₗ[K](Fin 3→K),∃ t c:{j // j≠j0}→K,
      Function.Injective t ∧ (∀ j,c j≠0) ∧
      (∀ j:{j // j≠j0},a j.val=c j•A (binaryQuadratic 1 (t j))) := by
  classical
  obtain ⟨q,hq,hb',ha3,hb3,h5⟩ := projected_three_four_rank_five a b j0 ha hb hcount haRank hbRank hspan
  let a' : {j // j≠j0}→Fin 3→K := fun j=>a j.val
  let b' : {j // j≠j0}→Fin 3→K := fun j=>q (b j.val)
  have hDistinct := distinct_dyads_of_first_MDS a' b' (fun j=>ha j.val) hb' ha3
  have h7 : 7≤Fintype.card {j // j≠j0} := by rw [card_without_node]; omega
  obtain ⟨A,B,hAB⟩ := mds_seven_dyad_Hankel a' b' (fun j=>ha j.val) hb'
    hDistinct ha3 hb3 h5 h7
  have he (j:{j // j≠j0}) := hAB (a' j) (b' j) (ha j.val) (hb' j) (Submodule.subset_span ⟨j,rfl⟩)
  obtain ⟨A',B',t,c,d,ht,hc,hd,hA',hB'⟩ := common_affine_conic_chart a' b' hDistinct A B he
  exact ⟨A',t,c,ht,hc,hA'⟩

theorem critical_three_four_dyads_all_conic (a:J→Fin 3→K) (b:J→Fin 4→K)
    (ha : ∀ j,a j≠0) (hb : ∀ j,b j≠0) (hcount:8≤Fintype.card J)
    (haRank:∀ H:Finset J,min 3 H.card≤Module.finrank K (selectedSpan (K:=K) a H))
    (hbRank:∀ H:Finset J,min 4 H.card≤Module.finrank K (selectedSpan (K:=K) b H))
    (hspan:Module.finrank K (Submodule.span K (Set.range fun j=>Matrix.vecMulVec (a j) (b j)))=6) :
    ∃ A:(Fin 3→K)≃ₗ[K](Fin 3→K),∀ j,conicEquation (A.symm (a j))=0 := by
  classical
  obtain ⟨j0,_,j1,_,hne⟩ := Finset.one_lt_card.mp (by simpa using (show 1<Fintype.card J by omega):1<(Finset.univ:Finset J).card)
  obtain ⟨A,t,c,ht,hc,hA⟩ := projected_bank_affine_conic a b j0 ha hb hcount haRank hbRank hspan
  obtain ⟨B,s,d,hs,hd,hB⟩ := projected_bank_affine_conic a b j1 ha hb hcount haRank hbRank hspan
  have hBzero (j:{j // j≠j1}) : conicEquation (B.symm (a j.val))=0 := by
    rw [hB j,map_smul,B.symm_apply_apply,conicEquation_smul,conicEquation_binary,mul_zero]
  let other : {j // j≠j0} := ⟨j1,hne.symm⟩
  let G : Finset {j // j≠j0} := Finset.univ.erase other
  have hG : 5≤G.card := by
    change 5≤(Finset.univ.erase other).card
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,card_without_node]
    omega
  obtain ⟨H,hHG,hH⟩ := Finset.exists_subset_card_eq hG
  let e := Finset.equivFinOfCardEq hH
  let f : Fin 5→{j // j≠j0} := fun i=>(e.symm i).val
  have hf : Function.Injective f := by
    intro i j he
    exact e.symm.injective (Subtype.ext he)
  have h1 (i:Fin 5) : (f i).val≠j1 := by
    intro he
    have heq : f i=other := Subtype.ext he
    have hi : f i∈G := hHG (e.symm i).property
    rw [heq] at hi
    exact (Finset.mem_erase.mp hi).1 rfl
  have hoverlap (i:Fin 5) : conicEquation (B.symm (A (binaryQuadratic 1 (t (f i)))))=0 := by
    have hzi := hBzero ⟨(f i).val,h1 i⟩
    change conicEquation (B.symm (a (f i).val))=0 at hzi
    rw [hA (f i),map_smul,conicEquation_smul] at hzi
    exact (mul_eq_zero.mp hzi).resolve_left (pow_ne_zero _ (hc _))
  have hAll := conic_gauge_overlap_five A B (t∘f) (ht.comp hf) hoverlap
  refine ⟨B,fun j=>?_⟩
  by_cases hj:j=j0
  · subst j
    exact hBzero ⟨j0,hne⟩
  · rw [hA ⟨j,hj⟩,map_smul,conicEquation_smul,hAll,mul_zero]

#print axioms projected_bank_affine_conic
#print axioms critical_three_four_dyads_all_conic
end M3Integration
