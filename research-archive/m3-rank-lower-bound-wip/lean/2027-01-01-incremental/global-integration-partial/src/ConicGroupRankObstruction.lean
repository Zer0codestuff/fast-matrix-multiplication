import ConicGroupProjectors

/-! A rank-saturated fifteen-slot conic group identity is impossible
when singleton inner images obey point4 and plane9 (one exceptional
count beyond literal point3/plane8 is allowed).
The at-most-four zero pairings are proved by Vandermonde, not by
root counting or numerical tests. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open Module
variable {K V J:Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V] [Fintype J]

theorem rank_sum_ge_of_identity (f:J→V→ₗ[K]V) (hsum:∑ i,f i=LinearMap.id) :
    Module.finrank K V≤∑ i,Module.finrank K (f i).range := by
  let F : V→ₗ[K](∀ i,(f i).range) := {
    toFun x i:=⟨f i x,⟨x,rfl⟩⟩
    map_add' a b:=by funext i;exact Subtype.ext ((f i).map_add a b)
    map_smul' c a:=by funext i;exact Subtype.ext ((f i).map_smul c a) }
  have hf:Function.Injective F := by
    intro a b hab
    have he:∀i,f i a=f i b:=fun i=>congrArg Subtype.val (congrFun hab i)
    have hh:(∑ i,f i a)=∑i,f i b:=Finset.sum_congr rfl (fun i _=>he i)
    simpa only [←LinearMap.sum_apply,hsum,LinearMap.id_apply] using hh
  have h:=LinearMap.finrank_le_finrank_of_injective hf
  rwa [Module.finrank_pi_fintype] at h

theorem conic_rank_sum_ge (u v:Fin n→Fin 5→K) (M:Fin n→MatThree K)
    (hsum:∑ i,conicGroupBlock u v M i=1) : 15≤∑ i,(M i).rank := by
  let G:=conicGroupBlock u v M
  let f:Fin n→(ConicSplitIndex→K)→ₗ[K](ConicSplitIndex→K):=fun i=>(G i).mulVecLin
  have hf:∑ i,f i=LinearMap.id := by
    apply LinearMap.ext
    intro x
    have hh:=congrArg (fun A:Matrix ConicSplitIndex ConicSplitIndex K=>A.mulVec x) hsum
    simpa [f,G,LinearMap.sum_apply,Matrix.sum_mulVec] using hh
  have h:=rank_sum_ge_of_identity f hf
  change Module.finrank K (ConicSplitIndex→K)≤∑ i,Module.finrank K (G i).mulVecLin.range at h
  simp only [Matrix.finrank_range_mulVecLin,Module.finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin] at h
  exact h.trans (Finset.sum_le_sum (fun i _=>conicGroupBlock_rank_le u v M i))

variable {n:Nat}

theorem five_powerVectors_span (t:Fin 5→K) (ht:Function.Injective t) :
    Submodule.span K (Set.range fun i=>powerVector5 (t i))=⊤ := by
  apply Submodule.eq_of_le_of_finrank_le le_top
  rw [finrank_span_eq_card (powerVector5_independent t ht),finrank_top,
      Module.finrank_fintype_fun_eq_card]

theorem at_most_four_zero_node_pairings (t:Fin n→K) (ht:Function.Injective t)
    (f:(Fin 5→K)→ₗ[K] K) (hnon:f≠0) :
    (Finset.univ.filter (fun j=>f (powerVector5 (t j))=0)).card≤4 := by
  classical
  let Z:=Finset.univ.filter (fun j=>f (powerVector5 (t j))=0)
  by_contra hn
  change ¬Z.card≤4 at hn
  obtain ⟨G,hG,hG5⟩:=Finset.exists_subset_card_eq (by omega:5≤Z.card)
  let e:Fin 5≃{j // j∈G}:=(Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,hG5])).symm
  let t':Fin 5→K:=fun j=>t (e j).val
  have ht':Function.Injective t':=ht.comp (Subtype.val_injective.comp e.injective)
  have hspan:Submodule.span K (Set.range fun j=>powerVector5 (t' j))≤f.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply LinearMap.mem_ker.mpr
    exact (Finset.mem_filter.mp (hG (e j).property)).2
  rw [five_powerVectors_span t' ht',top_le_iff] at hspan
  exact hnon (LinearMap.ker_eq_top.mp hspan)

theorem group_rank_exact_of_total (M:Fin n→MatThree K) (m:Fin n→Nat)
    (hm:∀ j,(M j).rank≤m j) (hSum:∑ j,m j=15) (hRank:15≤∑ j,(M j).rank):
    ∀ j,(M j).rank=m j := by
  classical
  intro i
  by_contra hn
  have hlt:(M i).rank<m i:=lt_of_le_of_ne (hm i) hn
  have hh:=Finset.sum_lt_sum (fun j _=>hm j) ⟨i,Finset.mem_univ _,hlt⟩
  omega

theorem conic_group_rank_saturation_impossible
    (t:Fin n→K) (ht:Function.Injective t) (hn:10≤n)
    (A:(Fin 5→K)≃ₗ[K](Fin 5→K))
    (M:Fin n→MatThree K) (m:Fin n→Nat)
    (hm:∀ j,0<m j ∧ (M j).rank≤m j) (hsum:∑ j,m j=15)
    (hId:∑ j,conicGroupBlock (fun j=>A (powerVector5 (t j))) (fun j=>powerVector5 (t j)) M j=1)
    (hPoint:∀ H:Submodule K (Fin 3→K),Module.finrank K H=1→
      (Finset.univ.filter (fun j=>m j=1 ∧ (M j).mulVecLin.range≤H)).card≤4)
    (hPlane:∀ H:Submodule K (Fin 3→K),Module.finrank K H=2→
      (Finset.univ.filter (fun j=>m j=1 ∧ (M j).mulVecLin.range≤H)).card≤9) : False := by
  classical
  let u:=fun j:Fin n=>A (powerVector5 (t j))
  let v:=fun j:Fin n=>powerVector5 (t j)
  have hv(j:Fin n):v j≠0 := by
    intro h
    have h0:=congrFun h 0
    simpa [v,powerVector5] using h0
  have hu(j:Fin n):u j≠0:=fun h=>hv j (A.injective (h.trans (map_zero A).symm))
  have hr:∑ j,(M j).rank≤15 := by rw [←hsum];exact Finset.sum_le_sum (fun j _=>(hm j).2)
  have hRank:=conic_rank_sum_ge u v M hId
  have hExact:=group_rank_exact_of_total M m (fun j=>(hm j).2) hsum hRank
  have hPos(j:Fin n):0<(M j).rank:=by rw [hExact];exact (hm j).1
  have hM(j:Fin n):M j≠0:=fun h=>by have hh:=hPos j;simp [h] at hh
  obtain ⟨hSelf,hOrth⟩:=conicGroupBlock_orthogonal u v M hu hv hId hr
  have hdiag(i:Fin n):dotProduct (v i) (u i)≠0 := by
    intro hz
    have h:=hSelf i
    rw [hz,zero_smul] at h
    exact hM i h.symm
  let good(i:Fin n):Finset (Fin n):=
    Finset.univ.filter (fun j=>j≠i ∧ dotProduct (v i) (u j)≠0)
  have hgood(i:Fin n):n-5≤(good i).card := by
    let f:(Fin 5→K)→ₗ[K]K:=(M3Conductor.dotLin (v i)).comp A.toLinearMap
    have hf:f≠0:=fun h=>hdiag i (by have he:=congrArg (fun g:(Fin 5→K)→ₗ[K]K=>g (v i)) h;simpa [f,u,v,M3Conductor.dotLin] using he)
    have hz:=at_most_four_zero_node_pairings t ht f hf
    let Z:=Finset.univ.filter (fun j=>f (powerVector5 (t j))=0)
    have he:good i=Finset.univ \ (insert i Z) := by
      ext j
      simp only [good,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_insert,not_or]
      rw [show j∈Z ↔ f (powerVector5 (t j))=0 by simp [Z]]
      rfl
    rw [he,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    have hi:=Finset.card_insert_le i Z
    change Z.card≤4 at hz
    omega
  have hker(i j:Fin n)(hj:j∈good i):(M j).mulVecLin.range≤(M i).mulVecLin.ker := by
    obtain ⟨hne,hsc⟩:=(Finset.mem_filter.mp hj).2
    have h:=hOrth i j (Ne.symm hne)
    have hzero:M i*M j=0:=(smul_eq_zero.mp h).resolve_left hsc
    rintro _ ⟨x,rfl⟩
    apply LinearMap.mem_ker.mpr
    change (M i).mulVec ((M j).mulVec x)=0
    rw [Matrix.mulVec_mulVec,hzero,Matrix.zero_mulVec]
  have hkerDim(i:Fin n):Module.finrank K (M i).mulVecLin.ker+(M i).rank=3 := by
    have h:=LinearMap.finrank_range_add_finrank_ker (M i).mulVecLin
    rw [Matrix.finrank_range_mulVecLin,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at h
    omega
  by_cases hlarge:∃ i,2≤(M i).rank
  · obtain ⟨i,hi⟩:=hlarge
    have hh:=hgood i
    have hnonempty:(good i).card>0:=by omega
    obtain ⟨j,hj⟩:=Finset.card_pos.mp hnonempty
    have hjrank:=Submodule.finrank_mono (hker i j hj)
    rw [Matrix.finrank_range_mulVecLin] at hjrank
    have hd:Module.finrank K (M i).mulVecLin.ker=1:=by have hh:=hkerDim i;have hp:=hPos j;omega
    have hsub:good i⊆Finset.univ.filter (fun j=>m j=1 ∧ (M j).mulVecLin.range≤(M i).mulVecLin.ker) := by
      intro j hj
      have hl:=hker i j hj
      have hdj:=Submodule.finrank_mono hl
      rw [Matrix.finrank_range_mulVecLin,hd,hExact] at hdj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by have hp:0<m j:=(hm j).1;omega,hl⟩
    have hp:=hPoint _ hd
    exact (by omega:¬(good i).card≤4) ((Finset.card_le_card hsub).trans hp)
  · have hOne(i:Fin n):m i=1 := by
      rw [←hExact]
      have hn':¬2≤(M i).rank:=fun h=>hlarge ⟨i,h⟩
      have hp:=hPos i
      omega
    have hn15:n=15 := by simpa [hOne] using hsum
    let i:Fin n:=⟨0,by omega⟩
    have hd:Module.finrank K (M i).mulVecLin.ker=2:=by have h:=hkerDim i;rw [hExact,hOne] at h;omega
    have hsub:good i⊆Finset.univ.filter (fun j=>m j=1 ∧ (M j).mulVecLin.range≤(M i).mulVecLin.ker) := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hOne j,hker i j hj⟩
    have hp:=hPlane _ hd
    have hh:=hgood i
    exact (by omega:¬(good i).card≤9) ((Finset.card_le_card hsub).trans hp)

set_option pp.fullNames true
#print axioms rank_sum_ge_of_identity
#print axioms conic_group_rank_saturation_impossible
end M3Integration
