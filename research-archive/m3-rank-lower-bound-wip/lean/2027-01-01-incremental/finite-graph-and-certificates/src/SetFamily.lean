import FamilyOrbit
namespace M3Graph

open Classical in
noncomputable def enumSet {X:Type*} (S:Finset X) (i:Nat) (d:X):X := S.toList[i]?.getD d

theorem enumSet_range {X:Type*} (S:Finset X) (d:X):
    (List.range S.card).map (fun i=>enumSet S i d)=S.toList:=by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    have hj0:j<(List.range S.card).length:=by simpa using hj
    simp only [List.getElem_map,List.getElem_range]
    unfold enumSet
    rw [List.getElem?_eq_getElem hj']
    rfl

theorem enumSet_mem {X:Type*} (S:Finset X) (d:X) (i:Nat) (hi:i<S.card):
    enumSet S i d∈S:=by
  have h:enumSet S i d∈(List.range S.card).map (fun i=>enumSet S i d):=List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  rw [enumSet_range] at h
  exact Finset.mem_toList.mp h

theorem enumSet_inj {X:Type*} (S:Finset X) (d:X) (i j:Nat)
    (hi:i<S.card) (hj:j<S.card) (he:enumSet S i d=enumSet S j d):i=j:=by
  have hi':i<S.toList.length:=by simpa using hi
  have hj':j<S.toList.length:=by simpa using hj
  unfold enumSet at he
  rw [List.getElem?_eq_getElem hi',List.getElem?_eq_getElem hj'] at he
  exact (Finset.nodup_toList S).eq_of_getElem_eq hi' hj' he

theorem enumSet_filter_count {X:Type*} [DecidableEq X] (S:Finset X) (d:X) (p:X→Bool):
    ((List.range S.card).filter (fun i=>p (enumSet S i d))).length=(S.filter (fun x=>p x=true)).card:=by
  have he: (S.toList.filter p).Perm (S.filter (fun x=>p x=true)).toList:=by
    apply (List.perm_ext_iff_of_nodup ((Finset.nodup_toList S).filter _) (Finset.nodup_toList _)).mpr
    intro x
    simp
  have hmap:((List.range S.card).map (fun i=>enumSet S i d)).filter p=
      ((List.range S.card).filter (fun i=>p (enumSet S i d))).map (fun i=>enumSet S i d):=by
    rw [List.filter_map]
    rfl
  have hlen:=congrArg List.length hmap
  rw [enumSet_range,List.length_map,he.length_eq,Finset.length_toList] at hlen
  exact hlen.symm

/-- Finite physical support sets before arbitrary numbering of stations. -/
structure SetFamilies (I:Type*) [Fintype I] [DecidableEq I] where
  banks:Nat→Finset (Finset I)
  size3:∀a<3,∀G∈banks a,G.card=3
  disjoint:∀a<3,∀G∈banks a,∀H∈banks a,G≠H→Disjoint G H
  oppositeOne:∀a b,a<3→b<3→a≠b→∀G∈banks a,∀H∈banks b,(G∩H).card≤1
  triangle:∀a b c,a<3→b<3→c<3→a≠b→a≠c→b≠c→∀G∈banks a,∀H∈banks b,∀J∈banks c,
    (G∩H).Nonempty→(G∩J).Nonempty→(H∩J).Nonempty→∃x,x∈G∧x∈H∧x∈J
  miss:∀a b,a<3→b<3→a≠b→∀G∈banks a,((banks b).filter (fun H=>Disjoint G H)).card≤2
  twoMissUnique:∀a b,a<3→b<3→a≠b→∀G∈banks a,∀G'∈banks a,∀H∈banks b,∀H'∈banks b,
    H≠H'→Disjoint G H→Disjoint G H'→Disjoint G' H→Disjoint G' H'→G=G'
  fullForce:∀a b c,a<3→b<3→c<3→a≠b→a≠c→b≠c→∀G∈banks a,∀H∈banks b,
    ((banks c).filter (fun J=>(G∩J).Nonempty∧(H∩J).Nonempty)).card=1→
    (((banks c).filter (fun J=>(G∩J).Nonempty)).card=3∨((banks c).filter (fun J=>(H∩J).Nonempty)).card=3)→(G∩H).Nonempty

namespace SetFamilies
variable {I:Type*} [Fintype I] [DecidableEq I]
noncomputable def counts (F:SetFamilies I):Counts := ⟨(F.banks 0).card,(F.banks 1).card,(F.banks 2).card⟩
noncomputable def supports (F:SetFamilies I) (a i:Nat):Finset I:=enumSet (F.banks a) i ∅

theorem count_eq (F:SetFamilies I) (a:Nat) (ha:a<3):F.counts.size a=(F.banks a).card:=by
  have h:a=0∨a=1∨a=2:=by omega
  rcases h with rfl|rfl|rfl <;> rfl

theorem supports_mem (F:SetFamilies I) (a i:Nat) (ha:a<3) (hi:i<F.counts.size a):F.supports a i∈F.banks a:=
  enumSet_mem _ _ _ ((F.count_eq a ha) ▸ hi)

theorem supports_inj (F:SetFamilies I) (a i j:Nat) (ha:a<3) (hi:i<F.counts.size a) (hj:j<F.counts.size a)
    (he:F.supports a i=F.supports a j):i=j:=
  enumSet_inj _ _ _ _ ((F.count_eq a ha) ▸ hi) ((F.count_eq a ha) ▸ hj) he

theorem filter_count (F:SetFamilies I) (a:Nat) (ha:a<3) (p:Finset I→Bool):
    ((vertices F.counts a).filter (fun i=>p (F.supports a i))).length=((F.banks a).filter (fun G=>p G=true)).card:=by
  unfold vertices supports
  rw [F.count_eq a ha]
  exact enumSet_filter_count _ _ _

private theorem hit_inter (F:SetFamilies I) (a i b j:Nat):
    supportHit F.supports a i b j=true↔(F.supports a i∩F.supports b j).Nonempty:=by simp [supportHit]
private theorem miss_inter (F:SetFamilies I) (a i b j:Nat):
    supportHit F.supports a i b j=false↔Disjoint (F.supports a i) (F.supports b j):=by
  simp [supportHit,Finset.not_nonempty_iff_eq_empty,Finset.disjoint_iff_inter_eq_empty]

noncomputable def numbered (F:SetFamilies I):StationFamilies I F.counts := by
  refine ⟨F.supports,?_,?_,?_,?_,?_,?_,?_⟩
  · intro a i ha hi
    exact F.size3 a ha _ (F.supports_mem a i ha hi)
  · intro a i j ha hi hj hn
    exact F.disjoint a ha _ (F.supports_mem a i ha hi) _ (F.supports_mem a j ha hj) (fun he=>hn (F.supports_inj a i j ha hi hj he))
  · intro a b i j ha hb hab hi hj
    exact F.oppositeOne a b ha hb hab _ (F.supports_mem a i ha hi) _ (F.supports_mem b j hb hj)
  · intro a b c i j k ha hb hc hab hac hbc hi hj hk hij hik hjk
    exact F.triangle a b c ha hb hc hab hac hbc _ (F.supports_mem a i ha hi) _ (F.supports_mem b j hb hj) _ (F.supports_mem c k hc hk)
      ((F.hit_inter a i b j).mp hij) ((F.hit_inter a i c k).mp hik) ((F.hit_inter b j c k).mp hjk)
  · intro a b i ha hb hab hi
    change ((vertices F.counts b).filter (fun j=>!(supportHit F.supports a i b j))).length≤2
    rw [show (fun j=>!(supportHit F.supports a i b j))=(fun j=>decide (Disjoint (F.supports a i) (F.supports b j))) by
      funext j; apply Bool.eq_iff_iff.mpr; simp [F.miss_inter]]
    rw [F.filter_count b hb (fun J=>decide (Disjoint (F.supports a i) J))]
    simpa using F.miss a b ha hb hab _ (F.supports_mem a i ha hi)
  · intro a b i i' j k ha hb hab hi hi' hj hk hjk h1 h2 h3 h4
    apply F.supports_inj a i i' ha hi hi'
    exact F.twoMissUnique a b ha hb hab _ (F.supports_mem a i ha hi) _ (F.supports_mem a i' ha hi')
      _ (F.supports_mem b j hb hj) _ (F.supports_mem b k hb hk) (fun he=>hjk (F.supports_inj b j k hb hj hk he))
      ((F.miss_inter a i b j).mp h1) ((F.miss_inter a i b k).mp h2) ((F.miss_inter a i' b j).mp h3) ((F.miss_inter a i' b k).mp h4)
  · intro a b c i j ha hb hc hab hac hbc hi hj hcommon hfull
    apply (F.hit_inter a i b j).mpr
    apply F.fullForce a b c ha hb hc hab hac hbc _ (F.supports_mem a i ha hi) _ (F.supports_mem b j hb hj)
    · change ((vertices F.counts c).filter (fun k=>supportHit F.supports a i c k && supportHit F.supports b j c k)).length=1 at hcommon
      change ((vertices F.counts c).filter (fun k=>decide ((F.supports a i∩F.supports c k).Nonempty) && decide ((F.supports b j∩F.supports c k).Nonempty))).length=1 at hcommon
      rw [F.filter_count c hc (fun J=>decide ((F.supports a i∩J).Nonempty) && decide ((F.supports b j∩J).Nonempty))] at hcommon
      simpa using hcommon
    · change ((vertices F.counts c).filter (fun k=>decide ((F.supports a i∩F.supports c k).Nonempty))).length=3 ∨
        ((vertices F.counts c).filter (fun k=>decide ((F.supports b j∩F.supports c k).Nonempty))).length=3 at hfull
      rw [F.filter_count c hc (fun J=>decide ((F.supports a i∩J).Nonempty)),F.filter_count c hc (fun J=>decide ((F.supports b j∩J).Nonempty))] at hfull
      simpa using hfull

end SetFamilies
end M3Graph
