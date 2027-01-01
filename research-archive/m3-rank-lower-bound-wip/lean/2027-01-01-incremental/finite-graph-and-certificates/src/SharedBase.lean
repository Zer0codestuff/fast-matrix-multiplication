import SharedLabels
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Sort
namespace M3Graph

def baseLabels (s:Counts) (g:Graph):List Label :=
  g.triangleList s ++ g.pairLabels s (g.triangleList s)

theorem pairs_nodup (L R:List Nat) (hL:L.Nodup) (hR:R.Nodup):
    (pairs L R).Nodup := by
  unfold pairs
  apply List.nodup_flatMap.mpr
  refine ⟨fun i _=>hR.map (fun a b h=>congrArg Prod.snd h),?_⟩
  apply hL.imp
  intro i j hne l hl hj
  rcases List.mem_map.mp hl with ⟨u,_,rfl⟩
  rcases List.mem_map.mp hj with ⟨v,_,he⟩
  exact hne (congrArg Prod.fst he).symm

theorem triples_nodup (s:Counts):(triples s).Nodup := by
  unfold triples
  apply List.nodup_flatMap.mpr
  constructor
  · intro a ha
    apply List.nodup_flatMap.mpr
    refine ⟨fun b _=>List.nodup_range.map (fun x y h=>congrArg (fun l:Label=>l.2.2) h),?_⟩
    apply (List.nodup_range (n:=s.size 1)).imp
    intro b c hne l hl hc
    rcases List.mem_map.mp hl with ⟨u,_,rfl⟩
    rcases List.mem_map.mp hc with ⟨v,_,he⟩
    exact hne (congrArg (fun l:Label=>l.2.1) he).symm
  · apply (List.nodup_range (n:=s.size 0)).imp
    intro a b hne l hl hb
    rcases List.mem_flatMap.mp hl with ⟨c,_,hc⟩
    rcases List.mem_map.mp hc with ⟨u,_,rfl⟩
    rcases List.mem_flatMap.mp hb with ⟨d,_,hd⟩
    rcases List.mem_map.mp hd with ⟨v,_,he⟩
    exact hne (congrArg Prod.fst he).symm

theorem triangle_nodup (s:Counts) (g:Graph):(g.triangleList s).Nodup :=
  (triples_nodup s).filter _

theorem pairAB_form (s:Counts) (g:Graph) (l:Label) (h:l∈pairAB s g):
    l.1<s.a ∧ l.2.1<s.b ∧ l.2.2=absent := by
  rcases List.mem_map.mp h with ⟨ij,hij,rfl⟩
  have hh:=(mem_pairs_iff (vertices s 0) (vertices s 1) ij.1 ij.2).mp (List.mem_filter.mp hij).1
  exact ⟨List.mem_range.mp hh.1,List.mem_range.mp hh.2,rfl⟩
theorem pairBC_form (s:Counts) (g:Graph) (l:Label) (h:l∈pairBC s g):
    l.1=absent ∧ l.2.1<s.b ∧ l.2.2<s.c := by
  rcases List.mem_map.mp h with ⟨ij,hij,rfl⟩
  have hh:=(mem_pairs_iff (vertices s 1) (vertices s 2) ij.1 ij.2).mp (List.mem_filter.mp hij).1
  exact ⟨rfl,List.mem_range.mp hh.1,List.mem_range.mp hh.2⟩
theorem pairCA_form (s:Counts) (g:Graph) (l:Label) (h:l∈pairCA s g):
    l.1<s.a ∧ l.2.1=absent ∧ l.2.2<s.c := by
  rcases List.mem_map.mp h with ⟨ij,hij,rfl⟩
  have hh:=(mem_pairs_iff (vertices s 2) (vertices s 0) ij.1 ij.2).mp (List.mem_filter.mp hij).1
  exact ⟨List.mem_range.mp hh.2,rfl,List.mem_range.mp hh.1⟩

theorem pairAB_nodup (s:Counts) (g:Graph):(pairAB s g).Nodup := by
  unfold pairAB
  apply ((pairs_nodup _ _ List.nodup_range List.nodup_range).filter _).map
  intro x y he
  exact Prod.ext (congrArg (fun l:Label=>l.1) he) (congrArg (fun l:Label=>l.2.1) he)
theorem pairBC_nodup (s:Counts) (g:Graph):(pairBC s g).Nodup := by
  unfold pairBC
  apply ((pairs_nodup _ _ List.nodup_range List.nodup_range).filter _).map
  intro x y he
  exact Prod.ext (congrArg (fun l:Label=>l.2.1) he) (congrArg (fun l:Label=>l.2.2) he)
theorem pairCA_nodup (s:Counts) (g:Graph):(pairCA s g).Nodup := by
  unfold pairCA
  apply ((pairs_nodup _ _ List.nodup_range List.nodup_range).filter _).map
  intro x y he
  exact Prod.ext (congrArg (fun l:Label=>l.2.2) he) (congrArg (fun l:Label=>l.1) he)

theorem baseLabels_nodup (s:Counts) (g:Graph) (ha:s.a≤5) (hb:s.b≤5) (hc:s.c≤5):
    (baseLabels s g).Nodup := by
  unfold baseLabels
  rw [pairLabels_split]
  apply (triangle_nodup s g).append
  · have hABBC:(pairAB s g++pairBC s g).Nodup := by
      apply (pairAB_nodup s g).append (pairBC_nodup s g)
      intro l hl hl'
      have h1:=(pairAB_form s g l hl).1
      have h2:=(pairBC_form s g l hl').1
      simp [absent] at h2
      omega
    apply hABBC.append (pairCA_nodup s g)
    intro l hl hl'
    rcases List.mem_append.mp hl with h|h
    · have h1:=(pairAB_form s g l h).2.2
      have h2:=(pairCA_form s g l hl').2.2
      simp [absent] at h1
      omega
    · have h1:=(pairBC_form s g l h).1
      have h2:=(pairCA_form s g l hl').1
      simp [absent] at h1
      omega
  · intro l hl hl'
    have htri:=((mem_triangle_iff s g l).mp hl).1
    rcases List.mem_append.mp hl' with hp|hp
    · rcases List.mem_append.mp hp with hp|hp
      · have h1:=(pairAB_form s g l hp).2.2
        simp [absent] at h1
        omega
      · have h1:=(pairBC_form s g l hp).1
        simp [absent] at h1
        omega
    · have h1:=(pairCA_form s g l hp).2.1
      simp [absent] at h1
      omega

namespace LiteralIncidence
variable {I:Type*} [Fintype I] [DecidableEq I] {s:Counts} {g:Graph}
variable (L:LiteralIncidence I s g)

theorem base_actual (l:Label) (hl:l∈baseLabels s g) (ha:s.a≤5) (hb:s.b≤5) (hc:s.c≤5):
    ∃x,L.label x=l ∧ shared s l=true := by
  unfold baseLabels at hl
  rw [pairLabels_split] at hl
  rcases List.mem_append.mp hl with ht|hp
  · obtain ⟨x,hx⟩:=L.triangle_actual l ht
    have hh:=((mem_triangle_iff s g l).mp ht).1
    refine ⟨x,hx,?_⟩
    simp [shared,has,labAt,Counts.size,hh.1,hh.2.1,hh.2.2]
  · rcases List.mem_append.mp hp with hp|hp
    · rcases List.mem_append.mp hp with hp|hp
      · have hf:=pairAB_form s g l hp
        have he:l=(l.1,l.2.1,absent):=Prod.ext rfl (Prod.ext rfl hf.2.2)
        rw [he] at hp
        obtain ⟨x,hx⟩:=L.pairAB_actual hc _ _ hp
        exact ⟨x,hx.trans he.symm,by simp [shared,has,labAt,Counts.size,hf.1,hf.2.1]⟩
      · have hf:=pairBC_form s g l hp
        have he:l=(absent,l.2.1,l.2.2):=Prod.ext hf.1 (Prod.ext rfl rfl)
        rw [he] at hp
        obtain ⟨x,hx⟩:=L.pairBC_actual ha _ _ hp
        exact ⟨x,hx.trans he.symm,by simp [shared,has,labAt,Counts.size,hf.2.1,hf.2.2]⟩
    · have hf:=pairCA_form s g l hp
      have he:l=(l.1,absent,l.2.2):=Prod.ext rfl (Prod.ext hf.2.1 rfl)
      rw [he] at hp
      obtain ⟨x,hx⟩:=L.pairCA_actual hb _ _ hp
      exact ⟨x,hx.trans he.symm,by simp [shared,has,labAt,Counts.size,hf.1,hf.2.2]⟩

private theorem actual_pairAB_mem (x:I) (ha:(L.label x).1<s.a)
    (hb:(L.label x).2.1<s.b) (hc:¬(L.label x).2.2<s.c):
    L.label x∈pairAB s g := by
  have hz:(L.label x).2.2=absent := (L.valid x 2 (by decide)).resolve_left hc
  have he:L.label x=((L.label x).1,(L.label x).2.1,absent):=Prod.ext rfl (Prod.ext rfl hz)
  rw [he,mem_pairAB_iff]
  refine ⟨ha,hb,(L.edge 0 1 _ _ (by decide) (by decide) (by decide) ha hb).mpr ⟨x,rfl,rfl⟩,?_⟩
  apply L.no_triangle_same_pair 0 1 _ _ (by decide) (by decide) (by decide) ha hb x rfl rfl
  exact fun h=>hc h.2.2

private theorem actual_pairBC_mem (x:I) (ha:¬(L.label x).1<s.a)
    (hb:(L.label x).2.1<s.b) (hc:(L.label x).2.2<s.c):
    L.label x∈pairBC s g := by
  have hz:(L.label x).1=absent := (L.valid x 0 (by decide)).resolve_left ha
  have he:L.label x=(absent,(L.label x).2.1,(L.label x).2.2):=Prod.ext hz (Prod.ext rfl rfl)
  rw [he,mem_pairBC_iff]
  refine ⟨hb,hc,(L.edge 1 2 _ _ (by decide) (by decide) (by decide) hb hc).mpr ⟨x,rfl,rfl⟩,?_⟩
  apply L.no_triangle_same_pair 1 2 _ _ (by decide) (by decide) (by decide) hb hc x rfl rfl
  exact fun h=>ha h.1

private theorem actual_pairCA_mem (x:I) (ha:(L.label x).1<s.a)
    (hb:¬(L.label x).2.1<s.b) (hc:(L.label x).2.2<s.c):
    L.label x∈pairCA s g := by
  have hz:(L.label x).2.1=absent := (L.valid x 1 (by decide)).resolve_left hb
  have he:L.label x=((L.label x).1,absent,(L.label x).2.2):=Prod.ext rfl (Prod.ext hz rfl)
  rw [he,mem_pairCA_iff]
  refine ⟨hc,ha,(L.edge 2 0 _ _ (by decide) (by decide) (by decide) hc ha).mpr ⟨x,rfl,rfl⟩,?_⟩
  apply L.no_triangle_same_pair 2 0 _ _ (by decide) (by decide) (by decide) hc ha x rfl rfl
  exact fun h=>hb h.2.1

theorem actual_base (x:I) (hx:shared s (L.label x)=true):
    L.label x∈baseLabels s g := by
  unfold baseLabels
  rw [pairLabels_split]
  by_cases ha:(L.label x).1<s.a <;>
  by_cases hb:(L.label x).2.1<s.b <;>
  by_cases hc:(L.label x).2.2<s.c
  · exact List.mem_append.mpr (Or.inl (L.actual_triangle x ha hb hc))
  · exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl (List.mem_append.mpr
      (Or.inl (L.actual_pairAB_mem x ha hb hc))))))
  · exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (L.actual_pairCA_mem x ha hb hc))))
  · simp [shared,has,labAt,Counts.size,ha,hb,hc] at hx
  · exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl (List.mem_append.mpr
      (Or.inr (L.actual_pairBC_mem x ha hb hc))))))
  · simp [shared,has,labAt,Counts.size,ha,hb,hc] at hx
  · simp [shared,has,labAt,Counts.size,ha,hb,hc] at hx
  · simp [shared,has,labAt,Counts.size,ha,hb,hc] at hx

noncomputable def actualSharedList : List Label :=
  ((Finset.univ.filter (fun x:I=>shared s (L.label x)=true)).toList).map L.label

theorem actualShared_nodup : L.actualSharedList.Nodup := by
  unfold actualSharedList
  apply (List.nodup_map_iff_inj_on (Finset.nodup_toList _)).mpr
  intro x hx y hy he
  have hxs:=(Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2
  exact L.shared_injective x y hxs he

theorem basePerm (ha:s.a≤5) (hb:s.b≤5) (hc:s.c≤5):
    (baseLabels s g).Perm L.actualSharedList := by
  apply (List.perm_ext_iff_of_nodup (baseLabels_nodup s g ha hb hc) L.actualShared_nodup).mpr
  intro l
  constructor
  · intro hl
    obtain ⟨x,hx,hs⟩:=L.base_actual l hl ha hb hc
    unfold actualSharedList
    exact List.mem_map.mpr ⟨x,Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [hx] using hs⟩),hx⟩
  · intro hl
    rcases List.mem_map.mp hl with ⟨x,hx,rfl⟩
    exact L.actual_base x (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2

end LiteralIncidence
end M3Graph
