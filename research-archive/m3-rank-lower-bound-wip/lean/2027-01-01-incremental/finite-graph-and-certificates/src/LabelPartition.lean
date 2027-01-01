import SharedBase
import Mathlib.Data.List.Basic
import Mathlib.Data.Finset.Card
namespace M3Graph

theorem filter_toList_card {α:Type*} [DecidableEq α] (G:Finset α) (p:α→Bool):
    (G.toList.filter p).length=(G.filter (fun x=>p x=true)).card := by
  rw [←List.toFinset_card_of_nodup ((Finset.nodup_toList G).filter p),List.toFinset_filter]
  simp

/-- Finite partition into distinct literal-label fibres. No choice or
multiplicity computation is hidden in this identity. -/
theorem partition_keys_perm {α:Type*} [DecidableEq α] (keys L:List α)
    (hn:keys.Nodup) (hcover:∀x∈L,x∈keys) :
    (keys.flatMap (fun k=>L.filter (·==k))).Perm L := by
  induction keys generalizing L with
  | nil =>
    have he:L=[]:=by
      cases L with
      | nil => rfl
      | cons x xs =>
        have hh:=hcover x (by simp)
        simp at hh
    simp [he]
  | cons k ks ih =>
    have hn':=List.nodup_cons.mp hn
    let R:=L.filter (fun x=>!(x==k))
    have hr:∀x∈R,x∈ks := by
      intro x hx
      have hh:=List.mem_filter.mp hx
      rcases List.mem_cons.mp (hcover x hh.1) with he|hm
      · simp [he] at hh
      · exact hm
    have hi:=ih R hn'.2 hr
    have he:(ks.flatMap (fun j=>L.filter (·==j)))=
        ks.flatMap (fun j=>R.filter (·==j)) := by
      apply List.flatMap_congr
      intro j hj
      have hne:j≠k:=fun he=>hn'.1 (he ▸ hj)
      unfold R
      rw [List.filter_filter]
      apply List.filter_congr
      intro x hx
      by_cases h:x=j
      · simp [h,hne]
      · simp [h]
    rw [List.flatMap_cons,he]
    exact (hi.append_left (L.filter (·==k))).trans (List.filter_append_perm (·==k) L)

theorem filter_eq_replicate_length {α:Type*} [DecidableEq α] (L:List α) (k:α):
    L.filter (·==k)=List.replicate (L.filter (·==k)).length k := by
  rw [List.eq_replicate_iff]
  refine ⟨rfl,?_⟩
  intro x hx
  exact beq_iff_eq.mp (List.mem_filter.mp hx).2

def assigned (s:Counts) (l:Label):Bool :=
  has s 0 l || has s 1 l || has s 2 l
def singleLabel (s:Counts) (l:Label):Bool := assigned s l && !shared s l

def singletonKeyPairs (s:Counts):List (Nat×Nat) :=
  axes.flatMap fun a=>(vertices s a).map fun i=>(a,i)
def singletonKeys (s:Counts):List Label :=
  (singletonKeyPairs s).map (fun ai=>singleton ai.1 ai.2)

def singleCompletion (s:Counts) (g:Graph):List Label :=
  axes.flatMap fun a=>(vertices s a).flatMap fun i=>
    List.replicate (3-count (baseLabels s g) a i) (singleton a i)

theorem mem_singletonKeyPairs (s:Counts) (a i:Nat) :
    (a,i)∈singletonKeyPairs s ↔ a<3 ∧ i<s.size a := by
  unfold singletonKeyPairs
  constructor
  · intro h
    rcases List.mem_flatMap.mp h with ⟨b,hb,h'⟩
    rcases List.mem_map.mp h' with ⟨j,hj,he⟩
    have hab:b=a:=congrArg Prod.fst he
    have hij:j=i:=congrArg Prod.snd he
    subst b; subst j
    refine ⟨?_,List.mem_range.mp hj⟩
    simp [axes] at hb
    omega
  · rintro ⟨ha,hi⟩
    apply List.mem_flatMap.mpr
    refine ⟨a,?_,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩⟩
    simp [axes]
    omega

theorem singletonKeyPairs_nodup (s:Counts):(singletonKeyPairs s).Nodup := by
  unfold singletonKeyPairs
  apply List.nodup_flatMap.mpr
  refine ⟨fun a _=>List.nodup_range.map (fun x y h=>congrArg Prod.snd h),?_⟩
  have hn:axes.Nodup:=by decide
  apply hn.imp
  intro a b hab l hl hb
  rcases List.mem_map.mp hl with ⟨i,_,rfl⟩
  rcases List.mem_map.mp hb with ⟨j,_,he⟩
  exact hab (congrArg Prod.fst he).symm

theorem singleton_inj_on (s:Counts) (hs:∀ a<3,s.size a≤5)
    (ai bj:Nat×Nat) (h1:ai∈singletonKeyPairs s) (h2:bj∈singletonKeyPairs s)
    (he:singleton ai.1 ai.2=singleton bj.1 bj.2):ai=bj := by
  obtain ⟨a,i⟩:=ai
  obtain ⟨b,j⟩:=bj
  obtain ⟨ha,hi⟩:=(mem_singletonKeyPairs s a i).mp h1
  obtain ⟨hb,hj⟩:=(mem_singletonKeyPairs s b j).mp h2
  have hi5:i<5:=lt_of_lt_of_le hi (hs a ha)
  have hj5:j<5:=lt_of_lt_of_le hj (hs b hb)
  have ha':a=0∨a=1∨a=2:=by omega
  have hb':b=0∨b=1∨b=2:=by omega
  rcases ha' with rfl|rfl|rfl <;> rcases hb' with rfl|rfl|rfl <;>
    simp [singleton,absent] at he ⊢ <;> omega

theorem singletonKeys_nodup (s:Counts) (hs:∀a<3,s.size a≤5):(singletonKeys s).Nodup := by
  unfold singletonKeys
  apply (List.nodup_map_iff_inj_on (singletonKeyPairs_nodup s)).mpr
  intro x hx y hy he
  exact singleton_inj_on s hs x y hx hy he

namespace LiteralIncidence
variable {I:Type*} [Fintype I] [DecidableEq I] {s:Counts} {g:Graph}
variable (L:LiteralIncidence I s g)

noncomputable def actualSingleList : List Label :=
  ((Finset.univ.filter (fun x:I=>singleLabel s (L.label x)=true)).toList).map L.label

noncomputable def actualAssignedList : List Label :=
  ((Finset.univ.filter (fun x:I=>assigned s (L.label x)=true)).toList).map L.label

theorem single_actual_form (x:I) (h:singleLabel s (L.label x)=true):
    ∃a i,a<3∧i<s.size a∧L.label x=singleton a i := by
  by_cases ha:(L.label x).1<s.a <;>
  by_cases hb:(L.label x).2.1<s.b <;>
  by_cases hc:(L.label x).2.2<s.c
  all_goals simp [singleLabel,assigned,shared,has,labAt,Counts.size,ha,hb,hc] at h
  · have hb':(L.label x).2.1=absent:=(L.valid x 1 (by decide)).resolve_left hb
    have hc':(L.label x).2.2=absent:=(L.valid x 2 (by decide)).resolve_left hc
    exact ⟨0,(L.label x).1,by decide,ha,Prod.ext rfl (Prod.ext hb' hc')⟩
  · have ha':(L.label x).1=absent:=(L.valid x 0 (by decide)).resolve_left ha
    have hc':(L.label x).2.2=absent:=(L.valid x 2 (by decide)).resolve_left hc
    exact ⟨1,(L.label x).2.1,by decide,hb,Prod.ext ha' (Prod.ext rfl hc')⟩
  · have ha':(L.label x).1=absent:=(L.valid x 0 (by decide)).resolve_left ha
    have hb':(L.label x).2.1=absent:=(L.valid x 1 (by decide)).resolve_left hb
    exact ⟨2,(L.label x).2.2,by decide,hc,Prod.ext ha' (Prod.ext hb' rfl)⟩

theorem actualSingle_covered : ∀ l∈L.actualSingleList,l∈singletonKeys s := by
  intro l hl
  rcases List.mem_map.mp hl with ⟨x,hx,rfl⟩
  have hh:=(Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2
  obtain ⟨a,i,ha,hi,he⟩:=L.single_actual_form x hh
  apply List.mem_map.mpr
  exact ⟨(a,i),(mem_singletonKeyPairs s a i).mpr ⟨ha,hi⟩,he.symm⟩

/-- Number of shared labels in a station, exactly the station's shared
literal support count. -/
theorem baseCount_card (ha:s.a≤5) (hb:s.b≤5) (hc:s.c≤5) (a i:Nat):
    count (baseLabels s g) a i=((L.station a i).filter (fun x=>shared s (L.label x)=true)).card := by
  have hp:=(L.basePerm ha hb hc).filter (fun l=>labAt l a==i)
  unfold count
  rw [hp.length_eq]
  unfold actualSharedList
  rw [List.filter_map,List.length_map,filter_toList_card]
  congr 1
  ext x
  simp [station,Function.comp_def,beq_iff_eq,and_comm]

/-- Every literal station is filled by at most three shared labels. -/
theorem baseCount_le_three (L:LiteralIncidence I s g) (ha:s.a≤5) (hb:s.b≤5) (hc:s.c≤5)
    (a i:Nat) (ha':a<3) (hi:i<s.size a):count (baseLabels s g) a i≤3 := by
  rw [L.baseCount_card ha hb hc]
  exact (Finset.card_filter_le _ _).trans_eq (L.station3 a i ha' hi)

/-- A single label on a station is precisely a non-shared literal label
there; the absent sentinel is outside all three station banks. -/
theorem single_station_iff (hs:∀a<3,s.size a≤5) (a i:Nat) (ha:a<3) (hi:i<s.size a) (x:I):
    singleLabel s (L.label x)=true ∧ L.label x=singleton a i ↔
      x∈L.station a i ∧ shared s (L.label x)=false := by
  constructor
  · rintro ⟨h1,h2⟩
    refine ⟨(L.mem_station a i x).mpr ?_,?_⟩
    · have ha':a=0∨a=1∨a=2:=by omega
      rcases ha' with rfl|rfl|rfl <;> simp [h2,labAt,singleton]
    · have hh:assigned s (L.label x)=true ∧ shared s (L.label x)=false := by
        simpa [singleLabel] using h1
      exact hh.2
  · rintro ⟨hx,hns⟩
    have hx':= (L.mem_station a i x).mp hx
    have hassigned:assigned s (L.label x)=true:=by
      have hh:has s a (L.label x)=true := by
        unfold has
        rw [hx']
        exact decide_eq_true hi
      have ha':a=0∨a=1∨a=2:=by omega
      rcases ha' with rfl|rfl|rfl <;> simp [assigned,hh]
    have hsingle:singleLabel s (L.label x)=true:=by simp [singleLabel,hassigned,hns]
    obtain ⟨b,j,hb,hj,he⟩:=L.single_actual_form x hsingle
    have hi5:i<5:=hi.trans_le (hs a ha)
    have hla:labAt (singleton b j) a=i:=by rw [←he]; exact hx'
    have hab:a=b:=by
      by_contra hn
      have ha':a=0∨a=1∨a=2:=by omega
      have hb':b=0∨b=1∨b=2:=by omega
      rcases ha' with rfl|rfl|rfl <;> rcases hb' with rfl|rfl|rfl <;>
        simp [singleton,labAt,absent] at hla hn <;> omega
    subst b
    have hij:i=j:=by
      have ha':a=0∨a=1∨a=2:=by omega
      rcases ha' with rfl|rfl|rfl <;> simp [singleton,labAt] at hla <;> exact hla.symm
    exact ⟨hsingle,hij.symm ▸ he⟩

theorem singleCount_card (hs:∀a<3,s.size a≤5) (a i:Nat) (ha:a<3) (hi:i<s.size a):
    ((L.actualSingleList).filter (·==singleton a i)).length=
      ((L.station a i).filter (fun x=>shared s (L.label x)=false)).card := by
  unfold actualSingleList
  rw [List.filter_map,List.length_map,filter_toList_card]
  congr 1
  ext x
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply,beq_iff_eq]
  exact L.single_station_iff hs a i ha hi x

theorem singleCount_exact (hs:∀a<3,s.size a≤5) (a i:Nat) (ha:a<3) (hi:i<s.size a):
    ((L.actualSingleList).filter (·==singleton a i)).length=
      3-count (baseLabels s g) a i := by
  have hA:=hs 0 (by decide)
  have hB:=hs 1 (by decide)
  have hC:=hs 2 (by decide)
  rw [L.singleCount_card hs a i ha hi,L.baseCount_card hA hB hC]
  have hpart:=Finset.card_filter_add_card_filter_not (s:=L.station a i)
    (fun x=>shared s (L.label x)=true)
  have hG:(L.station a i).card=3:=L.station3 a i ha hi
  rw [hG] at hpart
  simp only [Bool.not_eq_true] at hpart
  omega

end LiteralIncidence
end M3Graph
