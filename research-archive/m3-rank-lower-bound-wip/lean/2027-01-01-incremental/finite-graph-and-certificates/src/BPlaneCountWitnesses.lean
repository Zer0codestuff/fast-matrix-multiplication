import PlaneCountsBase
import FamilyOrbit
import Mathlib.Data.Finset.Union

/- SOURCE TwoMissLiteralWitness.lean -/
namespace M3Graph
namespace LiteralIncidence
variable {I:Type*} [Fintype I] [DecidableEq I] {s:Counts} {g:Graph}
variable (L:LiteralIncidence I s g)

theorem actualAny_exists (p:Label→Bool) (h:L.actualAny p=true):∃x:I,p (L.label x)=true:=by
  obtain ⟨x,hx⟩:=of_decide_eq_true h
  exact ⟨x,(Finset.mem_filter.mp hx).2.2⟩

theorem actualCount_station (a:Nat) (ha:a<3) (j:Nat) (hj:j<s.size a):
    L.actualCount (fun l=>labAt l a==j)=3:=by
  unfold actualCount actualFilter
  have he:Finset.univ.filter (fun x:I=>assigned s (L.label x)=true∧(labAt (L.label x) a==j)=true)=L.station a j:=by
    ext x;rw [L.mem_station]
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,beq_iff_eq]
    constructor
    · exact And.right
    · intro he
      refine ⟨?_,he⟩
      have hh:has s a (L.label x)=true:=decide_eq_true (he.symm ▸ hj)
      have ha':a=0∨a=1∨a=2:=by omega
      rcases ha' with rfl|rfl|rfl <;> simp [assigned,hh]
  rw [he]
  exact L.station3 a j ha hj

theorem no_station_mem_of_not_has(x:I) (a:Nat) (i:Nat) (hi:i<s.size a)
    (hn:has s a (L.label x)=false):labAt (L.label x) a≠i:=by
  intro he
  have hh:has s a (L.label x)=true:=decide_eq_true (he.symm ▸ hi)
  simp [hh] at hn

end LiteralIncidence

/-- Concrete labels for the strict two-miss filter. These are literal tape
labels, not abstract singleton slots, with all required distinctness. -/
structure TwoMissWitness {I:Type*} [Fintype I] [DecidableEq I] {s:Counts}
    (F:StationFamilies I s) (a b c:Nat) (j:Fin (s.size c)) where
  ai:Fin (s.size a)
  b₁:Fin (s.size b)
  b₂:Fin (s.size b)
  c':Fin (s.size c)
  hb:b₁≠b₂
  hc:c'≠j
  missed₁: keyEdges s F.graph b b₁ c j=false
  missed₂: keyEdges s F.graph b b₂ c j=false
  hit₁:keyEdges s F.graph b b₁ c c'=true
  hit₂:keyEdges s F.graph b b₂ c c'=true
  x:I
  y:I
  z:I
  hxy:x≠y
  hxz:x≠z
  hyz:y≠z
  hx:x∈F.supports c j
  hy:y∈F.supports c j
  hz:z∈F.supports c j
  hzA:z∈F.supports a ai
  uncovered_x:∀i<s.size a,x∉F.supports a i
  uncovered_y:∀i<s.size a,y∉F.supports a i
  gA:I
  gC:I
  hA:I
  hC:I
  hgAC:gA≠gC
  hhAC:hA≠hC
  hgAB:gA∈F.supports b b₁
  hgCB:gC∈F.supports b b₁
  hhAB:hA∈F.supports b b₂
  hhCB:hC∈F.supports b b₂
  hgA:gA∈F.supports a ai
  hhA:hA∈F.supports a ai
  hgC:gC∈F.supports c c'
  hhC:hC∈F.supports c c'

/-- A list of length two gives two distinct station indices if the list has
no repetitions. -/
theorem list_two_entries {X:Type*} (L:List X) (hL:L.length=2) (hn:L.Nodup):
    ∃x y,x≠y∧L=[x,y]:=by
  cases L with
  | nil=>simp at hL
  | cons x L=>
    cases L with
    | nil=>simp at hL
    | cons y L=>
      cases L with
      | nil=>exact ⟨x,y,(fun he=>(List.nodup_cons.mp hn).1 (by simp [he])),rfl⟩
      | cons z L=>simp at hL

namespace StationFamilies
variable {I:Type*} [Fintype I] [DecidableEq I] {s:Counts}
variable (F:StationFamilies I s)
@[simp] theorem literal_label_exact (hs:∀a<3,s.size a≤5) (x:I):
    (F.literal hs).label x=F.label x:=rfl

theorem ownZ_unique (hs:∀a<3,s.size a≤5) (a c:Nat) (j:Fin (s.size c)) (ha:a<3) (hc:c<3)
    (hz:(F.literal hs).actualCount (ownZPred s a c j)=1):
    ∃z:I,z∈F.supports c j ∧ has s a (F.label z)=true ∧
      ∀x∈F.supports c j,x≠z→has s a (F.label x)=false:=by
  classical
  let L:=F.literal hs
  have he: (L.actualFilter (ownZPred s a c j)).card=1:=hz
  obtain ⟨z,hz⟩:=Finset.card_eq_one.mp he
  have hm:z∈L.actualFilter (ownZPred s a c j):=by simp [hz]
  have hh:labAt (F.label z) c=j.val ∧ has s a (F.label z)=true:=by
    simpa [L,ownZPred] using (Finset.mem_filter.mp hm).2.2
  refine ⟨z,(F.label_mem hs c j z hc j.isLt).mp hh.1,hh.2,?_⟩
  intro x hx hn
  by_contra ht
  have ht':has s a (F.label x)=true:=by simpa using ht
  have hx':labAt (F.label x) c=j.val:=(F.label_mem hs c j x hc j.isLt).mpr hx
  have hC:has s c (F.label x)=true:=decide_eq_true (hx'.symm ▸ j.isLt)
  have hassigned:assigned s (F.label x)=true:=by
    have hcc:c=0∨c=1∨c=2:=by omega
    rcases hcc with rfl|rfl|rfl <;> simp [assigned,hC]
  have hmx:x∈L.actualFilter (ownZPred s a c j):=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hassigned,by simp [L,ownZPred,hx',ht']⟩
  rw [hz] at hmx
  exact hn (Finset.mem_singleton.mp hmx)

/-- Once a C triple has exactly one A-covered label, the other two are
literal, distinct, and outside every actual A station. -/
theorem ownZ_triple (hs:∀a<3,s.size a≤5) (a c:Nat) (j:Fin (s.size c)) (ha:a<3) (hc:c<3)
    (hz:(F.literal hs).actualCount (ownZPred s a c j)=1):
    ∃x y z:I,x≠y∧x≠z∧y≠z∧x∈F.supports c j∧y∈F.supports c j∧z∈F.supports c j∧
      has s a (F.label z)=true ∧ (∀i<s.size a,x∉F.supports a i)∧(∀i<s.size a,y∉F.supports a i):=by
  classical
  obtain ⟨z,hzC,hzA,hno⟩:=F.ownZ_unique hs a c j ha hc hz
  have h2:((F.supports c j).erase z).card=2:=by
    rw [Finset.card_erase_of_mem hzC,F.size3 c j hc j.isLt]
  obtain ⟨x,y,hxy,he⟩:=Finset.card_eq_two.mp h2
  obtain ⟨hxz,hxC⟩:=Finset.mem_erase.mp (show x∈(F.supports c j).erase z by simp [he])
  obtain ⟨hyz,hyC⟩:=Finset.mem_erase.mp (show y∈(F.supports c j).erase z by simp [he])
  refine ⟨x,y,z,hxy,hxz,hyz,hxC,hyC,hzC,hzA,?_,?_⟩
  · intro i hi hx
    exact (F.literal hs).no_station_mem_of_not_has x a i hi (hno x hxC hxz) ((F.label_mem hs a i x ha hi).mpr hx)
  · intro i hi hy
    exact (F.literal hs).no_station_mem_of_not_has y a i hi (hno y hyC hyz) ((F.label_mem hs a i y ha hi).mpr hy)

end StationFamilies
end M3Graph

/- SOURCE TwoMissExtraction.lean -/
namespace M3Graph
namespace StationFamilies
variable {I:Type*} [Fintype I] [DecidableEq I] {s:Counts}
variable (F:StationFamilies I s)

theorem twoMiss_witness_exists (hs:∀a<3,s.size a≤5) (a c:Nat) (ha:a<3) (hc:c<3) (hac:a≠c)
    (j:Fin (s.size c)) (h:physicalTwoMiss (F.literal hs) a c j=true):
    Nonempty (TwoMissWitness F a (3-a-c) c j):=by
  classical
  let L:=F.literal hs
  let b:=3-a-c
  have hb:b<3:=by dsimp [b];omega
  have hbc:b≠c:=by dsimp [b];omega
  have hab:a≠b:=by dsimp [b];omega
  unfold physicalTwoMiss at h
  dsimp only at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  have hm:Signal.bmissCount Ops.bool s (keyEdges s F.graph) a c j 2=true:=h.2.2.1
  have hz:L.actualCount (ownZPred s a c j)=1:=h.2.2.2.1
  obtain ⟨ai,hAi,hA⟩:=List.any_eq_true.mp h.2.2.2.2
  have hai:ai<s.size a:=List.mem_range.mp hAi
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hA
  have hZai:L.actualAny (fun l=>labAt l a==ai && ownZPred s a c j l)=true:=hA.1
  let M:List Nat:=(vertices s b).filter (fun h=>!(keyEdges s F.graph b h c j))
  have hM:M.length=2:=by
    unfold Signal.bmissCount at hm
    rw [Ops.exactly_bool] at hm
    exact of_decide_eq_true hm
  have hMn:M.Nodup:=List.nodup_range.filter _
  obtain ⟨u,v,huv,hMpair⟩:=list_two_entries M hM hMn
  have hu:u∈M:=by simp [hMpair]
  have hv:v∈M:=by simp [hMpair]
  have huvalid:u<s.size b:=List.mem_range.mp (List.mem_filter.mp hu).1
  have hvvalid:v<s.size b:=List.mem_range.mp (List.mem_filter.mp hv).1
  have hmu:keyEdges s F.graph b u c j=false:=by simpa using (List.mem_filter.mp hu).2
  have hmv:keyEdges s F.graph b v c j=false:=by simpa using (List.mem_filter.mp hv).2
  let two:=fun l=>labAt l a==ai && planeBPred s F.graph a c j l
  let N:List Nat:=(vertices s b).filter fun h=>L.actualAny (fun l=>labAt l b==h && two l)
  have hN:N.length=2:=hA.2.2.1
  have hNn:N.Nodup:=List.nodup_range.filter _
  have hsub:N.toFinset⊆M.toFinset:=by
    intro i hi
    have hiN:i∈N:=List.mem_toFinset.mp hi
    obtain ⟨hival,hian⟩:=List.mem_filter.mp hiN
    have hival':i<s.size b:=List.mem_range.mp hival
    obtain ⟨x,hx⟩:=L.actualAny_exists _ hian
    change (labAt (F.label x) b==i && (labAt (F.label x) a==ai && planeBPred s F.graph a c j (F.label x)))=true at hx
    simp only [Bool.and_eq_true,beq_iff_eq] at hx
    have hmiss:bmissPred s F.graph a c j (F.label x)=true:=by
      have hh:=hx.2.2
      simp only [planeBPred,Bool.and_eq_true] at hh
      exact hh.2
    have hhas:has s b (F.label x)=true:=decide_eq_true (hx.1.symm ▸ hival')
    have he:keyEdges s F.graph b i c j=false:=by simpa [bmissPred,←show b=3-a-c from rfl,hhas,hx.1] using hmiss
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hival,by simp [he]⟩)
  have hNM:N.toFinset=M.toFinset:=by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [List.toFinset_card_of_nodup hMn,List.toFinset_card_of_nodup hNn,hM,hN]
  have hNu:u∈N:=List.mem_toFinset.mp (hNM.symm ▸ List.mem_toFinset.mpr hu)
  have hNv:v∈N:=List.mem_toFinset.mp (hNM.symm ▸ List.mem_toFinset.mpr hv)
  obtain ⟨gA,hgA⟩:=L.actualAny_exists _ (List.mem_filter.mp hNu).2
  obtain ⟨hA',hhA⟩:=L.actualAny_exists _ (List.mem_filter.mp hNv).2
  change (labAt (F.label gA) b==u && (labAt (F.label gA) a==ai && planeBPred s F.graph a c j (F.label gA)))=true at hgA
  change (labAt (F.label hA') b==v && (labAt (F.label hA') a==ai && planeBPred s F.graph a c j (F.label hA')))=true at hhA
  simp only [Bool.and_eq_true,beq_iff_eq] at hgA hhA
  obtain ⟨c',hc',hC'⟩:=List.any_eq_true.mp hA.2.2.2
  have hc'valid:c'<s.size c:=List.mem_range.mp (List.mem_filter.mp hc').1
  have hc'ne:c'≠j.val:=by simpa using (List.mem_filter.mp hc').2
  have hCu:=List.all_eq_true.mp hC' u (List.mem_range.mpr huvalid)
  have hCv:=List.all_eq_true.mp hC' v (List.mem_range.mpr hvvalid)
  change (keyEdges s F.graph b u c j || L.actualAny (fun l=>(labAt l b==u && labAt l a != ai && labAt l c==c') && planeBPred s F.graph a c j l))=true at hCu
  change (keyEdges s F.graph b v c j || L.actualAny (fun l=>(labAt l b==v && labAt l a != ai && labAt l c==c') && planeBPred s F.graph a c j l))=true at hCv
  rw [hmu,Bool.false_or] at hCu
  rw [hmv,Bool.false_or] at hCv
  obtain ⟨gC,hgC⟩:=L.actualAny_exists _ hCu
  obtain ⟨hC'',hhC⟩:=L.actualAny_exists _ hCv
  simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at hgC hhC
  obtain ⟨x,y,z,hxy,hxz,hyz,hx,hy,hzC,hzA,hxNo,hyNo⟩:=F.ownZ_triple hs a c j ha hc hz
  obtain ⟨z',hz'⟩:=L.actualAny_exists _ hZai
  have hz'2:labAt (F.label z') a=ai∧labAt (F.label z') c=j.val:=by
    simp only [ownZPred,Bool.and_eq_true,beq_iff_eq] at hz'
    exact ⟨hz'.1,hz'.2.1⟩
  have hz'C:z'∈F.supports c j:=(F.label_mem hs c j z' hc j.isLt).mp hz'2.2
  have hz'A:z'∈F.supports a ai:=(F.label_mem hs a ai z' ha hai).mp hz'2.1
  have hez:z'=z:=by
    by_contra hn
    have hzx:z'≠x:=fun he=>hxNo ai hai (he ▸ hz'A)
    have hzy:z'≠y:=fun he=>hyNo ai hai (he ▸ hz'A)
    have hsub:({z',x,y,z}:Finset I)⊆F.supports c j:=by
      intro w hw;rcases Finset.mem_insert.mp hw with rfl|hw
      · exact hz'C
      · rcases Finset.mem_insert.mp hw with rfl|hw
        · exact hx
        · rcases Finset.mem_insert.mp hw with rfl|hw
          · exact hy
          · simpa using (Finset.mem_singleton.mp hw).symm ▸ hzC
    have hmass:=Finset.card_le_card hsub
    simp [hzx,hzy,hn,hxy,hxz,hyz,F.size3 c j hc j.isLt] at hmass
  let i:Fin (s.size a):=⟨ai,hai⟩
  let b1:Fin (s.size b):=⟨u,huvalid⟩
  let b2:Fin (s.size b):=⟨v,hvvalid⟩
  let cj:Fin (s.size c):=⟨c',hc'valid⟩
  have hit1:keyEdges s F.graph b u c c'=true:=by
    unfold keyEdges
    rw [keyEdge_eq s F.graph F.graph_bounded b u c c' hb hc huvalid hc'valid,F.graph_edge b c u c' hb hc hbc huvalid hc'valid]
    apply (supportHit_iff _ _ _ _ _).mpr
    exact ⟨gC,(F.label_mem hs b u gC hb huvalid).mp hgC.1.1.1,(F.label_mem hs c c' gC hc hc'valid).mp hgC.1.2⟩
  have hit2:keyEdges s F.graph b v c c'=true:=by
    unfold keyEdges
    rw [keyEdge_eq s F.graph F.graph_bounded b v c c' hb hc hvvalid hc'valid,F.graph_edge b c v c' hb hc hbc hvvalid hc'valid]
    apply (supportHit_iff _ _ _ _ _).mpr
    exact ⟨hC'',(F.label_mem hs b v hC'' hb hvvalid).mp hhC.1.1.1,(F.label_mem hs c c' hC'' hc hc'valid).mp hhC.1.2⟩
  exact ⟨⟨i,b1,b2,cj,(fun he=>huv (congrArg Fin.val he)),(fun he=>hc'ne (congrArg Fin.val he)),hmu,hmv,hit1,hit2,
    x,y,z,hxy,hxz,hyz,hx,hy,hzC,hez ▸ hz'A,hxNo,hyNo,gA,gC,hA',hC'',
    (fun he=>hgC.1.1.2 (he ▸ hgA.2.1)),(fun he=>hhC.1.1.2 (he ▸ hhA.2.1)),
    (F.label_mem hs b u gA hb huvalid).mp hgA.1,(F.label_mem hs b u gC hb huvalid).mp hgC.1.1.1,
    (F.label_mem hs b v hA' hb hvvalid).mp hhA.1,(F.label_mem hs b v hC'' hb hvvalid).mp hhC.1.1.1,
    (F.label_mem hs a ai gA ha hai).mp hgA.2.1,(F.label_mem hs a ai hA' ha hai).mp hhA.2.1,
    (F.label_mem hs c c' gC hc hc'valid).mp hgC.1.2,(F.label_mem hs c c' hC'' hc hc'valid).mp hhC.1.2⟩⟩

end StationFamilies
end M3Graph

#print axioms M3Graph.StationFamilies.twoMiss_witness_exists

/- SOURCE PlaneSevenIncidenceBase.lean -/
namespace M3Graph
namespace StationFamilies
variable {I:Type*} [Fintype I] [DecidableEq I] {s:Counts}
variable (F:StationFamilies I s)

noncomputable def missedIndices (a c j:Nat):List Nat:=(vertices s (3-a-c)).filter (fun h=>!(keyEdges s F.graph (3-a-c) h c j))

theorem missedIndices_length (a c j n:Nat)
    (h:Signal.bmissCount Ops.bool s (keyEdges s F.graph) a c j n=true):(F.missedIndices a c j).length=n:=by
  unfold Signal.bmissCount at h
  rw [Ops.exactly_bool] at h
  exact of_decide_eq_true h

theorem assigned_of_has (x:I) (a:Nat) (ha:a<3) (h:has s a (F.label x)=true):assigned s (F.label x)=true:=by
  have ha':a=0∨a=1∨a=2:=by omega
  rcases ha' with rfl|rfl|rfl <;> simp [assigned,h]

theorem plane_partition (hs:∀a<3,s.size a≤5) (a c j:Nat):
    (F.literal hs).actualFilter (planePred s F.graph a c j)=
      (F.literal hs).actualFilter (planeBPred s F.graph a c j)∪(F.literal hs).actualFilter (extraPred s F.graph a c j):=by
  classical
  ext x
  constructor
  · intro hx
    have ha:assigned s (F.label x)=true:=(Finset.mem_filter.mp hx).2.1
    have hp:planePred s F.graph a c j (F.label x)=true:=(Finset.mem_filter.mp hx).2.2
    cases h:bmissPred s F.graph a c j (F.label x)
    · apply Finset.mem_union.mpr;right
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,by simp [extraPred,h,hp]⟩
    · apply Finset.mem_union.mpr;left
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,by simp [planeBPred,h,hp]⟩
  · intro hx
    rcases Finset.mem_union.mp hx with hx|hx
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2.1,
        (Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hx).2.2).1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2.1,
        (Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hx).2.2).1⟩

theorem planeB_of_bmiss (hs:∀a<3,s.size a≤5) (a c j:Nat) (x:I)
    (hm:bmissPred s F.graph a c j (F.label x)=true):planeBPred s F.graph a c j (F.label x)=true:=by
  unfold bmissPred at hm
  unfold planeBPred planePred annTest Signal.ann Signal.miss
  -- A B miss is precisely the first disjunct of the inferred annihilator.
  by_cases h:has s (3-a-c) (F.label x)=true
  · simp [h] at hm
    simp [h,hm,bmissPred,Ops.bool]
  · simp [h] at hm

theorem planeB_membership (hs:∀a<3,s.size a≤5) (a c j:Nat) (ha:a<3) (hc:c<3) (hac:a≠c) (x:I):
    x∈(F.literal hs).actualFilter (planeBPred s F.graph a c j) ↔
    ∃i∈F.missedIndices a c j,x∈F.supports (3-a-c) i:=by
  classical
  let b:=3-a-c
  have hb:b<3:=by dsimp [b];omega
  constructor
  · intro hx
    have hp:planeBPred s F.graph a c j (F.label x)=true:=(Finset.mem_filter.mp hx).2.2
    have hm:bmissPred s F.graph a c j (F.label x)=true:=(Bool.and_eq_true_iff.mp hp).2
    unfold bmissPred at hm
    by_cases h:has s b (F.label x)=true
    · have hmiss:keyEdges s F.graph b (labAt (F.label x) b) c j=false:=by simpa [b,h] using hm
      have hi:labAt (F.label x) b<s.size b:=of_decide_eq_true h
      refine ⟨labAt (F.label x) b,?_,(F.label_mem hs b _ x hb hi).mp rfl⟩
      apply List.mem_filter.mpr
      exact ⟨List.mem_range.mpr hi,by simp [b,hmiss]⟩
    · simp [b,h] at hm
  · rintro ⟨i,hi,hx⟩
    have hi':i<s.size b:=List.mem_range.mp (List.mem_filter.mp hi).1
    have hmiss:keyEdges s F.graph b i c j=false:=by simpa [b] using (List.mem_filter.mp hi).2
    have hlabel:labAt (F.label x) b=i:=(F.label_mem hs b i x hb hi').mpr hx
    have hhas:has s b (F.label x)=true:=decide_eq_true (hlabel.symm ▸ hi')
    have hm:bmissPred s F.graph a c j (F.label x)=true:=by simp [bmissPred,b,hhas,hlabel,hmiss]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, F.assigned_of_has x b hb hhas,F.planeB_of_bmiss hs a c j x hm⟩

theorem extra_has_A (a c j:Nat) (ha:a<3) (hc:c<3) (hac:a≠c) (x:I)
    (h:extraPred s F.graph a c j (F.label x)=true):has s a (F.label x)=true:=by
  have hP:planePred s F.graph a c j (F.label x)=true:=(Bool.and_eq_true_iff.mp h).1
  have hB:bmissPred s F.graph a c j (F.label x)=false:=by simpa using (Bool.and_eq_true_iff.mp h).2
  unfold planePred annTest Signal.ann at hP
  have he:3-(3-a-c)-c=a:=by omega
  rw [he] at hP
  unfold bmissPred at hB
  by_cases hhas:has s a (F.label x)=true
  · exact hhas
  · have haf:has s a (F.label x)=false:=by simpa using hhas
    by_cases hb:has s (3-a-c) (F.label x)=true
    · simp [hb] at hB
      simp [haf,hb,hB,Ops.bool,Signal.miss] at hP
    · simp [haf,hb,Ops.bool,Signal.miss] at hP

theorem extra_A_hit (a c j:Nat) (ha:a<3) (hc:c<3) (hac:a≠c) (x:I)
    (h:extraPred s F.graph a c j (F.label x)=true):
    has s a (F.label x)=true ∧ labAt (F.label x) c≠j ∧ keyEdges s F.graph a (labAt (F.label x) a) c j=true:=by
  have hP:planePred s F.graph a c j (F.label x)=true:=(Bool.and_eq_true_iff.mp h).1
  have hB:bmissPred s F.graph a c j (F.label x)=false:=by simpa using (Bool.and_eq_true_iff.mp h).2
  have ha':=F.extra_has_A a c j ha hc hac x h
  unfold planePred annTest Signal.ann at hP
  have he:3-(3-a-c)-c=a:=by omega
  rw [he] at hP
  unfold bmissPred at hB
  by_cases hb:has s (3-a-c) (F.label x)=true
  · simp [hb] at hB
    simp [ha',hb,hB,Ops.bool,Signal.miss,bne_iff_ne] at hP
    exact ⟨ha',hP.1,hP.2⟩
  · simp [ha',hb,Ops.bool,Signal.miss,bne_iff_ne] at hP
    exact ⟨ha',hP.1,hP.2⟩

theorem ownX_uncovered (hs:∀a<3,s.size a≤5) (a c:Nat) (ha:a<3) (hc:c<3) (j:Fin (s.size c))
    (h:(F.literal hs).actualAny (ownXPred s a c j)=true):
    ∃x:I,x∈F.supports c j∧∀i<s.size a,x∉F.supports a i:=by
  obtain ⟨x,hx⟩:=(F.literal hs).actualAny_exists _ h
  have hxc:labAt (F.label x) c=j.val:=beq_iff_eq.mp (Bool.and_eq_true_iff.mp hx).1
  have hxa:has s a (F.label x)=false:=by simpa using (Bool.and_eq_true_iff.mp hx).2
  refine ⟨x,(F.label_mem hs c j x hc j.isLt).mp hxc,?_⟩
  intro i hi hx
  exact (F.literal hs).no_station_mem_of_not_has x a i hi hxa ((F.label_mem hs a i x ha hi).mpr hx)
end StationFamilies
end M3Graph

#print axioms M3Graph.StationFamilies.planeB_membership
#print axioms M3Graph.StationFamilies.extra_A_hit

/- SOURCE PlaneSevenOneIncidence.lean -/
namespace M3Graph
structure OneExtraWitness {I:Type*} [Fintype I] [DecidableEq I] {s:Counts}
    (F:StationFamilies I s) (a b c:Nat) (j:Fin (s.size c)) where
  X:I
  e:I
  k:I
  i:Fin (s.size a)
  b₁:Fin (s.size b)
  b₂:Fin (s.size b)
  hb:b₁≠b₂
  missed₁:keyEdges s F.graph b b₁ c j=false
  missed₂:keyEdges s F.graph b b₂ c j=false
  X_C:X∈F.supports c j
  X_noA:∀i<s.size a,X∉F.supports a i
  e_A:e∈F.supports a i
  k_A:k∈F.supports a i
  k_B:k∈F.supports b b₁
  e_noB:e∉F.supports b b₁∪F.supports b b₂
  plane:Finset I
  plane_eq:plane=insert e (F.supports b b₁∪F.supports b b₂)

namespace StationFamilies
variable {I:Type*} [Fintype I] [DecidableEq I] {s:Counts}
variable (F:StationFamilies I s)

theorem one_extra_witness (hs:∀a<3,s.size a≤5) (a c:Nat) (ha:a<3) (hc:c<3) (hac:a≠c) (j:Fin (s.size c))
    (hX:(F.literal hs).actualAny (ownXPred s a c j)=true)
    (hbm:Signal.bmissCount Ops.bool s (keyEdges s F.graph) a c j 2=true)
    (hE:(F.literal hs).actualCount (extraPred s F.graph a c j)=1)
    (hS:(F.literal hs).actualAny (fun l=>has s a l && (planeBPred s F.graph a c j l &&
      (F.literal hs).actualAny (fun m=>labAt m a==labAt l a && extraPred s F.graph a c j m)))=true):
    ∃W:OneExtraWitness F a (3-a-c) c j,W.plane=(F.literal hs).actualFilter (planePred s F.graph a c j):=by
  classical
  let L:=F.literal hs
  let b:=3-a-c
  have hb:b<3:=by dsimp [b];omega
  let M:=F.missedIndices a c j
  have hm:M.length=2:=F.missedIndices_length a c j 2 hbm
  have hMn:M.Nodup:=List.nodup_range.filter _
  obtain ⟨u,v,huv,hM⟩:=list_two_entries M hm hMn
  have hUm:u∈M:=by simp [hM]
  have hVm:v∈M:=by simp [hM]
  have hU:u<s.size b:=List.mem_range.mp (List.mem_filter.mp hUm).1
  have hV:v<s.size b:=List.mem_range.mp (List.mem_filter.mp hVm).1
  have hmu:keyEdges s F.graph b u c j=false:=by simpa [b] using (List.mem_filter.mp hUm).2
  have hmv:keyEdges s F.graph b v c j=false:=by simpa [b] using (List.mem_filter.mp hVm).2
  have hB:L.actualFilter (planeBPred s F.graph a c j)=F.supports b u∪F.supports b v:=by
    ext x;rw [F.planeB_membership hs a c j ha hc hac x]
    constructor
    · rintro ⟨i,hi,hx⟩
      change i∈M at hi;rw [hM] at hi
      simp at hi
      rcases hi with rfl|rfl
      · exact Finset.mem_union.mpr (Or.inl hx)
      · exact Finset.mem_union.mpr (Or.inr hx)
    · intro hx
      rcases Finset.mem_union.mp hx with hx|hx
      · exact ⟨u,hUm,hx⟩
      · exact ⟨v,hVm,hx⟩
  obtain ⟨k,hk⟩:=L.actualAny_exists _ hS
  have hka:has s a (F.label k)=true:=(Bool.and_eq_true_iff.mp hk).1
  have hkB:planeBPred s F.graph a c j (F.label k)=true:=(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hk).2).1
  obtain ⟨e,he⟩:=L.actualAny_exists _ ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hk).2).2)
  have heA:labAt (F.label e) a=labAt (F.label k) a:=beq_iff_eq.mp (Bool.and_eq_true_iff.mp he).1
  have heE:extraPred s F.graph a c j (F.label e)=true:=(Bool.and_eq_true_iff.mp he).2
  have hei:labAt (F.label k) a<s.size a:=of_decide_eq_true hka
  let i:Fin (s.size a):=⟨labAt (F.label k) a,hei⟩
  have hkA:k∈F.supports a i:=(F.label_mem hs a i k ha hei).mp rfl
  have heA':e∈F.supports a i:=(F.label_mem hs a i e ha hei).mp heA
  have hkIn:k∈L.actualFilter (planeBPred s F.graph a c j):=Finset.mem_filter.mpr ⟨Finset.mem_univ _,F.assigned_of_has k a ha hka,hkB⟩
  have heIn:e∈L.actualFilter (extraPred s F.graph a c j):=Finset.mem_filter.mpr ⟨Finset.mem_univ _,F.assigned_of_has e a ha (F.extra_has_A a c j ha hc hac e heE),heE⟩
  have heX:L.actualFilter (extraPred s F.graph a c j)={e}:=Finset.eq_singleton_iff_unique_mem.mpr ⟨heIn,fun z hz=>by
    by_contra hn
    have hsub:({e,z}:Finset I)⊆L.actualFilter (extraPred s F.graph a c j):=by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl|ht
      · exact heIn
      · simpa only [Finset.mem_singleton.mp ht] using hz
    have he:=Finset.card_le_card hsub
    change (L.actualFilter (extraPred s F.graph a c j)).card=1 at hE
    have hn':e≠z:=fun he=>hn he.symm
    simp [hn',hE] at he⟩
  have heNo:e∉F.supports b u∪F.supports b v:=by
    intro hx
    rw [←hB] at hx
    have hbe:planeBPred s F.graph a c j (F.label e)=true:=(Finset.mem_filter.mp hx).2.2
    have hm:bmissPred s F.graph a c j (F.label e)=true:=(Bool.and_eq_true_iff.mp hbe).2
    have hn:bmissPred s F.graph a c j (F.label e)=false:=by simpa using (Bool.and_eq_true_iff.mp heE).2
    simp [hm] at hn
  have hP:L.actualFilter (planePred s F.graph a c j)=insert e (F.supports b u∪F.supports b v):=by
    rw [F.plane_partition hs a c j,hB,heX]
    ext x;simp [or_comm]
  obtain ⟨X,hXC,hXno⟩:=F.ownX_uncovered hs a c ha hc j hX
  rw [hB] at hkIn
  rcases Finset.mem_union.mp hkIn with hku|hkv
  · exact ⟨⟨X,e,k,i,⟨u,hU⟩,⟨v,hV⟩,fun h=>huv (congrArg Fin.val h),hmu,hmv,hXC,hXno,heA',hkA,hku,heNo,_,hP⟩,rfl⟩
  · have he' : e∉F.supports b v∪F.supports b u:=by simpa [Finset.union_comm] using heNo
    have hP':L.actualFilter (planePred s F.graph a c j)=insert e (F.supports b v∪F.supports b u):=by simpa [Finset.union_comm] using hP
    exact ⟨⟨X,e,k,i,⟨v,hV⟩,⟨u,hU⟩,fun h=>huv (congrArg Fin.val h).symm,hmv,hmu,hXC,hXno,heA',hkA,hkv,he',_,hP'⟩,rfl⟩
end StationFamilies
end M3Graph

#print axioms M3Graph.StationFamilies.one_extra_witness

/- SOURCE PlaneSevenExtraGroups.lean -/
namespace M3Graph
namespace StationFamilies
variable {I:Type*} [Fintype I] [DecidableEq I] {s:Counts}
variable (F:StationFamilies I s)

noncomputable def extraGroupIndices (hs:∀a<3,s.size a≤5) (a c j:Nat):List Nat:=
  (vertices s a).filter (fun i=>(F.literal hs).actualAny (fun l=>labAt l a==i && extraPred s F.graph a c j l))

noncomputable def extraGroup (hs:∀a<3,s.size a≤5) (a c j i:Nat):Finset I:=
  (F.literal hs).actualFilter (fun l=>labAt l a==i && extraPred s F.graph a c j l)

theorem extraGroupIndices_length (hs:∀a<3,s.size a≤5) (a c j n:Nat) (ha:a<3) (hc:c<3) (hac:a≠c)
    (h:physicalExtraAxes (F.literal hs) a c j n=true):(F.extraGroupIndices hs a c j).length=n:=by
  unfold physicalExtraAxes at h
  have hn:(F.literal hs).actualAny (fun l=>labAt l a==absent && extraPred s F.graph a c j l)=false:=by
    by_contra hp
    have ht:(F.literal hs).actualAny (fun l=>labAt l a==absent && extraPred s F.graph a c j l)=true:=by simpa using hp
    obtain ⟨x,hx⟩:=(F.literal hs).actualAny_exists _ ht
    have hlabel:labAt (F.label x) a=absent:=beq_iff_eq.mp (Bool.and_eq_true_iff.mp hx).1
    have ha':labAt (F.label x) a<s.size a:=of_decide_eq_true (F.extra_has_A a c j ha hc hac x (Bool.and_eq_true_iff.mp hx).2)
    rw [hlabel] at ha'
    have hsa:=hs a ha
    unfold absent at ha'
    omega
  simp only [List.filter_append,List.filter_cons,List.filter_nil,hn,Bool.false_eq_true,if_false,List.append_nil] at h
  exact of_decide_eq_true h

theorem extraGroup_indices_mem (hs:∀a<3,s.size a≤5) (a c j i:Nat) (hi:i∈F.extraGroupIndices hs a c j):
    i<s.size a∧(F.extraGroup hs a c j i).Nonempty:=by
  have hh:=List.mem_filter.mp hi
  exact ⟨List.mem_range.mp hh.1,of_decide_eq_true hh.2⟩

theorem extraGroup_cap (hs:∀a<3,s.size a≤5) (a c:Nat) (ha:a<3) (hc:c<3) (hac:a≠c) (j:Fin (s.size c))
    (i:Nat) (hi:i∈F.extraGroupIndices hs a c j):(F.extraGroup hs a c j i).card≤2:=by
  classical
  obtain ⟨hi',hne⟩:=F.extraGroup_indices_mem hs a c j i hi
  obtain ⟨x,hx⟩:=hne
  have hP:labAt (F.label x) a=i∧extraPred s F.graph a c j (F.label x)=true:=by simpa [extraGroup] using (Finset.mem_filter.mp hx).2.2
  have hh:=F.extra_A_hit a c j ha hc hac x hP.2
  have hhit:keyEdges s F.graph a i c j=true:=by simpa [hP.1] using hh.2.2
  unfold keyEdges at hhit
  rw [keyEdge_eq s F.graph F.graph_bounded a i c j ha hc hi' j.isLt,F.graph_edge a c i j ha hc hac hi' j.isLt] at hhit
  obtain ⟨y,hyA,hyC⟩:=(supportHit_iff _ _ _ _ _).mp hhit
  have hys:y∉F.extraGroup hs a c j i:=by
    intro hy
    have hE:extraPred s F.graph a c j (F.label y)=true:=(Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hy).2.2).2
    have hne:labAt (F.label y) c≠j.val:=(F.extra_A_hit a c j ha hc hac y hE).2.1
    exact hne ((F.label_mem hs c j y hc j.isLt).mpr hyC)
  have hsub:insert y (F.extraGroup hs a c j i)⊆F.supports a i:=by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact hyA
    · have hlabel:labAt (F.label z) a=i:=beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hz).2.2).1
      exact (F.label_mem hs a i z ha hi').mp hlabel
  have hlen:=Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hys,F.size3 a i ha hi'] at hlen
  omega

theorem extraGroup_disjoint (hs:∀a<3,s.size a≤5) (a c j i i':Nat) (hne:i≠i'):
    Disjoint (F.extraGroup hs a c j i) (F.extraGroup hs a c j i'):=by
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  have h1:=beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hx).2.2).1
  have h2:=beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hx').2.2).1
  exact hne (h1.symm.trans h2)

theorem extraGroup_partition (hs:∀a<3,s.size a≤5) (a c j:Nat) (ha:a<3) (hc:c<3) (hac:a≠c):
    (F.literal hs).actualFilter (extraPred s F.graph a c j)=
      (F.extraGroupIndices hs a c j).toFinset.biUnion (F.extraGroup hs a c j):=by
  classical
  ext x
  constructor
  · intro hx
    have hExtra:extraPred s F.graph a c j (F.label x)=true:=(Finset.mem_filter.mp hx).2.2
    have hhas:=F.extra_has_A a c j ha hc hac x hExtra
    have hi:labAt (F.label x) a<s.size a:=of_decide_eq_true hhas
    let i:=labAt (F.label x) a
    have hgroup:x∈F.extraGroup hs a c j i:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2.1,by simp [i,hExtra]⟩
    have him:i∈F.extraGroupIndices hs a c j:=List.mem_filter.mpr ⟨List.mem_range.mpr hi,decide_eq_true ⟨x,hgroup⟩⟩
    exact Finset.mem_biUnion.mpr ⟨i,List.mem_toFinset.mpr him,hgroup⟩
  · intro hx
    obtain ⟨i,hi,hx'⟩:=Finset.mem_biUnion.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx').2.1,(Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hx').2.2).2⟩

end StationFamilies
end M3Graph

#print axioms M3Graph.StationFamilies.extraGroup_cap
#print axioms M3Graph.StationFamilies.extraGroup_partition

/- SOURCE PlaneSevenFourIncidence.lean -/
namespace M3Graph
structure FourExtraWitness {I:Type*} [Fintype I] [DecidableEq I] {s:Counts}
    (F:StationFamilies I s) (a b c:Nat) (j:Fin (s.size c)) where
  X:I
  e:I
  f:I
  g:I
  k:I
  i:Fin (s.size a)
  i':Fin (s.size a)
  b₀:Fin (s.size b)
  hii':i≠i'
  hef:e≠f
  hgk:g≠k
  missed:keyEdges s F.graph b b₀ c j=false
  X_C:X∈F.supports c j
  X_noA:∀i<s.size a,X∉F.supports a i
  e_A:e∈F.supports a i
  f_A:f∈F.supports a i
  g_A:g∈F.supports a i'
  k_A:k∈F.supports a i'
  e_noB:e∉F.supports b b₀
  f_noB:f∉F.supports b b₀
  g_noB:g∉F.supports b b₀
  k_noB:k∉F.supports b b₀
  plane:Finset I
  plane_eq:plane=F.supports b b₀∪{e,f}∪{g,k}

namespace StationFamilies
variable {I:Type*} [Fintype I] [DecidableEq I] {s:Counts}
variable (F:StationFamilies I s)

theorem four_extra_witness (hs:∀a<3,s.size a≤5) (a c:Nat) (ha:a<3) (hc:c<3) (hac:a≠c) (j:Fin (s.size c))
    (hX:(F.literal hs).actualAny (ownXPred s a c j)=true)
    (hbm:Signal.bmissCount Ops.bool s (keyEdges s F.graph) a c j 1=true)
    (hE:(F.literal hs).actualCount (extraPred s F.graph a c j)=4)
    (hgroups:physicalExtraAxes (F.literal hs) a c j 2=true):
    ∃W:FourExtraWitness F a (3-a-c) c j,W.plane=(F.literal hs).actualFilter (planePred s F.graph a c j):=by
  classical
  let L:=F.literal hs
  let b:=3-a-c
  have hb:b<3:=by dsimp [b];omega
  let M:=F.missedIndices a c j
  have hm:M.length=1:=F.missedIndices_length a c j 1 hbm
  obtain ⟨u,hM⟩:=List.length_eq_one_iff.mp hm
  have hUm:u∈M:=by simp [hM]
  have hU:u<s.size b:=List.mem_range.mp (List.mem_filter.mp hUm).1
  have hmu:keyEdges s F.graph b u c j=false:=by simpa [b] using (List.mem_filter.mp hUm).2
  have hB:L.actualFilter (planeBPred s F.graph a c j)=F.supports b u:=by
    ext x;rw [F.planeB_membership hs a c j ha hc hac x]
    constructor
    · rintro ⟨i,hi,hx⟩
      change i∈M at hi;rw [hM] at hi
      have he:i=u:=by simpa using hi
      exact he ▸ hx
    · intro hx;exact ⟨u,hUm,hx⟩
  let N:=F.extraGroupIndices hs a c j
  have hN:N.length=2:=F.extraGroupIndices_length hs a c j 2 ha hc hac hgroups
  have hNn:N.Nodup:=List.nodup_range.filter _
  obtain ⟨i,i',hii',hNpair⟩:=list_two_entries N hN hNn
  have hi:i∈N:=by simp [hNpair]
  have hi':i'∈N:=by simp [hNpair]
  have hia: i<s.size a:=(F.extraGroup_indices_mem hs a c j i hi).1
  have hia':i'<s.size a:=(F.extraGroup_indices_mem hs a c j i' hi').1
  let E:=F.extraGroup hs a c j i
  let H:=F.extraGroup hs a c j i'
  have hpart:L.actualFilter (extraPred s F.graph a c j)=E∪H:=by
    rw [F.extraGroup_partition hs a c j ha hc hac]
    change N.toFinset.biUnion (F.extraGroup hs a c j)=E∪H
    rw [hNpair];simp [E,H]
  have hcapE:E.card≤2:=F.extraGroup_cap hs a c ha hc hac j i hi
  have hcapH:H.card≤2:=F.extraGroup_cap hs a c ha hc hac j i' hi'
  have hdis:Disjoint E H:=F.extraGroup_disjoint hs a c j i i' hii'
  have hcard:(E∪H).card=4:=hpart ▸ hE
  rw [Finset.card_union_of_disjoint hdis] at hcard
  have hE2:E.card=2:=by omega
  have hH2:H.card=2:=by omega
  obtain ⟨e,f,hef,hEF⟩:=Finset.card_eq_two.mp hE2
  obtain ⟨g,k,hgk,hGH⟩:=Finset.card_eq_two.mp hH2
  have hmemE:∀x∈E,x∈F.supports a i:=by
    intro x hx
    exact (F.label_mem hs a i x ha hia).mp (beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hx).2.2).1)
  have hmemH:∀x∈H,x∈F.supports a i':=by
    intro x hx
    exact (F.label_mem hs a i' x ha hia').mp (beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hx).2.2).1)
  have hno:∀x∈E∪H,x∉F.supports b u:=by
    intro x hx hxB
    rw [←hpart] at hx
    rw [←hB] at hxB
    have hb:planeBPred s F.graph a c j (F.label x)=true:=(Finset.mem_filter.mp hxB).2.2
    have he:extraPred s F.graph a c j (F.label x)=true:=(Finset.mem_filter.mp hx).2.2
    have hb':bmissPred s F.graph a c j (F.label x)=true:=(Bool.and_eq_true_iff.mp hb).2
    have he':bmissPred s F.graph a c j (F.label x)=false:=by simpa using (Bool.and_eq_true_iff.mp he).2
    simp [hb'] at he'
  have hP:L.actualFilter (planePred s F.graph a c j)=F.supports b u∪{e,f}∪{g,k}:=by
    rw [F.plane_partition hs a c j,hB,hpart,hEF,hGH,Finset.union_assoc]
  obtain ⟨X,hXC,hXno⟩:=F.ownX_uncovered hs a c ha hc j hX
  exact ⟨⟨X,e,f,g,k,⟨i,hia⟩,⟨i',hia'⟩,⟨u,hU⟩,fun h=>hii' (congrArg Fin.val h),hef,hgk,hmu,hXC,hXno,
    hmemE e (by simp [hEF]),hmemE f (by simp [hEF]),hmemH g (by simp [hGH]),hmemH k (by simp [hGH]),
    hno e (by simp [hEF]),hno f (by simp [hEF]),hno g (by simp [hGH]),hno k (by simp [hGH]),_,hP⟩,rfl⟩
end StationFamilies
end M3Graph

#print axioms M3Graph.StationFamilies.four_extra_witness

/- SOURCE PlaneSevenUniformGroups.lean -/
namespace M3Graph

theorem list_three_entries {X:Type*} (L:List X) (hl:L.length=3) (hn:L.Nodup):
    ∃a b c,a≠b∧a≠c∧b≠c∧L=[a,b,c]:=by
  cases L with
  | nil=>simp at hl
  | cons a L=>
    have hl':L.length=2:=by simp at hl;omega
    obtain ⟨b,c,hbc,hL⟩:=list_two_entries L hl' (List.nodup_cons.mp hn).2
    rw [hL] at hn
    exact ⟨a,b,c,(fun h=>(List.nodup_cons.mp hn).1 (by simp [h])),(fun h=>(List.nodup_cons.mp hn).1 (by simp [h])),hbc,by rw [hL]⟩

namespace StationFamilies
variable {I:Type*} [Fintype I] [DecidableEq I] {s:Counts}
variable (F:StationFamilies I s)

theorem extra_groups_211 (hs:∀a<3,s.size a≤5) (a c:Nat) (ha:a<3) (hc:c<3) (hac:a≠c) (j:Fin (s.size c))
    (hE:(F.literal hs).actualCount (extraPred s F.graph a c j)=4)
    (hgroups:physicalExtraAxes (F.literal hs) a c j 3=true):
    ∃i₀ i₁ i₂:Fin (s.size a),i₀≠i₁∧i₀≠i₂∧i₁≠i₂ ∧
      (F.extraGroup hs a c j i₀).card=2 ∧
      (F.extraGroup hs a c j i₁).card=1 ∧
      (F.extraGroup hs a c j i₂).card=1 ∧
      (F.literal hs).actualFilter (extraPred s F.graph a c j)=
        F.extraGroup hs a c j i₀∪F.extraGroup hs a c j i₁∪F.extraGroup hs a c j i₂:=by
  classical
  let N:=F.extraGroupIndices hs a c j
  have hN:N.length=3:=F.extraGroupIndices_length hs a c j 3 ha hc hac hgroups
  have hNn:N.Nodup:=List.nodup_range.filter _
  obtain ⟨x,y,z,hxy,hxz,hyz,hN3⟩:=list_three_entries N hN hNn
  have hx:x∈N:=by simp [hN3]
  have hy:y∈N:=by simp [hN3]
  have hz:z∈N:=by simp [hN3]
  let X:=F.extraGroup hs a c j x
  let Y:=F.extraGroup hs a c j y
  let Z:=F.extraGroup hs a c j z
  obtain ⟨hx',hxpos⟩:=F.extraGroup_indices_mem hs a c j x hx
  obtain ⟨hy',hypos⟩:=F.extraGroup_indices_mem hs a c j y hy
  obtain ⟨hz',hzpos⟩:=F.extraGroup_indices_mem hs a c j z hz
  have hx1:0<X.card:=Finset.card_pos.mpr hxpos
  have hy1:0<Y.card:=Finset.card_pos.mpr hypos
  have hz1:0<Z.card:=Finset.card_pos.mpr hzpos
  have hx2:X.card≤2:=F.extraGroup_cap hs a c ha hc hac j x hx
  have hy2:Y.card≤2:=F.extraGroup_cap hs a c ha hc hac j y hy
  have hz2:Z.card≤2:=F.extraGroup_cap hs a c ha hc hac j z hz
  have hdxy:Disjoint X Y:=F.extraGroup_disjoint hs a c j x y hxy
  have hdxz:Disjoint X Z:=F.extraGroup_disjoint hs a c j x z hxz
  have hdyz:Disjoint Y Z:=F.extraGroup_disjoint hs a c j y z hyz
  have hpart:(F.literal hs).actualFilter (extraPred s F.graph a c j)=X∪Y∪Z:=by
    rw [F.extraGroup_partition hs a c j ha hc hac]
    change N.toFinset.biUnion (F.extraGroup hs a c j)=X∪Y∪Z
    rw [hN3];simp [X,Y,Z,Finset.union_assoc]
  have hmass:(X∪Y∪Z).card=4:=hpart ▸ hE
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdxz,hdyz⟩),Finset.card_union_of_disjoint hdxy] at hmass
  have hxy':(⟨x,hx'⟩:Fin (s.size a))≠⟨y,hy'⟩:=fun h=>hxy (congrArg Fin.val h)
  have hxz':(⟨x,hx'⟩:Fin (s.size a))≠⟨z,hz'⟩:=fun h=>hxz (congrArg Fin.val h)
  have hyz':(⟨y,hy'⟩:Fin (s.size a))≠⟨z,hz'⟩:=fun h=>hyz (congrArg Fin.val h)
  by_cases hxcard:X.card=2
  · exact ⟨⟨x,hx'⟩,⟨y,hy'⟩,⟨z,hz'⟩,hxy',hxz',hyz',hxcard,by change Y.card=1;omega,by change Z.card=1;omega,hpart⟩
  · by_cases hycard:Y.card=2
    · refine ⟨⟨y,hy'⟩,⟨x,hx'⟩,⟨z,hz'⟩,hxy'.symm,hyz',hxz',hycard,by change X.card=1;omega,by change Z.card=1;omega,?_⟩
      change _=Y∪X∪Z
      simpa [Finset.union_comm] using hpart
    · have hzcard:Z.card=2:=by omega
      refine ⟨⟨z,hz'⟩,⟨x,hx'⟩,⟨y,hy'⟩,hxz'.symm,hyz'.symm,hxy',hzcard,by change X.card=1;omega,by change Y.card=1;omega,?_⟩
      change _=Z∪X∪Y
      rw [hpart];ext i;simp only [Finset.mem_union];tauto
end StationFamilies
end M3Graph
namespace M3Graph
namespace StationFamilies
variable {I:Type*} [Fintype I] [DecidableEq I] {s:Counts}
variable (F:StationFamilies I s)

theorem one_missed_bank_eq (hs:∀a<3,s.size a≤5) (a c:Nat) (ha:a<3) (hc:c<3) (hac:a≠c) (j:Fin (s.size c))
    (hbm:Signal.bmissCount Ops.bool s (keyEdges s F.graph) a c j 1=true):
    ∃b:Fin (s.size (3-a-c)),keyEdges s F.graph (3-a-c) b c j=false ∧
      (F.literal hs).actualFilter (planeBPred s F.graph a c j)=F.supports (3-a-c) b:=by
  classical
  let M:=F.missedIndices a c j
  have hm:M.length=1:=F.missedIndices_length a c j 1 hbm
  obtain ⟨u,hM⟩:=List.length_eq_one_iff.mp hm
  have hu:u∈M:=by simp [hM]
  have huv:u<s.size (3-a-c):=List.mem_range.mp (List.mem_filter.mp hu).1
  have hmu:keyEdges s F.graph (3-a-c) u c j=false:=by simpa using (List.mem_filter.mp hu).2
  refine ⟨⟨u,huv⟩,hmu,?_⟩
  ext x;rw [F.planeB_membership hs a c j ha hc hac x]
  constructor
  · rintro ⟨i,hi,hx⟩
    change i∈M at hi;rw [hM] at hi
    have he:i=u:=by simpa using hi
    exact he ▸ hx
  · intro hx;exact ⟨u,hu,hx⟩

end StationFamilies

structure UniformExtraWitness {I:Type*} [Fintype I] [DecidableEq I] {s:Counts}
    (F:StationFamilies I s) (a b c:Nat) (j:Fin (s.size c)) where
  e:I
  f:I
  g:I
  k:I
  z:I
  i₀:Fin (s.size a)
  i₁:Fin (s.size a)
  i₂:Fin (s.size a)
  b₀:Fin (s.size b)
  h01:i₀≠i₁
  h02:i₀≠i₂
  h12:i₁≠i₂
  hef:e≠f
  hgk:g≠k
  hgz:g≠z
  hkz:k≠z
  missed:keyEdges s F.graph b b₀ c j=false
  g_A:g∈F.supports a i₀
  k_A:k∈F.supports a i₀
  z_A:z∈F.supports a i₀
  z_C:z∈F.supports c j
  e_A:e∈F.supports a i₁
  f_A:f∈F.supports a i₂
  X:Finset I
  Xeq:X={g,k,e,f}
  X4:X.card=4
  XnoB:Disjoint (F.supports b b₀) X
  A0eq:F.supports a i₀={g,k,z}
  plane:Finset I
  plane_eq:plane=F.supports b b₀∪X

namespace StationFamilies
variable {I:Type*} [Fintype I] [DecidableEq I] {s:Counts}
variable (F:StationFamilies I s)

theorem uniform_extra_witness (hs:∀a<3,s.size a≤5) (a c:Nat) (ha:a<3) (hc:c<3) (hac:a≠c) (j:Fin (s.size c))
    (hbm:Signal.bmissCount Ops.bool s (keyEdges s F.graph) a c j 1=true)
    (hE:(F.literal hs).actualCount (extraPred s F.graph a c j)=4)
    (hgroups:physicalExtraAxes (F.literal hs) a c j 3=true):
    ∃W:UniformExtraWitness F a (3-a-c) c j,
      W.plane=(F.literal hs).actualFilter (planePred s F.graph a c j)∧
      W.X=(F.literal hs).actualFilter (extraPred s F.graph a c j):=by
  classical
  let L:=F.literal hs
  let b:=3-a-c
  have hb:b<3:=by dsimp [b];omega
  obtain ⟨b₀,hmiss,hB⟩:=F.one_missed_bank_eq hs a c ha hc hac j hbm
  obtain ⟨i₀,i₁,i₂,h01,h02,h12,h0,h1,h2,hpart⟩:=F.extra_groups_211 hs a c ha hc hac j hE hgroups
  let X:=F.extraGroup hs a c j i₀
  let Y:=F.extraGroup hs a c j i₁
  let Z:=F.extraGroup hs a c j i₂
  obtain ⟨g,k,hgk,hX⟩:=Finset.card_eq_two.mp h0
  obtain ⟨e,hY⟩:=Finset.card_eq_one.mp h1
  obtain ⟨f,hZ⟩:=Finset.card_eq_one.mp h2
  have hgm:g∈X:=by simp [X,hX]
  have hkm:k∈X:=by simp [X,hX]
  have hem:e∈Y:=by simp [Y,hY]
  have hfm:f∈Z:=by simp [Z,hZ]
  have hA (i:Fin (s.size a)) (x:I) (hx:x∈F.extraGroup hs a c j i):x∈F.supports a i:=
    (F.label_mem hs a i x ha i.isLt).mp (beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hx).2.2).1)
  have hgA:=hA i₀ g hgm;have hkA:=hA i₀ k hkm;have heA:=hA i₁ e hem;have hfA:=hA i₂ f hfm
  have hgE:extraPred s F.graph a c j (F.label g)=true:=(Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hgm).2.2).2
  have hkE:extraPred s F.graph a c j (F.label k)=true:=(Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hkm).2.2).2
  have hh:=F.extra_A_hit a c j ha hc hac g hgE
  have hhit:keyEdges s F.graph a i₀ c j=true:=by simpa [(F.label_mem hs a i₀ g ha i₀.isLt).mpr hgA] using hh.2.2
  unfold keyEdges at hhit
  rw [keyEdge_eq s F.graph F.graph_bounded a i₀ c j ha hc i₀.isLt j.isLt,F.graph_edge a c i₀ j ha hc hac i₀.isLt j.isLt] at hhit
  obtain ⟨z,hzA,hzC⟩:=(supportHit_iff _ _ _ _ _).mp hhit
  have hgz:g≠z:=fun he=>hh.2.1 ((F.label_mem hs c j g hc j.isLt).mpr (he.symm ▸ hzC))
  have hkz:k≠z:=fun he=>(F.extra_A_hit a c j ha hc hac k hkE).2.1 ((F.label_mem hs c j k hc j.isLt).mpr (he.symm ▸ hzC))
  have hA0:F.supports a i₀={g,k,z}:=by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl <;> assumption
    · simp [hgk,hgz,hkz,F.size3 a i₀ ha i₀.isLt]
  let U:=L.actualFilter (extraPred s F.graph a c j)
  have hU:U={g,k,e,f}:=by
    change (F.literal hs).actualFilter (extraPred s F.graph a c j)={g,k,e,f}
    rw [hpart,hX,hY,hZ]
    ext x;simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton];tauto
  have hd:Disjoint (F.supports b b₀) U:=by
    rw [←hB]
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hB':bmissPred s F.graph a c j (F.label x)=true:=(Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hx).2.2).2
    have hE':bmissPred s F.graph a c j (F.label x)=false:=by simpa [U,L] using (Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hy).2.2).2
    simp [hB'] at hE'
  have hP:L.actualFilter (planePred s F.graph a c j)=F.supports b b₀∪U:=by rw [F.plane_partition hs a c j,hB]
  exact ⟨⟨e,f,g,k,z,i₀,i₁,i₂,b₀,h01,h02,h12,
    (fun h=>Finset.disjoint_left.mp (F.disjoint a i₁ i₂ ha i₁.isLt i₂.isLt (fun h=>h12 (Fin.ext h))) heA (h.symm ▸ hfA)),
    hgk,hgz,hkz,hmiss,hgA,hkA,hzA,hzC,heA,hfA,U,hU,hE,hd,hA0,_,hP⟩,rfl,rfl⟩
end StationFamilies
end M3Graph

#print axioms M3Graph.StationFamilies.uniform_extra_witness
