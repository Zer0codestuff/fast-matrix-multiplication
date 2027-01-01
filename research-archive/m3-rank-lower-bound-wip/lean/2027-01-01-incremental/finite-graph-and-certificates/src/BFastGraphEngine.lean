import HighWeak
import BPlaneCountPredicates
import SignalLiteralSlots

/- SOURCE HighWeakBlocks -/
namespace M3Graph

def highWeakAtAB (s:Counts) (A B:List Nat):List Graph:=
  ((rowMaskLists s.c A B).map (fun M=>highGraph A B s.c (rowEdgeMask M B.length))).filter (degreesOK s)
def highWeakBlock (s:Counts) (A:List Nat) (Bs:List (List Nat)):List Graph:=
  Bs.flatMap (highWeakAtAB s A)

theorem highWeak_mem_block (s:Counts) (A:List Nat) (blocks:List (List (List Nat)))
    (he:hitRows s.b s.c=blocks.flatten) (g:Graph) (hg:g∈highAtAPruned s A):
    ∃Bs∈blocks,g∈highWeakBlock s A Bs:=by
  have hw:=highAtAPruned_subset_weak s A g hg
  rcases List.mem_filter.mp hw with ⟨hm,hd⟩
  rcases List.mem_flatMap.mp hm with ⟨B,hB,hM⟩
  rw [he] at hB
  rcases List.mem_flatten.mp hB with ⟨Bs,hBs,hB⟩
  exact ⟨Bs,hBs,List.mem_flatMap.mpr ⟨B,hB,List.mem_filter.mpr ⟨hM,hd⟩⟩⟩

theorem high_weak_block_atoms_cover (s:Counts) (A:List Nat) (Bs:List (List Nat)) (ks:List Nat)
    (he:(highWeakBlock s A Bs).map (Graph.key s)=ks)
    (W:List (CandidateAtomWitness s ks .high))
    (hc:andMasks ks.length (W.map CandidateAtomWitness.value)=0)
    (g:Graph) (hg:g∈highWeakBlock s A Bs):acceptKey s (g.key s)=false:=by
  by_cases h:acceptKey s (g.key s)=true
  · have hk:g.key s∈ks:=by rw [←he];exact List.mem_map.mpr ⟨g,hg,rfl⟩
    exact False.elim (candidate_atoms_none s ks .high W hc _ hk (Atom.Holds.high s _ h))
  · simpa using h
#print axioms highWeak_mem_block
#print axioms high_weak_block_atoms_cover
end M3Graph

/- SOURCE FastLabelList -/
namespace M3Graph

/-- The compact live-list representation has exactly one entry per live slot. -/
structure FastLabelList (s:Counts) (g:Graph) where
  labels : List Label
  slot_eq : (((slots s).filter (Signal.live Ops.bool s (keyEdges s g))).map Prod.fst)=labels

namespace FastLabelList
variable {s:Counts} {g:Graph}
variable (L:FastLabelList s g)
def actualCount (p:Label→Bool):Nat:=(L.labels.filter p).length
def actualAny (p:Label→Bool):Bool:=L.labels.any p

theorem live_pred_count (hb:g.bounded s=true) (hs:∀a<3,s.size a≤5) (p:Label→Bool) (f:Slot→Bool)
    (hf:∀x∈slots s,f x=(Signal.live Ops.bool s (keyEdges s g) x && p x.1)):
    ((slots s).filter f).length=L.actualCount p:=by
  unfold actualCount
  rw [←L.slot_eq,List.filter_map,List.length_map,List.filter_filter]
  congr 1
  apply List.filter_congr
  intro x hx
  rw [hf x hx]
  exact Bool.and_comm _ _

theorem live_pred_any (hb:g.bounded s=true) (hs:∀a<3,s.size a≤5) (p:Label→Bool) (f:Slot→Bool)
    (hf:∀x∈slots s,f x=(Signal.live Ops.bool s (keyEdges s g) x && p x.1)):
    Ops.bool.any (slots s) f=L.actualAny p:=by
  unfold actualAny
  rw [Ops.any_bool,←L.slot_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨x,hx,hfx⟩
    rw [hf x hx] at hfx
    obtain ⟨hl,hp⟩:=Bool.and_eq_true_iff.mp hfx
    exact ⟨x.1,⟨x,⟨hx,hl⟩,rfl⟩,hp⟩
  · rintro ⟨l,⟨x,⟨hx,hl⟩,he⟩,hp⟩
    exact ⟨x,hx,by rw [hf x hx,hl,he,hp];rfl⟩

end FastLabelList

def fastNeedPred {s:Counts} {g:Graph}
    (L:FastLabelList s g) (a c j:Nat) (l:Label):Bool:=
  (labAt l c != j) && !(planePred s g a c j l) &&
    (has s c l || (has s a l && L.actualAny (ownZPred s a c j)))

namespace FastLabelList
variable {s:Counts} {g:Graph} (L:FastLabelList s g)
theorem need_eq (hb:g.bounded s=true) (hs:∀a<3,s.size a≤5) (a c j:Nat) (ha:a<3) (hc:c<3) (hac:a≠c) (x:Slot):
    Signal.need Ops.bool s (keyEdges s g) a c j x=
      (Signal.live Ops.bool s (keyEdges s g) x && fastNeedPred L a c j x.1):=by
  unfold Signal.need fastNeedPred
  rw [inPlane_eq s g a c j ha hc hac x]
  rw [L.live_pred_any hb hs (ownZPred s a c j) _ (fun y _=>ownZ_eq s g a c j y)]
  cases h0:labAt x.1 c==j <;> cases h1:has s c x.1 <;> cases h2:has s a x.1 <;>
    cases h3:Signal.live Ops.bool s (keyEdges s g) x <;> cases h4:planePred s g a c j x.1 <;>
    simp [Ops.bool,Ops.lit,bne,h0,h1,h2,h3,h4]
end FastLabelList

private theorem singleton_live_list_all (s:Counts) (g:Graph) (hb:g.bounded s=true)
    (hs:∀a<3,s.size a≤5) (a i:Nat) (ha:a<3) (hi:i<s.size a):
    ((((List.range 3).map (fun j=>(singleton a i,j+1))).filter
      (Signal.live Ops.bool s (keyEdges s g))).map Prod.fst)=
      List.replicate (3-count (baseLabels s g) a i) (singleton a i) := by
  by_cases hcount:count (baseLabels s g) a i≤3
  · exact singleton_live_list s g hb hs a i ha hi hcount
  · have hf:((List.range 3).map (fun j=>(singleton a i,j+1))).filter (Signal.live Ops.bool s (keyEdges s g))=[]:=by
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
      have hfalse:¬Signal.live Ops.bool s (keyEdges s g) (singleton a i,j+1)=true:=by
        rw [singleton_live_iff s g hb hs a i j ha hi (List.mem_range.mp hj)]
        omega
      simpa using hfalse
    rw [hf,List.map_nil,show 3-count (baseLabels s g) a i=0 by omega]
    rfl

private theorem filter_flatMap_eq {α β:Type*} (L:List α) (f:α→List β) (p:β→Bool):
    (L.flatMap f).filter p=L.flatMap (fun x=>(f x).filter p) := by
  induction L with
  | nil => rfl
  | cons x xs ih=>simp [List.flatMap_cons,List.filter_append,ih]

theorem live_slot_labels_eq_all (s:Counts) (g:Graph) (hb:g.bounded s=true)
    (hs:∀a<3,s.size a≤5):
    ((slots s).filter (Signal.live Ops.bool s (keyEdges s g))).map Prod.fst=
      baseLabels s g++singleCompletion s g := by
  unfold slots singleCompletion
  rw [List.filter_append,List.map_append,List.filter_map,List.map_map]
  have hbase:((baseSlots s).filter (fun l=>Signal.live Ops.bool s (keyEdges s g) (l,0))).map
      (fun x=>x)=baseLabels s g := by
    simpa [Signal.live] using live_base_eq s g hb hs
  simp only [Function.comp_def,Prod.fst]
  rw [hbase]
  congr 1
  rw [filter_flatMap_eq,List.map_flatMap]
  apply List.flatMap_congr
  intro a ha
  rw [filter_flatMap_eq,List.map_flatMap]
  apply List.flatMap_congr
  intro i hi
  exact singleton_live_list_all s g hb hs a i ((mem_axes_iff a).mp ha) (List.mem_range.mp hi)

def FastLabelList.ofGraph (s:Counts) (g:Graph) (hb:g.bounded s=true) (hs:∀a<3,s.size a≤5):FastLabelList s g :=
  ⟨baseLabels s g++singleCompletion s g,live_slot_labels_eq_all s g hb hs⟩
end M3Graph
#print axioms M3Graph.live_slot_labels_eq_all
#print axioms M3Graph.FastLabelList.live_pred_count
#print axioms M3Graph.FastLabelList.live_pred_any

/- SOURCE FastPlaneCountsBase -/
namespace M3Graph
namespace FastLabelList
variable {s:Counts} {g:Graph}
variable (L:FastLabelList s g)
theorem live_pred_exactly (hb:g.bounded s=true) (hs:∀a<3,s.size a≤5) (n:Nat) (p:Label→Bool) (f:Slot→Bool)
    (hf:∀x∈slots s,f x=(Signal.live Ops.bool s (keyEdges s g) x && p x.1)):
    Ops.bool.exactly n (slots s) f=decide (L.actualCount p=n):=by
  rw [Ops.exactly_bool,L.live_pred_count hb hs p f hf]

theorem live_pred_ge (hb:g.bounded s=true) (hs:∀a<3,s.size a≤5) (n:Nat) (p:Label→Bool) (f:Slot→Bool)
    (hf:∀x∈slots s,f x=(Signal.live Ops.bool s (keyEdges s g) x && p x.1)):
    Ops.bool.ge n (slots s) f=decide (n≤L.actualCount p):=by
  rw [Ops.ge_bool,L.live_pred_count hb hs p f hf]

theorem live_pred_le (hb:g.bounded s=true) (hs:∀a<3,s.size a≤5) (n:Nat) (p:Label→Bool) (f:Slot→Bool)
    (hf:∀x∈slots s,f x=(Signal.live Ops.bool s (keyEdges s g) x && p x.1)):
    Ops.bool.le n (slots s) f=decide (L.actualCount p≤n):=by
  rw [Ops.le_bool,L.live_pred_count hb hs p f hf]

theorem live_pred_or_eq (p q:Label→Bool) (f h:Slot→Bool)
    (hf:∀x∈slots s,f x=(Signal.live Ops.bool s (keyEdges s g) x && p x.1))
    (hh:∀x∈slots s,h x=(Signal.live Ops.bool s (keyEdges s g) x && q x.1)):
    ∀x∈slots s,(f x || h x)=(Signal.live Ops.bool s (keyEdges s g) x && (p x.1 ||q x.1)):=by
  intro x hx
  rw [hf x hx,hh x hx]
  cases Signal.live Ops.bool s (keyEdges s g) x <;>simp

theorem live_pred_and_eq (p q:Label→Bool) (f h:Slot→Bool)
    (hf:∀x∈slots s,f x=(Signal.live Ops.bool s (keyEdges s g) x && p x.1))
    (hh:∀x∈slots s,h x=(Signal.live Ops.bool s (keyEdges s g) x && q x.1)):
    ∀x∈slots s,(f x && h x)=(Signal.live Ops.bool s (keyEdges s g) x && (p x.1 && q x.1)):=by
  intro x hx
  rw [hf x hx,hh x hx]
  cases Signal.live Ops.bool s (keyEdges s g) x <;>simp

theorem live_pred_restrict_eq (p q:Label→Bool) (f:Slot→Bool)
    (hf:∀x∈slots s,f x=(Signal.live Ops.bool s (keyEdges s g) x && p x.1)):
    ∀x∈slots s,(if q x.1 then f x else false)=(Signal.live Ops.bool s (keyEdges s g) x && (q x.1 && p x.1)):=by
  intro x hx
  rw [hf x hx]
  cases q x.1 <;>simp

theorem live_pred_restrict_and_eq (p q:Label→Bool) (f:Slot→Bool)
    (hf:∀x∈slots s,f x=(Signal.live Ops.bool s (keyEdges s g) x && p x.1)):
    ∀x∈slots s,(f x && q x.1)=(Signal.live Ops.bool s (keyEdges s g) x && (p x.1 && q x.1)):=by
  intro x hx
  rw [hf x hx,Bool.and_assoc]

end FastLabelList

def fastP8Bad {s:Counts} {g:Graph}
    (L:FastLabelList s g) (a c j:Nat):Bool:=
  decide (s.size c≥4) || (decide (9≤L.actualCount (fun l=>planePred s g a c j l || fastNeedPred L a c j l)) ||
    L.actualAny (fun l=>has s (3-a-c) l && (fastNeedPred L a c j l && keyEdges s g (3-a-c) (labAt l (3-a-c)) c j)))

def fastExtraAxes {s:Counts} {g:Graph}
    (L:FastLabelList s g) (a c j n:Nat):Bool:=
  decide (((vertices s a++[absent]).filter fun i=>L.actualAny (fun l=>labAt l a==i && extraPred s g a c j l)).length=n)

def fastSeven {s:Counts} {g:Graph}
    (L:FastLabelList s g) (a c j:Nat):Bool:=
  let X:=L.actualAny (ownXPred s a c j)
  let same:=L.actualAny (fun l=>has s a l && (planeBPred s g a c j l &&
    L.actualAny (fun m=>labAt m a==labAt l a && extraPred s g a c j m)))
  decide (L.actualCount (planePred s g a c j)=7) &&
    ((X && (Signal.bmissCount Ops.bool s (keyEdges s g) a c j 2 &&
      (decide (L.actualCount (extraPred s g a c j)=1) && same))) ||
    (Signal.bmissCount Ops.bool s (keyEdges s g) a c j 1 && (decide (L.actualCount (extraPred s g a c j)=4) &&
      ((X && fastExtraAxes L a c j 2) || (!X && fastExtraAxes L a c j 3)))))

def fastTwoMiss {s:Counts} {g:Graph}
    (L:FastLabelList s g) (a c j:Nat):Bool:=
  let b:=3-a-c
  let n:=L.actualCount (planePred s g a c j)
  let two:=fun i l=> (labAt l a==i) && planeBPred s g a c j l
  decide (6≤n) && (decide (n≤7) &&
  (Signal.bmissCount Ops.bool s (keyEdges s g) a c j 2 && (decide (L.actualCount (ownZPred s a c j)=1) &&
    (vertices s a).any fun i=>L.actualAny (fun l=>labAt l a==i && ownZPred s a c j l) &&
    (decide (L.actualCount (two i)=2) &&
      (decide (((vertices s b).filter fun h=>L.actualAny (fun l=>labAt l b==h && two i l)).length=2) &&
       ((vertices s c).filter (· != j)).any fun k=>
          (vertices s b).all fun h=>keyEdges s g b h c j ||
            L.actualAny (fun l=>(labAt l b==h && labAt l a != i && labAt l c==k) && planeBPred s g a c j l))))))

namespace FastLabelList
variable {s:Counts} {g:Graph}
variable (L:FastLabelList s g)

theorem p8bad_equiv (hb:g.bounded s=true) (hs:∀a<3,s.size a≤5) (a c j:Nat) (ha:a<3) (hc:c<3) (hac:a≠c):
    Signal.p8bad Ops.bool s (keyEdges s g) a c j=fastP8Bad L a c j:=by
  unfold Signal.p8bad fastP8Bad
  change (Ops.bool.lit (decide (s.size c≥4)) || (Ops.bool.ge 9 (slots s) (fun x=>Signal.inPlane Ops.bool s (keyEdges s g) a c j x || Signal.need Ops.bool s (keyEdges s g) a c j x) || Ops.bool.any (slots s) (fun x=>if has s (3-a-c) x.1 then Signal.need Ops.bool s (keyEdges s g) a c j x && keyEdges s g (3-a-c) (labAt x.1 (3-a-c)) c j else false)))=_
  rw [L.live_pred_ge hb hs 9 (fun l=>planePred s g a c j l || fastNeedPred L a c j l) _
    (live_pred_or_eq _ _ _ _ (fun x _=>inPlane_eq s g a c j ha hc hac x) (fun x _=>L.need_eq hb hs a c j ha hc hac x))]
  rw [L.live_pred_any hb hs (fun l=>has s (3-a-c) l && (fastNeedPred L a c j l && keyEdges s g (3-a-c) (labAt l (3-a-c)) c j))]
  · cases h:decide (s.size c≥4) <;> rfl
  · intro x hx
    rw [L.need_eq hb hs a c j ha hc hac x]
    cases h:has s (3-a-c) x.1 <;>simp [h,Ops.bool,Bool.and_assoc]

theorem extraAxes_equiv (hb:g.bounded s=true) (hs:∀a<3,s.size a≤5) (a c j n:Nat) (ha:a<3) (hc:c<3) (hac:a≠c):
    Signal.extraAxes Ops.bool s (keyEdges s g) a c j n=fastExtraAxes L a c j n:=by
  unfold Signal.extraAxes fastExtraAxes
  rw [Ops.exactly_bool]
  have he:((vertices s a++[absent]).filter (fun i=>Ops.bool.any (slots s) (fun x=>if labAt x.1 a=i then Signal.extra Ops.bool s (keyEdges s g) a c j x else Ops.bool.ff)))=
    ((vertices s a++[absent]).filter (fun i=>L.actualAny (fun l=>labAt l a==i && extraPred s g a c j l))) :=by
    apply List.filter_congr
    intro i hi
    rw [L.live_pred_any hb hs (fun l=>labAt l a==i && extraPred s g a c j l)]
    intro x hx
    rw [extra_eq s g a c j ha hc hac x]
    by_cases he:labAt x.1 a=i <;> simp [he,Ops.bool]
  rw [he]



end FastLabelList
end M3Graph
#print axioms M3Graph.FastLabelList.p8bad_equiv
#print axioms M3Graph.FastLabelList.extraAxes_equiv

/- SOURCE FastPlaneCounts -/
/- SOURCE PlaneCountsSeven -/
namespace M3Graph
namespace FastLabelList
variable {s:Counts} {g:Graph}
variable (L:FastLabelList s g)
theorem seven_equiv (hb:g.bounded s=true) (hs:∀a<3,s.size a≤5) (a c j:Nat) (ha:a<3) (hc:c<3) (hac:a≠c):
    Signal.seven Ops.bool s (keyEdges s g) a c j=fastSeven L a c j:=by
  have hInner (x:Slot):Ops.bool.any (slots s) (fun y=>if labAt y.1 a=labAt x.1 a then Signal.extra Ops.bool s (keyEdges s g) a c j y else Ops.bool.ff)=
      L.actualAny (fun m=>labAt m a==labAt x.1 a && extraPred s g a c j m):=by
    apply L.live_pred_any hb hs
    intro y hy
    rw [extra_eq s g a c j ha hc hac y]
    by_cases h:labAt y.1 a=labAt x.1 a <;> simp [h,Ops.bool,Bool.and_assoc]
  have hSame:Ops.bool.any (slots s) (fun x=>if has s a x.1 then
      Ops.bool.and (Signal.planeB Ops.bool s (keyEdges s g) a c j x)
      (Ops.bool.any (slots s) (fun y=>if labAt y.1 a=labAt x.1 a then Signal.extra Ops.bool s (keyEdges s g) a c j y else Ops.bool.ff)) else Ops.bool.ff)=
      L.actualAny (fun l=>has s a l && (planeBPred s g a c j l &&
        L.actualAny (fun m=>labAt m a==labAt l a && extraPred s g a c j m))):=by
    apply L.live_pred_any hb hs
    intro x hx
    rw [hInner x,planeB_eq s g a c j ha hc hac x]
    cases h:has s a x.1 <;>simp [h,Bool.and_assoc,Ops.bool]
  unfold Signal.seven fastSeven
  dsimp only
  change (Ops.bool.exactly 7 (slots s) _ && ((Ops.bool.any (slots s) _ &&
    (Signal.bmissCount Ops.bool s (keyEdges s g) a c j 2 && (Ops.bool.exactly 1 (slots s) _ && _))) ||
    (Signal.bmissCount Ops.bool s (keyEdges s g) a c j 1 && (Ops.bool.exactly 4 (slots s) _ &&
      ((Ops.bool.any (slots s) _ && Signal.extraAxes Ops.bool s (keyEdges s g) a c j 2)||
       (!(Ops.bool.any (slots s) _) && Signal.extraAxes Ops.bool s (keyEdges s g) a c j 3))))))=_
  rw [L.live_pred_exactly hb hs 7 (planePred s g a c j) _ (fun x _=>inPlane_eq s g a c j ha hc hac x)]
  rw [L.live_pred_exactly hb hs 1 (extraPred s g a c j) _ (fun x _=>extra_eq s g a c j ha hc hac x)]
  rw [L.live_pred_exactly hb hs 4 (extraPred s g a c j) _ (fun x _=>extra_eq s g a c j ha hc hac x)]
  rw [L.live_pred_any hb hs (ownXPred s a c j) _ (fun x _=>ownX_eq s g a c j x)]
  rw [hSame,L.extraAxes_equiv hb hs a c j 2 ha hc hac,L.extraAxes_equiv hb hs a c j 3 ha hc hac]


end FastLabelList
end M3Graph
#print axioms M3Graph.FastLabelList.seven_equiv

/- SOURCE PlaneCountsTwo -/
namespace M3Graph
namespace FastLabelList
variable {s:Counts} {g:Graph}
variable (L:FastLabelList s g)
theorem twoMiss_equiv (hb:g.bounded s=true) (hs:∀a<3,s.size a≤5) (a c j:Nat) (ha:a<3) (hc:c<3) (hac:a≠c):
    Signal.twoMiss Ops.bool s (keyEdges s g) a c j=fastTwoMiss L a c j:=by
  let b:=3-a-c
  let ib:=Signal.planeB Ops.bool s (keyEdges s g) a c j
  let z:=Signal.ownZ Ops.bool s (keyEdges s g) a c j
  let two:=fun i (x:Slot)=>if labAt x.1 a=i then ib x else Ops.bool.ff
  let twoP:=fun i l=>(labAt l a==i) && planeBPred s g a c j l
  have htwo (i:Nat):∀x∈slots s,two i x=(Signal.live Ops.bool s (keyEdges s g) x && twoP i x.1):=by
    intro x hx
    unfold two twoP ib
    rw [planeB_eq s g a c j ha hc hac x]
    by_cases he:labAt x.1 a=i <;> simp [he,Ops.bool,Bool.and_assoc]
  have hZ (i:Nat):Ops.bool.any (slots s) (fun x=>if labAt x.1 a=i then z x else Ops.bool.ff)=
      L.actualAny (fun l=>labAt l a==i && ownZPred s a c j l):=by
    apply L.live_pred_any hb hs
    intro x hx
    unfold z
    rw [ownZ_eq s g a c j x]
    by_cases he:labAt x.1 a=i <;>simp [he,Ops.bool]
  have hBC (i h:Nat):Ops.bool.any (slots s) (fun x=>if labAt x.1 b=h then two i x else Ops.bool.ff)=
      L.actualAny (fun l=>labAt l b==h && twoP i l):=by
    apply L.live_pred_any hb hs
    intro x hx
    rw [htwo i x hx]
    by_cases he:labAt x.1 b=h <;>simp [he,Ops.bool]
  have hBCount (i:Nat):Ops.bool.exactly 2 (vertices s b) (fun h=>Ops.bool.any (slots s) (fun x=>if labAt x.1 b=h then two i x else Ops.bool.ff))=
      decide (((vertices s b).filter fun h=>L.actualAny (fun l=>labAt l b==h && twoP i l)).length=2):=by
    rw [Ops.exactly_bool]
    simp_rw [hBC]
  have hLast (i h u:Nat):Ops.bool.any (slots s) (fun x=>if labAt x.1 b = h && labAt x.1 a != i && labAt x.1 c = u then ib x else Ops.bool.ff)=
      L.actualAny (fun l=>(labAt l b==h && labAt l a != i && labAt l c==u) && planeBPred s g a c j l):=by
    apply L.live_pred_any hb hs
    intro x hx
    unfold ib
    rw [planeB_eq s g a c j ha hc hac x]
    by_cases h1:labAt x.1 b=h <;>by_cases h2:labAt x.1 a=i <;>by_cases h3:labAt x.1 c=u <;>simp [h1,h2,h3,Ops.bool,bne] <;> simp [beq_eq_false_iff_ne.mpr h2]
  have hAll (i:Nat):Ops.bool.any ((vertices s c).filter (· != j)) (fun u=>
      Ops.bool.all (vertices s b) (fun h=>Ops.bool.implies (Signal.miss Ops.bool (keyEdges s g) b h c j)
        (Ops.bool.any (slots s) (fun x=>if labAt x.1 b = h && labAt x.1 a != i && labAt x.1 c = u then ib x else Ops.bool.ff))))=
      ((vertices s c).filter (· != j)).any (fun u=>(vertices s b).all (fun h=>keyEdges s g b h c j ||
        L.actualAny (fun l=>(labAt l b==h && labAt l a != i && labAt l c==u) && planeBPred s g a c j l))):=by
    rw [Ops.any_bool]
    congr 1
    funext u
    rw [Ops.all_bool]
    congr 1
    funext h
    rw [hLast i h u]
    unfold Ops.implies Signal.miss
    simp [Ops.bool]
  have hOuter:Ops.bool.any (vertices s a) (fun i=>
      Ops.bool.and (Ops.bool.any (slots s) (fun x=>if labAt x.1 a=i then z x else Ops.bool.ff))
        (Ops.bool.and (Ops.bool.exactly 2 (slots s) (two i))
          (Ops.bool.and (Ops.bool.exactly 2 (vertices s b) (fun h=>Ops.bool.any (slots s) (fun x=>if labAt x.1 b=h then two i x else Ops.bool.ff)))
            (Ops.bool.any ((vertices s c).filter (· != j)) (fun u=>Ops.bool.all (vertices s b) (fun h=>Ops.bool.implies (Signal.miss Ops.bool (keyEdges s g) b h c j)
              (Ops.bool.any (slots s) (fun x=>if labAt x.1 b = h && labAt x.1 a != i && labAt x.1 c = u then ib x else Ops.bool.ff))))))))=
      (vertices s a).any (fun i=>L.actualAny (fun l=>labAt l a==i && ownZPred s a c j l) &&
        (decide (L.actualCount (twoP i)=2) &&
          (decide (((vertices s b).filter fun h=>L.actualAny (fun l=>labAt l b==h && twoP i l)).length=2) &&
            ((vertices s c).filter (· != j)).any (fun u=>(vertices s b).all (fun h=>keyEdges s g b h c j ||
              L.actualAny (fun l=>(labAt l b==h && labAt l a != i && labAt l c==u) && planeBPred s g a c j l)))))):=by
    rw [Ops.any_bool]
    congr 1
    funext i
    rw [hZ i,L.live_pred_exactly hb hs 2 (twoP i) (two i) (htwo i),hBCount i,hAll i]
    rfl
  unfold Signal.twoMiss fastTwoMiss
  dsimp only
  rw [L.live_pred_ge hb hs 6 (planePred s g a c j) _ (fun x _=>inPlane_eq s g a c j ha hc hac x)]
  rw [L.live_pred_le hb hs 7 (planePred s g a c j) _ (fun x _=>inPlane_eq s g a c j ha hc hac x)]
  rw [L.live_pred_exactly hb hs 1 (ownZPred s a c j) _ (fun x _=>ownZ_eq s g a c j x)]
  rw [hOuter]
  rfl

end FastLabelList
end M3Graph
#print axioms M3Graph.FastLabelList.twoMiss_equiv

namespace M3Graph
namespace FastLabelList
variable {s:Counts} {g:Graph}
variable (L:FastLabelList s g)

theorem planeBadAt_equiv (hb:g.bounded s=true) (hs:∀a<3,s.size a≤5) (a c j:Nat) (ha:a<3) (hc:c<3) (hac:a≠c):
    Signal.planeBadAt Ops.bool s (keyEdges s g) a c j=
    (decide (9≤L.actualCount (planePred s g a c j)) || (fastP8Bad L a c j &&
      (decide (L.actualCount (planePred s g a c j)=8) || (fastSeven L a c j || fastTwoMiss L a c j)))):=by
  unfold Signal.planeBadAt
  rw [L.live_pred_ge hb hs 9 (planePred s g a c j) _ (fun x _=>inPlane_eq s g a c j ha hc hac x),
    L.live_pred_exactly hb hs 8 (planePred s g a c j) _ (fun x _=>inPlane_eq s g a c j ha hc hac x),
    L.p8bad_equiv hb hs a c j ha hc hac,L.seven_equiv hb hs a c j ha hc hac,L.twoMiss_equiv hb hs a c j ha hc hac]
  rfl

theorem forcedEight_equiv (hb:g.bounded s=true) (hs:∀a<3,s.size a≤5) (a c j:Nat) (ha:a<3) (hc:c<3) (hac:a≠c):
    Signal.forcedEight Ops.bool s (keyEdges s g) a c j=
    (fastSeven L a c j && decide (L.actualCount (fastNeedPred L a c j)=1)):=by
  unfold Signal.forcedEight
  rw [L.seven_equiv hb hs a c j ha hc hac,L.live_pred_exactly hb hs 1 (fastNeedPred L a c j) _ (fun x _=>L.need_eq hb hs a c j ha hc hac x)]
  rfl
end FastLabelList

end M3Graph
#print axioms M3Graph.FastLabelList.planeBadAt_equiv
#print axioms M3Graph.FastLabelList.forcedEight_equiv

/- SOURCE FastAtomSupport -/
namespace M3Graph

private theorem all_congr_on {α:Type} (L:List α) (p q:α→Bool) (h:∀x∈L,p x=q x):
    L.all p=L.all q:=by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  constructor <;>intro he x hx
  · rw [←h x hx];exact he x hx
  · rw [h x hx];exact he x hx
private theorem any_congr_on {α:Type} (L:List α) (p q:α→Bool) (h:∀x∈L,p x=q x):
    L.any p=L.any q:=by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor <;>rintro ⟨x,hx,he⟩
  · exact ⟨x,hx,h x hx ▸ he⟩
  · exact ⟨x,hx,(h x hx).symm ▸ he⟩

namespace FastLabelList
variable {s:Counts} {g:Graph} (L:FastLabelList s g)

theorem live_pred_all (p:Label→Bool):
    Ops.bool.all (slots s) (fun x=>Ops.bool.implies (Signal.live Ops.bool s (keyEdges s g) x) (p x.1))=L.labels.all p:=by
  rw [Ops.all_bool,←L.slot_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,List.mem_map,List.mem_filter]
  constructor
  · rintro h l ⟨x,⟨hx,hl⟩,he⟩
    have he' := h x hx
    change (!(Signal.live Ops.bool s (keyEdges s g) x) || p x.1)=true at he'
    simpa [hl,he] using he'
  · intro h x hx
    change (!(Signal.live Ops.bool s (keyEdges s g) x) || p x.1)=true
    by_cases hl:Signal.live Ops.bool s (keyEdges s g) x=true
    · have hp := h x.1 ⟨x,⟨hx,hl⟩,rfl⟩
      simpa [hl] using hp
    · have hf:Signal.live Ops.bool s (keyEdges s g) x=false:=by simpa using hl
      simp [hf]

def fastAxisOne (k d:Nat):Bool:=
  (Ops.bool.all (vertices s k) fun i=>Ops.bool.le 2 (vertices s d) (Signal.miss Ops.bool (keyEdges s g) k i d)) &&
  (L.labels.all (fun l=>Signal.slotAnnOK Ops.bool s (keyEdges s g) l k d) &&
    ((vertices s d).all fun j=>decide (L.actualCount (fun l=>annTest s g l k d j)≤8)) &&
    ((choose2 (vertices s d)).all fun ij=>decide (L.actualCount (fun l=>annTest s g l k d ij.1 && annTest s g l k d ij.2)≤3)))

theorem fastAxisOne_eq (hb:g.bounded s=true) (hs:∀a<3,s.size a≤5) (k d:Nat):
    Signal.axisOne Ops.bool s (keyEdges s g) k d=L.fastAxisOne k d:=by
  unfold Signal.axisOne fastAxisOne
  change (_ && (Ops.bool.all (slots s) _ && (Ops.bool.all (vertices s d) _ && Ops.bool.all (choose2 (vertices s d)) _)))=_
  rw [L.live_pred_all (fun l=>Signal.slotAnnOK Ops.bool s (keyEdges s g) l k d)]
  simp only [Ops.all_bool]
  have he (j:Nat):Ops.bool.le 8 (slots s) (fun x=>Ops.bool.and (Signal.live Ops.bool s (keyEdges s g) x) (Signal.ann Ops.bool s (keyEdges s g) x.1 k d j))=
      decide (L.actualCount (fun l=>annTest s g l k d j)≤8):=by
    exact L.live_pred_le hb hs 8 _ _ (by intro x hx;rfl)
  have hf (ij:Nat×Nat):Ops.bool.le 3 (slots s) (fun x=>Ops.bool.and (Signal.live Ops.bool s (keyEdges s g) x) (Signal.annPair Ops.bool s (keyEdges s g) x.1 k d ij))=
      decide (L.actualCount (fun l=>annTest s g l k d ij.1 && annTest s g l k d ij.2)≤3):=by
    exact L.live_pred_le hb hs 3 _ _ (by intro x hx;rfl)
  simp_rw [he,hf]
  simp [Bool.and_assoc]

def fastPlaneAt (a c j:Nat):Bool:=
  decide (9≤L.actualCount (planePred s g a c j)) || (fastP8Bad L a c j &&
      (decide (L.actualCount (planePred s g a c j)=8) || (fastSeven L a c j || fastTwoMiss L a c j)))
def fastForcedEight (a c j:Nat):Bool:=fastSeven L a c j && decide (L.actualCount (fastNeedPred L a c j)=1)
def fastShape :Bool:=
  (orient.all fun ab=>(pairs (vertices s ab.1) (vertices s ab.2)).all fun ij=>
    decide (edgeCount (g.triangleList s) ab.1 ij.1 ab.2 ij.2≤1)) &&
  ((axes.all fun a=>(vertices s a).all fun i=>decide (count (baseLabels s g) a i≤3)) && decide (L.labels.length≤21))
theorem fastShape_eq (hb:g.bounded s=true) (hs:∀a<3,s.size a≤5):
    Signal.shape Ops.bool s (keyEdges s g)=L.fastShape:=by
  unfold Signal.shape fastShape
  change (Ops.bool.all orient _ && (Ops.bool.all axes _ && Ops.bool.le 21 (slots s) _))=_
  rw [Ops.all_bool,Ops.all_bool,Ops.le_bool,←L.slot_eq,List.length_map]
  congr 1
  · apply all_congr_on
    intro ab hab
    rw [Ops.all_bool]
    apply all_congr_on
    intro ij hij
    rw [Ops.le_bool,triOver_count s g hb]
  · congr 1
    apply all_congr_on
    intro a ha
    rw [Ops.all_bool]
    apply all_congr_on
    intro i hi
    rw [Ops.le_bool,stationBase_live_count s g hb hs]

end FastLabelList

theorem counts_bound_of_components (s:Counts) (h:s.a≤5∧s.b≤5∧s.c≤5):∀a<3,s.size a≤5:=by
  intro a ha
  have he:a=0∨a=1∨a=2:=by omega
  rcases he with rfl|rfl|rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2

end M3Graph
#print axioms M3Graph.FastLabelList.fastAxisOne_eq
#print axioms M3Graph.FastLabelList.fastShape_eq

/- SOURCE FastAtomCert -/
namespace M3Graph
namespace FastLabelList
variable {s:Counts} {g:Graph} (L:FastLabelList s g)
def fastAtom : Atom→Bool
  | .shape => L.fastShape
  | .axis k d => L.fastAxisOne k d
  | .plane a c j => !L.fastPlaneAt a c j
  | .double8 a c j k => !(L.fastForcedEight a c j && L.fastForcedEight a c k)
  | a => a.value Ops.bool s (keyEdges s g)
theorem fastAtom_eq (hb:g.bounded s=true) (hs:∀a<3,s.size a≤5) (a:Atom) (ha:a.valid s .high):
    a.value Ops.bool s (keyEdges s g)=L.fastAtom a:=by
  cases a with
  | shape => exact L.fastShape_eq hb hs
  | axis k d => exact L.fastAxisOne_eq hb hs k d
  | plane a c j =>
    obtain ⟨ha',hc,hne⟩:=(mem_orient_iff a c).mp ha.1
    change (!Signal.planeBadAt Ops.bool s (keyEdges s g) a c j)=_
    rw [L.planeBadAt_equiv hb hs a c j ha' hc hne]
    rfl
  | double8 a c j k =>
    obtain ⟨ha',hc,hne⟩:=(mem_orient_iff a c).mp ha.1
    change (!(Signal.forcedEight Ops.bool s (keyEdges s g) a c j && Signal.forcedEight Ops.bool s (keyEdges s g) a c k))=_
    rw [L.forcedEight_equiv hb hs a c j ha' hc hne,L.forcedEight_equiv hb hs a c k ha' hc hne]
    rfl
  | matchOK | forced | outer | excess | outer333 | rect333 => rfl
end FastLabelList

def graphListEq : List Graph→List Graph→Bool
  | [],[]=>true
  | g::gs,h::hs=>(g.ab==h.ab)&&(g.bc==h.bc)&&(g.ca==h.ca)&&graphListEq gs hs
  | _,_=>false

theorem graphListEq_sound (L R:List Graph) (h:graphListEq L R=true):L=R:=by
  induction L generalizing R with
  | nil=>cases R <;>simp [graphListEq] at h ⊢
  | cons g gs ih=>
    cases R with
    | nil=>simp [graphListEq] at h
    | cons h' hs=>
      simp only [graphListEq,Bool.and_eq_true,beq_iff_eq] at h
      obtain ⟨⟨⟨hab,hbc⟩,hca⟩,hh⟩:=h
      have he:g=h':=by cases g;cases h';simp_all
      rw [he,ih hs hh]

structure FastAtomEntry where
  g : Graph
  labels : List Label
  a : Atom

def FastAtomEntry.check (s:Counts) (p:FastAtomEntry):Bool:=
  if hb:p.g.bounded s=true then if hs:s.a≤5∧s.b≤5∧s.c≤5 then
    if he:(p.labels==(baseLabels s p.g++singleCompletion s p.g))=true then if ha:p.a.valid s .high then
      !(FastLabelList.fastAtom ⟨p.labels,(live_slot_labels_eq_all s p.g hb (counts_bound_of_components s hs)).trans (beq_iff_eq.mp he).symm⟩ p.a)
    else false else false else false else false

theorem FastAtomEntry.rejected (s:Counts) (p:FastAtomEntry) (h:FastAtomEntry.check s p=true):acceptKey s (p.g.key s)=false:=by
  unfold FastAtomEntry.check at h
  split at h
  · rename_i hb
    split at h
    · rename_i hs
      split at h
      · rename_i he
        split at h
        · rename_i ha
          let L:FastLabelList s p.g:=⟨p.labels,(live_slot_labels_eq_all s p.g hb (counts_bound_of_components s hs)).trans (beq_iff_eq.mp he).symm⟩
          by_cases hacc:acceptKey s (p.g.key s)=true
          · have hh:=Atom.necessary (Atom.Holds.high s (keyEdges s p.g) hacc) p.a ha
            rw [L.fastAtom_eq hb (counts_bound_of_components s hs) p.a ha] at hh
            change (!L.fastAtom p.a)=true at h
            simp [hh] at h
          · simpa using hacc
        · simp at h
      · simp at h
    · simp at h
  · simp at h

theorem fast_block_cover (s:Counts) (A:List Nat) (Bs:List (List Nat)) (W:List FastAtomEntry)
    (he:W.map FastAtomEntry.g=highWeakBlock s A Bs) (hc:W.all (FastAtomEntry.check s)=true):
    ∀g∈highWeakBlock s A Bs,acceptKey s (g.key s)=false:=by
  intro g hg
  rw [←he] at hg
  obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hg
  exact FastAtomEntry.rejected s p (List.all_eq_true.mp hc p hp)
end M3Graph
#print axioms M3Graph.FastAtomEntry.rejected
#print axioms M3Graph.fast_block_cover
