import PlaneCountsBase

/- SOURCE PlaneCountsSeven -/
namespace M3Graph
namespace LiteralIncidence
variable {I:Type*} [Fintype I] [DecidableEq I] {s:Counts} {g:Graph}
variable (L:LiteralIncidence I s g)
theorem seven_equiv (hb:g.bounded s=true) (hs:∀a<3,s.size a≤5) (a c j:Nat) (ha:a<3) (hc:c<3) (hac:a≠c):
    Signal.seven Ops.bool s (keyEdges s g) a c j=physicalSeven L a c j:=by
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
  unfold Signal.seven physicalSeven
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
  rfl


end LiteralIncidence
end M3Graph
#print axioms M3Graph.LiteralIncidence.seven_equiv

/- SOURCE PlaneCountsTwo -/
namespace M3Graph
namespace LiteralIncidence
variable {I:Type*} [Fintype I] [DecidableEq I] {s:Counts} {g:Graph}
variable (L:LiteralIncidence I s g)
theorem twoMiss_equiv (hb:g.bounded s=true) (hs:∀a<3,s.size a≤5) (a c j:Nat) (ha:a<3) (hc:c<3) (hac:a≠c):
    Signal.twoMiss Ops.bool s (keyEdges s g) a c j=physicalTwoMiss L a c j:=by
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
  unfold Signal.twoMiss physicalTwoMiss
  dsimp only
  rw [L.live_pred_ge hb hs 6 (planePred s g a c j) _ (fun x _=>inPlane_eq s g a c j ha hc hac x)]
  rw [L.live_pred_le hb hs 7 (planePred s g a c j) _ (fun x _=>inPlane_eq s g a c j ha hc hac x)]
  rw [L.live_pred_exactly hb hs 1 (ownZPred s a c j) _ (fun x _=>ownZ_eq s g a c j x)]
  rw [hOuter]
  rfl

end LiteralIncidence
end M3Graph
#print axioms M3Graph.LiteralIncidence.twoMiss_equiv

/- SOURCE PlaneCounts -/


/- SOURCE PlaneAcceptTransfer -/
namespace M3Graph

/-- The concrete cardinality and incidence obligations of the plane filter.
They refer to literal tape labels, not to an enumerator result. -/
structure PlaneWitness {I:Type*} [Fintype I] [DecidableEq I] {s:Counts} {g:Graph}
    (L:LiteralIncidence I s g) where
  cap:∀a c,a<3→c<3→a≠c→∀j<s.size c,L.actualCount (planePred s g a c j)≤8
  bad8:∀a c,a<3→c<3→a≠c→∀j<s.size c,physicalP8Bad L a c j=true→L.actualCount (planePred s g a c j)≠8
  seven:∀a c,a<3→c<3→a≠c→∀j<s.size c,physicalP8Bad L a c j=true→physicalSeven L a c j=false
  twoMiss:∀a c,a<3→c<3→a≠c→∀j<s.size c,physicalP8Bad L a c j=true→physicalTwoMiss L a c j=false
  doubleEight:∀a c,a<3→c<3→a≠c→s.size a=2→∀i<s.size c,∀j<s.size c,i≠j→
    physicalSeven L a c i=true→L.actualCount (needPred L a c i)=1→
    physicalSeven L a c j=true→L.actualCount (needPred L a c j)≠1

namespace LiteralIncidence
variable {I:Type*} [Fintype I] [DecidableEq I] {s:Counts} {g:Graph}
variable (L:LiteralIncidence I s g)

theorem planeBadAt_equiv (hb:g.bounded s=true) (hs:∀a<3,s.size a≤5) (a c j:Nat) (ha:a<3) (hc:c<3) (hac:a≠c):
    Signal.planeBadAt Ops.bool s (keyEdges s g) a c j=
    (decide (9≤L.actualCount (planePred s g a c j)) || (physicalP8Bad L a c j &&
      (decide (L.actualCount (planePred s g a c j)=8) || (physicalSeven L a c j || physicalTwoMiss L a c j)))):=by
  unfold Signal.planeBadAt
  rw [L.live_pred_ge hb hs 9 (planePred s g a c j) _ (fun x _=>inPlane_eq s g a c j ha hc hac x),
    L.live_pred_exactly hb hs 8 (planePred s g a c j) _ (fun x _=>inPlane_eq s g a c j ha hc hac x),
    L.p8bad_equiv hb hs a c j ha hc hac,L.seven_equiv hb hs a c j ha hc hac,L.twoMiss_equiv hb hs a c j ha hc hac]
  rfl

theorem forcedEight_equiv (hb:g.bounded s=true) (hs:∀a<3,s.size a≤5) (a c j:Nat) (ha:a<3) (hc:c<3) (hac:a≠c):
    Signal.forcedEight Ops.bool s (keyEdges s g) a c j=
    (physicalSeven L a c j && decide (L.actualCount (needPred L a c j)=1)):=by
  unfold Signal.forcedEight
  rw [L.seven_equiv hb hs a c j ha hc hac,L.live_pred_exactly hb hs 1 (needPred L a c j) _ (fun x _=>L.need_eq hb hs a c j ha hc hac x)]
  rfl
end LiteralIncidence

namespace PlaneWitness
variable {I:Type*} [Fintype I] [DecidableEq I] {s:Counts} {g:Graph} {L:LiteralIncidence I s g}

theorem badAt_false (W:PlaneWitness L) (hb:g.bounded s=true) (hs:∀a<3,s.size a≤5)
    (a c j:Nat) (ha:a<3) (hc:c<3) (hac:a≠c) (hj:j<s.size c):Signal.planeBadAt Ops.bool s (keyEdges s g) a c j=false:=by
  rw [L.planeBadAt_equiv hb hs a c j ha hc hac]
  have hcap:=W.cap a c ha hc hac j hj
  have hn:¬9≤L.actualCount (planePred s g a c j):=by omega
  by_cases hbad:physicalP8Bad L a c j=true
  · simp [hn,hbad,W.bad8 a c ha hc hac j hj hbad,W.seven a c ha hc hac j hj hbad,W.twoMiss a c ha hc hac j hj hbad]
  · simp [hn,hbad]

theorem double_false (W:PlaneWitness L) (hb:g.bounded s=true) (hs:∀a<3,s.size a≤5)
    (a c i j:Nat) (ha:a<3) (hc:c<3) (hac:a≠c) (ha2:s.size a=2) (hi:i<s.size c) (hj:j<s.size c) (hij:i≠j):
    (Signal.forcedEight Ops.bool s (keyEdges s g) a c i && Signal.forcedEight Ops.bool s (keyEdges s g) a c j)=false:=by
  rw [L.forcedEight_equiv hb hs a c i ha hc hac,L.forcedEight_equiv hb hs a c j ha hc hac]
  by_contra hn
  have ht:((physicalSeven L a c i && decide (L.actualCount (needPred L a c i)=1)) &&
    (physicalSeven L a c j && decide (L.actualCount (needPred L a c j)=1)))=true:=by
    cases he:((physicalSeven L a c i && decide (L.actualCount (needPred L a c i)=1)) && (physicalSeven L a c j && decide (L.actualCount (needPred L a c j)=1))) <;> simp_all
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ht
  exact W.doubleEight a c ha hc hac ha2 i hi j hj hij ht.1.1 ht.1.2 ht.2.1 ht.2.2

theorem planeBad_false (W:PlaneWitness L) (hb:g.bounded s=true) (hs:∀a<3,s.size a≤5):Signal.planeBad Ops.bool s (keyEdges s g)=false:=by
  unfold Signal.planeBad
  change (Ops.bool.any orient _ || Ops.bool.any orient _)=false
  simp only [Bool.or_eq_false_iff]
  constructor
  · rw [Ops.any_bool,List.any_eq_false]
    intro ac hac
    obtain ⟨ha,hc,hne⟩:=(mem_orient_iff ac.1 ac.2).mp hac
    intro ht
    rw [Ops.any_bool] at ht
    obtain ⟨j,hj,hjt⟩:=List.any_eq_true.mp ht
    rw [W.badAt_false hb hs ac.1 ac.2 j ha hc hne (List.mem_range.mp hj)] at hjt
    contradiction
  · rw [Ops.any_bool,List.any_eq_false]
    intro ac hac
    obtain ⟨ha,hc,hne⟩:=(mem_orient_iff ac.1 ac.2).mp hac
    by_cases h2:s.size ac.1=2
    · simp only [h2,beq_self_eq_true,ite_true,Ops.any_bool,List.any_eq_false]
      intro ht
      obtain ⟨jk,hjk,hjt⟩:=List.any_eq_true.mp ht
      obtain ⟨hj,hk,hlt⟩:=(mem_choose2_iff (vertices s ac.2) jk.1 jk.2).mp hjk
      change (Signal.forcedEight Ops.bool s (keyEdges s g) ac.1 ac.2 jk.1 && Signal.forcedEight Ops.bool s (keyEdges s g) ac.1 ac.2 jk.2)=true at hjt
      rw [W.double_false hb hs ac.1 ac.2 jk.1 jk.2 ha hc hne h2 (List.mem_range.mp hj) (List.mem_range.mp hk) (Nat.ne_of_lt hlt)] at hjt
      contradiction
    · simp [h2,Ops.bool]

theorem accept_true (W:PlaneWitness L) (hb:g.bounded s=true) (hs:∀a<3,s.size a≤5) (hI:Fintype.card I≤21) (AX:AxisWitness L):
    acceptKey s (g.key s)=true:=by
  change Signal.accept Ops.bool s (keyEdges s g)=true
  unfold Signal.accept
  change (Signal.shape Ops.bool s (keyEdges s g) && (Signal.axisOK Ops.bool s (keyEdges s g) && !(Signal.planeBad Ops.bool s (keyEdges s g))))=true
  rw [L.signal_shape_true hb hs hI,AX.axisOK_true hb hs,W.planeBad_false hb hs]
  rfl
end PlaneWitness
end M3Graph

#print axioms M3Graph.PlaneWitness.accept_true
