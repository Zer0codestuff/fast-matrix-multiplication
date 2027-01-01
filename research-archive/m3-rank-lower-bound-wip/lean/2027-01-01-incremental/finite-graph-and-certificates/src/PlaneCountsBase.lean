import PlanePredicates
namespace M3Graph
namespace LiteralIncidence
variable {I:Type*} [Fintype I] [DecidableEq I] {s:Counts} {g:Graph}
variable (L:LiteralIncidence I s g)

def actualCount (p:Label→Bool):Nat:=(L.actualFilter p).card
def actualAny (p:Label→Bool):Bool:=decide (L.actualFilter p).Nonempty

theorem live_pred_exactly (hb:g.bounded s=true) (hs:∀a<3,s.size a≤5) (n:Nat) (p:Label→Bool) (f:Slot→Bool)
    (hf:∀x∈slots s,f x=(Signal.live Ops.bool s (keyEdges s g) x && p x.1)):
    Ops.bool.exactly n (slots s) f=decide (L.actualCount p=n):=by
  rw [Ops.exactly_bool,L.live_pred_count hb hs p f hf]
  rfl

theorem live_pred_ge (hb:g.bounded s=true) (hs:∀a<3,s.size a≤5) (n:Nat) (p:Label→Bool) (f:Slot→Bool)
    (hf:∀x∈slots s,f x=(Signal.live Ops.bool s (keyEdges s g) x && p x.1)):
    Ops.bool.ge n (slots s) f=decide (n≤L.actualCount p):=by
  rw [Ops.ge_bool,L.live_pred_count hb hs p f hf]
  rfl

theorem live_pred_le (hb:g.bounded s=true) (hs:∀a<3,s.size a≤5) (n:Nat) (p:Label→Bool) (f:Slot→Bool)
    (hf:∀x∈slots s,f x=(Signal.live Ops.bool s (keyEdges s g) x && p x.1)):
    Ops.bool.le n (slots s) f=decide (L.actualCount p≤n):=by
  rw [Ops.le_bool,L.live_pred_count hb hs p f hf]
  rfl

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

end LiteralIncidence

def physicalP8Bad {I:Type*} [Fintype I] [DecidableEq I] {s:Counts} {g:Graph}
    (L:LiteralIncidence I s g) (a c j:Nat):Bool:=
  decide (s.size c≥4) || (decide (9≤L.actualCount (fun l=>planePred s g a c j l || needPred L a c j l)) ||
    L.actualAny (fun l=>has s (3-a-c) l && (needPred L a c j l && keyEdges s g (3-a-c) (labAt l (3-a-c)) c j)))

def physicalExtraAxes {I:Type*} [Fintype I] [DecidableEq I] {s:Counts} {g:Graph}
    (L:LiteralIncidence I s g) (a c j n:Nat):Bool:=
  decide (((vertices s a++[absent]).filter fun i=>L.actualAny (fun l=>labAt l a==i && extraPred s g a c j l)).length=n)

def physicalSeven {I:Type*} [Fintype I] [DecidableEq I] {s:Counts} {g:Graph}
    (L:LiteralIncidence I s g) (a c j:Nat):Bool:=
  let X:=L.actualAny (ownXPred s a c j)
  let same:=L.actualAny (fun l=>has s a l && (planeBPred s g a c j l &&
    L.actualAny (fun m=>labAt m a==labAt l a && extraPred s g a c j m)))
  decide (L.actualCount (planePred s g a c j)=7) &&
    ((X && (Signal.bmissCount Ops.bool s (keyEdges s g) a c j 2 &&
      (decide (L.actualCount (extraPred s g a c j)=1) && same))) ||
    (Signal.bmissCount Ops.bool s (keyEdges s g) a c j 1 && (decide (L.actualCount (extraPred s g a c j)=4) &&
      ((X && physicalExtraAxes L a c j 2) || (!X && physicalExtraAxes L a c j 3)))))

def physicalTwoMiss {I:Type*} [Fintype I] [DecidableEq I] {s:Counts} {g:Graph}
    (L:LiteralIncidence I s g) (a c j:Nat):Bool:=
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

namespace LiteralIncidence
variable {I:Type*} [Fintype I] [DecidableEq I] {s:Counts} {g:Graph}
variable (L:LiteralIncidence I s g)

theorem p8bad_equiv (hb:g.bounded s=true) (hs:∀a<3,s.size a≤5) (a c j:Nat) (ha:a<3) (hc:c<3) (hac:a≠c):
    Signal.p8bad Ops.bool s (keyEdges s g) a c j=physicalP8Bad L a c j:=by
  unfold Signal.p8bad physicalP8Bad
  change (Ops.bool.lit (decide (s.size c≥4)) || (Ops.bool.ge 9 (slots s) (fun x=>Signal.inPlane Ops.bool s (keyEdges s g) a c j x || Signal.need Ops.bool s (keyEdges s g) a c j x) || Ops.bool.any (slots s) (fun x=>if has s (3-a-c) x.1 then Signal.need Ops.bool s (keyEdges s g) a c j x && keyEdges s g (3-a-c) (labAt x.1 (3-a-c)) c j else false)))=_
  rw [L.live_pred_ge hb hs 9 (fun l=>planePred s g a c j l || needPred L a c j l) _
    (live_pred_or_eq _ _ _ _ (fun x _=>inPlane_eq s g a c j ha hc hac x) (fun x _=>L.need_eq hb hs a c j ha hc hac x))]
  rw [L.live_pred_any hb hs (fun l=>has s (3-a-c) l && (needPred L a c j l && keyEdges s g (3-a-c) (labAt l (3-a-c)) c j))]
  · cases h:decide (s.size c≥4) <;> rfl
  · intro x hx
    rw [L.need_eq hb hs a c j ha hc hac x]
    cases h:has s (3-a-c) x.1 <;>simp [h,Ops.bool,Bool.and_assoc]

theorem extraAxes_equiv (hb:g.bounded s=true) (hs:∀a<3,s.size a≤5) (a c j n:Nat) (ha:a<3) (hc:c<3) (hac:a≠c):
    Signal.extraAxes Ops.bool s (keyEdges s g) a c j n=physicalExtraAxes L a c j n:=by
  unfold Signal.extraAxes physicalExtraAxes
  rw [Ops.exactly_bool]
  have he:((vertices s a++[absent]).filter (fun i=>Ops.bool.any (slots s) (fun x=>if labAt x.1 a=i then Signal.extra Ops.bool s (keyEdges s g) a c j x else Ops.bool.ff)))=
    ((vertices s a++[absent]).filter (fun i=>L.actualAny (fun l=>labAt l a==i && extraPred s g a c j l))) :=by
    apply List.filter_congr
    intro i hi
    unfold actualAny
    rw [L.live_pred_any hb hs (fun l=>labAt l a==i && extraPred s g a c j l)]
    intro x hx
    rw [extra_eq s g a c j ha hc hac x]
    by_cases he:labAt x.1 a=i <;> simp [he,Ops.bool]
  rw [he]



end LiteralIncidence
end M3Graph
#print axioms M3Graph.LiteralIncidence.p8bad_equiv
#print axioms M3Graph.LiteralIncidence.extraAxes_equiv
