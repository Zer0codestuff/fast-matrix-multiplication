import AxisTransfer
namespace M3Graph
namespace LiteralIncidence
variable {I:Type*} [Fintype I] [DecidableEq I] {s:Counts} {g:Graph}
variable (L:LiteralIncidence I s g)

def actualFilter (p:Label→Bool):Finset I:=Finset.univ.filter (fun x:I=>assigned s (L.label x)=true ∧ p (L.label x)=true)

theorem live_pred_count (hb:g.bounded s=true) (hs:∀a<3,s.size a≤5) (p:Label→Bool) (f:Slot→Bool)
    (hf:∀x∈slots s,f x=(Signal.live Ops.bool s (keyEdges s g) x && p x.1)):
    ((slots s).filter f).length=(L.actualFilter p).card:=by
  unfold actualFilter
  rw [←L.live_filter_count_finset hb hs p]
  congr 1
  apply List.filter_congr
  exact hf

theorem live_pred_any (hb:g.bounded s=true) (hs:∀a<3,s.size a≤5) (p:Label→Bool) (f:Slot→Bool)
    (hf:∀x∈slots s,f x=(Signal.live Ops.bool s (keyEdges s g) x && p x.1)):
    Ops.bool.any (slots s) f=decide (L.actualFilter p).Nonempty:=by
  rw [Ops.any_bool]
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨x,hx,hfx⟩
    rw [hf x hx] at hfx
    simp only [Bool.and_eq_true] at hfx
    obtain ⟨hl,hp⟩:=hfx
    obtain ⟨y,hy,he⟩:=L.actualAssigned_mem x.1 (L.live_mem_transfer hb hs x hx hl)
    exact ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy,he.symm ▸ hp⟩⟩
  · intro hn
    obtain ⟨y,hy⟩:=hn
    have hyp:assigned s (L.label y)=true ∧ p (L.label y)=true:=(Finset.mem_filter.mp hy).2
    have hm:L.label y∈L.actualAssignedList:=by
      unfold actualAssignedList
      exact List.mem_map.mpr ⟨y,Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hyp.1⟩),rfl⟩
    have hp: L.label y∈(((slots s).filter (Signal.live Ops.bool s (keyEdges s g))).map Prod.fst):=(L.live_slot_perm hb hs).mem_iff.mpr hm
    obtain ⟨x,hx,he⟩:=List.mem_map.mp hp
    have hx':=List.mem_filter.mp hx
    exact ⟨x,hx'.1,by rw [hf x hx'.1,hx'.2,he,hyp.2];rfl⟩

end LiteralIncidence

def planePred (s:Counts) (g:Graph) (a c j:Nat) (l:Label):Bool:=
  annTest s g l (3-a-c) c j
def ownXPred (s:Counts) (a c j:Nat) (l:Label):Bool:=labAt l c==j && !(has s a l)
def ownZPred (s:Counts) (a c j:Nat) (l:Label):Bool:=labAt l c==j && has s a l
def bmissPred (s:Counts) (g:Graph) (a c j:Nat) (l:Label):Bool:=
  if has s (3-a-c) l then !(keyEdges s g (3-a-c) (labAt l (3-a-c)) c j) else false
def planeBPred (s:Counts) (g:Graph) (a c j:Nat) (l:Label):Bool:=planePred s g a c j l && bmissPred s g a c j l
def extraPred (s:Counts) (g:Graph) (a c j:Nat) (l:Label):Bool:=planePred s g a c j l && !(bmissPred s g a c j l)
def needPred {I:Type*} [Fintype I] [DecidableEq I] {s:Counts} {g:Graph}
    (L:LiteralIncidence I s g) (a c j:Nat) (l:Label):Bool:=
  (labAt l c != j) && !(planePred s g a c j l) &&
    (has s c l || (has s a l && decide (L.actualFilter (ownZPred s a c j)).Nonempty))

theorem inPlane_eq (s:Counts) (g:Graph) (a c j:Nat) (ha:a<3) (hc:c<3) (hac:a≠c) (x:Slot):
    Signal.inPlane Ops.bool s (keyEdges s g) a c j x=
      (Signal.live Ops.bool s (keyEdges s g) x && planePred s g a c j x.1):=by
  have he:3-(3-a-c)-c=a:=by omega
  unfold Signal.inPlane planePred annTest Signal.ann
  simp only [he]
  rfl

theorem ownX_eq (s:Counts) (g:Graph) (a c j:Nat) (x:Slot):
    Signal.ownX Ops.bool s (keyEdges s g) a c j x=
      (Signal.live Ops.bool s (keyEdges s g) x && ownXPred s a c j x.1):=by
  unfold Signal.ownX ownXPred
  cases h:labAt x.1 c==j && !(has s a x.1) <;> simp [h,Ops.bool]

theorem ownZ_eq (s:Counts) (g:Graph) (a c j:Nat) (x:Slot):
    Signal.ownZ Ops.bool s (keyEdges s g) a c j x=
      (Signal.live Ops.bool s (keyEdges s g) x && ownZPred s a c j x.1):=by
  unfold Signal.ownZ ownZPred
  cases h:labAt x.1 c==j && has s a x.1 <;> simp [h,Ops.bool]

theorem bmiss_eq (s:Counts) (g:Graph) (a c j:Nat) (x:Slot):
    Signal.bmiss Ops.bool s (keyEdges s g) a c j x=bmissPred s g a c j x.1:=rfl

theorem planeB_eq (s:Counts) (g:Graph) (a c j:Nat) (ha:a<3) (hc:c<3) (hac:a≠c) (x:Slot):
    Signal.planeB Ops.bool s (keyEdges s g) a c j x=
      (Signal.live Ops.bool s (keyEdges s g) x && planeBPred s g a c j x.1):=by
  unfold Signal.planeB planeBPred
  rw [inPlane_eq s g a c j ha hc hac x,bmiss_eq]
  exact Bool.and_assoc _ _ _

theorem extra_eq (s:Counts) (g:Graph) (a c j:Nat) (ha:a<3) (hc:c<3) (hac:a≠c) (x:Slot):
    Signal.extra Ops.bool s (keyEdges s g) a c j x=
      (Signal.live Ops.bool s (keyEdges s g) x && extraPred s g a c j x.1):=by
  unfold Signal.extra extraPred
  rw [inPlane_eq s g a c j ha hc hac x,bmiss_eq]
  exact Bool.and_assoc _ _ _

namespace LiteralIncidence
variable {I:Type*} [Fintype I] [DecidableEq I] {s:Counts} {g:Graph}
variable (L:LiteralIncidence I s g)

theorem need_eq (hb:g.bounded s=true) (hs:∀a<3,s.size a≤5) (a c j:Nat) (ha:a<3) (hc:c<3) (hac:a≠c) (x:Slot):
    Signal.need Ops.bool s (keyEdges s g) a c j x=
      (Signal.live Ops.bool s (keyEdges s g) x && needPred L a c j x.1):=by
  unfold Signal.need needPred
  rw [inPlane_eq s g a c j ha hc hac x]
  rw [L.live_pred_any hb hs (ownZPred s a c j) _ (fun y _=>ownZ_eq s g a c j y)]
  cases h0:labAt x.1 c==j <;> cases h1:has s c x.1 <;> cases h2:has s a x.1 <;>
    cases h3:Signal.live Ops.bool s (keyEdges s g) x <;> cases h4:planePred s g a c j x.1 <;>
    simp [Ops.bool,Ops.lit,bne,h0,h1,h2,h3,h4]

end LiteralIncidence
end M3Graph
