import Signal
namespace M3Graph.Signal
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {o : Ops α} {q : Ops γ} {f : α → γ}
variable (h : Ops.Hom o q f) (s : Counts) (e : EdgeVal α)
include h
omit h in private theorem f_ite (p : Prop) [Decidable p] (x y : α) :
    f (if p then x else y) = if p then f x else f y := by split <;> rfl
local notation "E" => (fun a i b j => f (e a i b j))
theorem map_tri (l : Label) : f (tri o e l) = tri q E l := by
  simp only [tri, h.tt,h.ff,h.neg,h.and,h.or,h.map_lit,h.map_all,h.map_any,h.map_implies,h.map_eq,h.map_ge,h.map_le,h.map_exactly,Function.comp_def,f_ite (f := f)]

theorem map_pairLive (l : Label) : f (pairLive o s e l) = pairLive q s E l := by
  simp only [pairLive, h.tt,h.ff,h.neg,h.and,h.or,h.map_lit,h.map_all,h.map_any,h.map_implies,h.map_eq,h.map_ge,h.map_le,h.map_exactly,Function.comp_def,f_ite (f := f), map_tri h]

theorem map_baseLive (l : Label) : f (baseLive o s e l) = baseLive q s E l := by
  simp only [baseLive, h.tt,h.ff,h.neg,h.and,h.or,h.map_lit,h.map_all,h.map_any,h.map_implies,h.map_eq,h.map_ge,h.map_le,h.map_exactly,Function.comp_def,f_ite (f := f), map_tri h, map_pairLive h]

theorem map_live (x : Slot) : f (live o s e x) = live q s E x := by
  simp only [live, h.tt,h.ff,h.neg,h.and,h.or,h.map_lit,h.map_all,h.map_any,h.map_implies,h.map_eq,h.map_ge,h.map_le,h.map_exactly,Function.comp_def,f_ite (f := f), map_tri h, map_pairLive h, map_baseLive h]

theorem map_shape  : f (shape o s e) = shape q s E := by
  simp only [shape, h.tt,h.ff,h.neg,h.and,h.or,h.map_lit,h.map_all,h.map_any,h.map_implies,h.map_eq,h.map_ge,h.map_le,h.map_exactly,Function.comp_def,f_ite (f := f), map_tri h, map_pairLive h, map_baseLive h, map_live h]

theorem map_miss (k i d j : Nat) : f (miss o e k i d j) = miss q E k i d j := by
  simp only [miss, h.tt,h.ff,h.neg,h.and,h.or,h.map_lit,h.map_all,h.map_any,h.map_implies,h.map_eq,h.map_ge,h.map_le,h.map_exactly,Function.comp_def,f_ite (f := f), map_tri h, map_pairLive h, map_baseLive h, map_live h, map_shape h]

theorem map_ann (l : Label) (k d j : Nat) : f (ann o s e l k d j) = ann q s E l k d j := by
  simp only [ann, h.tt,h.ff,h.neg,h.and,h.or,h.map_lit,h.map_all,h.map_any,h.map_implies,h.map_eq,h.map_ge,h.map_le,h.map_exactly,Function.comp_def,f_ite (f := f), map_tri h, map_pairLive h, map_baseLive h, map_live h, map_shape h, map_miss h]

theorem map_annEq (l : Label) (k d i : Nat) : f (annEq o s e l k d i) = annEq q s E l k d i := by
  simp only [annEq, h.tt,h.ff,h.neg,h.and,h.or,h.map_lit,h.map_all,h.map_any,h.map_implies,h.map_eq,h.map_ge,h.map_le,h.map_exactly,Function.comp_def,f_ite (f := f), map_tri h, map_pairLive h, map_baseLive h, map_live h, map_shape h, map_miss h, map_ann h]

theorem map_annPair (l : Label) (k d : Nat) (ij : Nat × Nat) : f (annPair o s e l k d ij) = annPair q s E l k d ij := by
  simp only [annPair, h.tt,h.ff,h.neg,h.and,h.or,h.map_lit,h.map_all,h.map_any,h.map_implies,h.map_eq,h.map_ge,h.map_le,h.map_exactly,Function.comp_def,f_ite (f := f), map_tri h, map_pairLive h, map_baseLive h, map_live h, map_shape h, map_miss h, map_ann h, map_annEq h]

theorem map_slotAnnOK (l : Label) (k d : Nat) : f (slotAnnOK o s e l k d) = slotAnnOK q s E l k d := by
  simp only [slotAnnOK, h.tt,h.ff,h.neg,h.and,h.or,h.map_lit,h.map_all,h.map_any,h.map_implies,h.map_eq,h.map_ge,h.map_le,h.map_exactly,Function.comp_def,f_ite (f := f), map_tri h, map_pairLive h, map_baseLive h, map_live h, map_shape h, map_miss h, map_ann h, map_annEq h, map_annPair h]

theorem map_axisOK  : f (axisOK o s e) = axisOK q s E := by
  simp only [axisOK, h.tt,h.ff,h.neg,h.and,h.or,h.map_lit,h.map_all,h.map_any,h.map_implies,h.map_eq,h.map_ge,h.map_le,h.map_exactly,Function.comp_def,f_ite (f := f), map_tri h, map_pairLive h, map_baseLive h, map_live h, map_shape h, map_miss h, map_ann h, map_annEq h, map_annPair h, map_slotAnnOK h]

theorem map_inPlane (a c j : Nat) (x : Slot) : f (inPlane o s e a c j x) = inPlane q s E a c j x := by
  simp only [inPlane, h.tt,h.ff,h.neg,h.and,h.or,h.map_lit,h.map_all,h.map_any,h.map_implies,h.map_eq,h.map_ge,h.map_le,h.map_exactly,Function.comp_def,f_ite (f := f), map_tri h, map_pairLive h, map_baseLive h, map_live h, map_shape h, map_miss h, map_ann h, map_annEq h, map_annPair h, map_slotAnnOK h, map_axisOK h]

theorem map_ownX (a c j : Nat) (x : Slot) : f (ownX o s e a c j x) = ownX q s E a c j x := by
  simp only [ownX, h.tt,h.ff,h.neg,h.and,h.or,h.map_lit,h.map_all,h.map_any,h.map_implies,h.map_eq,h.map_ge,h.map_le,h.map_exactly,Function.comp_def,f_ite (f := f), map_tri h, map_pairLive h, map_baseLive h, map_live h, map_shape h, map_miss h, map_ann h, map_annEq h, map_annPair h, map_slotAnnOK h, map_axisOK h, map_inPlane h]

theorem map_ownZ (a c j : Nat) (x : Slot) : f (ownZ o s e a c j x) = ownZ q s E a c j x := by
  simp only [ownZ, h.tt,h.ff,h.neg,h.and,h.or,h.map_lit,h.map_all,h.map_any,h.map_implies,h.map_eq,h.map_ge,h.map_le,h.map_exactly,Function.comp_def,f_ite (f := f), map_tri h, map_pairLive h, map_baseLive h, map_live h, map_shape h, map_miss h, map_ann h, map_annEq h, map_annPair h, map_slotAnnOK h, map_axisOK h, map_inPlane h, map_ownX h]

theorem map_bmiss (a c j : Nat) (x : Slot) : f (bmiss o s e a c j x) = bmiss q s E a c j x := by
  simp only [bmiss, h.tt,h.ff,h.neg,h.and,h.or,h.map_lit,h.map_all,h.map_any,h.map_implies,h.map_eq,h.map_ge,h.map_le,h.map_exactly,Function.comp_def,f_ite (f := f), map_tri h, map_pairLive h, map_baseLive h, map_live h, map_shape h, map_miss h, map_ann h, map_annEq h, map_annPair h, map_slotAnnOK h, map_axisOK h, map_inPlane h, map_ownX h, map_ownZ h]

theorem map_planeB (a c j : Nat) (x : Slot) : f (planeB o s e a c j x) = planeB q s E a c j x := by
  simp only [planeB, h.tt,h.ff,h.neg,h.and,h.or,h.map_lit,h.map_all,h.map_any,h.map_implies,h.map_eq,h.map_ge,h.map_le,h.map_exactly,Function.comp_def,f_ite (f := f), map_tri h, map_pairLive h, map_baseLive h, map_live h, map_shape h, map_miss h, map_ann h, map_annEq h, map_annPair h, map_slotAnnOK h, map_axisOK h, map_inPlane h, map_ownX h, map_ownZ h, map_bmiss h]

theorem map_extra (a c j : Nat) (x : Slot) : f (extra o s e a c j x) = extra q s E a c j x := by
  simp only [extra, h.tt,h.ff,h.neg,h.and,h.or,h.map_lit,h.map_all,h.map_any,h.map_implies,h.map_eq,h.map_ge,h.map_le,h.map_exactly,Function.comp_def,f_ite (f := f), map_tri h, map_pairLive h, map_baseLive h, map_live h, map_shape h, map_miss h, map_ann h, map_annEq h, map_annPair h, map_slotAnnOK h, map_axisOK h, map_inPlane h, map_ownX h, map_ownZ h, map_bmiss h, map_planeB h]

theorem map_need (a c j : Nat) (x : Slot) : f (need o s e a c j x) = need q s E a c j x := by
  simp only [need, h.tt,h.ff,h.neg,h.and,h.or,h.map_lit,h.map_all,h.map_any,h.map_implies,h.map_eq,h.map_ge,h.map_le,h.map_exactly,Function.comp_def,f_ite (f := f), map_tri h, map_pairLive h, map_baseLive h, map_live h, map_shape h, map_miss h, map_ann h, map_annEq h, map_annPair h, map_slotAnnOK h, map_axisOK h, map_inPlane h, map_ownX h, map_ownZ h, map_bmiss h, map_planeB h, map_extra h]

theorem map_p8bad (a c j : Nat) : f (p8bad o s e a c j) = p8bad q s E a c j := by
  simp only [p8bad, h.tt,h.ff,h.neg,h.and,h.or,h.map_lit,h.map_all,h.map_any,h.map_implies,h.map_eq,h.map_ge,h.map_le,h.map_exactly,Function.comp_def,f_ite (f := f), map_tri h, map_pairLive h, map_baseLive h, map_live h, map_shape h, map_miss h, map_ann h, map_annEq h, map_annPair h, map_slotAnnOK h, map_axisOK h, map_inPlane h, map_ownX h, map_ownZ h, map_bmiss h, map_planeB h, map_extra h, map_need h]

theorem map_extraAxes (a c j n : Nat) : f (extraAxes o s e a c j n) = extraAxes q s E a c j n := by
  simp only [extraAxes, h.tt,h.ff,h.neg,h.and,h.or,h.map_lit,h.map_all,h.map_any,h.map_implies,h.map_eq,h.map_ge,h.map_le,h.map_exactly,Function.comp_def,f_ite (f := f), map_tri h, map_pairLive h, map_baseLive h, map_live h, map_shape h, map_miss h, map_ann h, map_annEq h, map_annPair h, map_slotAnnOK h, map_axisOK h, map_inPlane h, map_ownX h, map_ownZ h, map_bmiss h, map_planeB h, map_extra h, map_need h, map_p8bad h]

theorem map_bmissCount (a c j n : Nat) : f (bmissCount o s e a c j n) = bmissCount q s E a c j n := by
  simp only [bmissCount, h.tt,h.ff,h.neg,h.and,h.or,h.map_lit,h.map_all,h.map_any,h.map_implies,h.map_eq,h.map_ge,h.map_le,h.map_exactly,Function.comp_def,f_ite (f := f), map_tri h, map_pairLive h, map_baseLive h, map_live h, map_shape h, map_miss h, map_ann h, map_annEq h, map_annPair h, map_slotAnnOK h, map_axisOK h, map_inPlane h, map_ownX h, map_ownZ h, map_bmiss h, map_planeB h, map_extra h, map_need h, map_p8bad h, map_extraAxes h]

theorem map_seven (a c j : Nat) : f (seven o s e a c j) = seven q s E a c j := by
  simp only [seven, h.tt,h.ff,h.neg,h.and,h.or,h.map_lit,h.map_all,h.map_any,h.map_implies,h.map_eq,h.map_ge,h.map_le,h.map_exactly,Function.comp_def,f_ite (f := f), map_tri h, map_pairLive h, map_baseLive h, map_live h, map_shape h, map_miss h, map_ann h, map_annEq h, map_annPair h, map_slotAnnOK h, map_axisOK h, map_inPlane h, map_ownX h, map_ownZ h, map_bmiss h, map_planeB h, map_extra h, map_need h, map_p8bad h, map_extraAxes h, map_bmissCount h]

theorem map_twoMiss (a c j : Nat) : f (twoMiss o s e a c j) = twoMiss q s E a c j := by
  simp only [twoMiss, h.tt,h.ff,h.neg,h.and,h.or,h.map_lit,h.map_all,h.map_any,h.map_implies,h.map_eq,h.map_ge,h.map_le,h.map_exactly,Function.comp_def,f_ite (f := f), map_tri h, map_pairLive h, map_baseLive h, map_live h, map_shape h, map_miss h, map_ann h, map_annEq h, map_annPair h, map_slotAnnOK h, map_axisOK h, map_inPlane h, map_ownX h, map_ownZ h, map_bmiss h, map_planeB h, map_extra h, map_need h, map_p8bad h, map_extraAxes h, map_bmissCount h, map_seven h]

theorem map_planeBadAt (a c j : Nat) : f (planeBadAt o s e a c j) = planeBadAt q s E a c j := by
  simp only [planeBadAt, h.tt,h.ff,h.neg,h.and,h.or,h.map_lit,h.map_all,h.map_any,h.map_implies,h.map_eq,h.map_ge,h.map_le,h.map_exactly,Function.comp_def,f_ite (f := f), map_tri h, map_pairLive h, map_baseLive h, map_live h, map_shape h, map_miss h, map_ann h, map_annEq h, map_annPair h, map_slotAnnOK h, map_axisOK h, map_inPlane h, map_ownX h, map_ownZ h, map_bmiss h, map_planeB h, map_extra h, map_need h, map_p8bad h, map_extraAxes h, map_bmissCount h, map_seven h, map_twoMiss h]

theorem map_forcedEight (a c j : Nat) : f (forcedEight o s e a c j) = forcedEight q s E a c j := by
  simp only [forcedEight, h.tt,h.ff,h.neg,h.and,h.or,h.map_lit,h.map_all,h.map_any,h.map_implies,h.map_eq,h.map_ge,h.map_le,h.map_exactly,Function.comp_def,f_ite (f := f), map_tri h, map_pairLive h, map_baseLive h, map_live h, map_shape h, map_miss h, map_ann h, map_annEq h, map_annPair h, map_slotAnnOK h, map_axisOK h, map_inPlane h, map_ownX h, map_ownZ h, map_bmiss h, map_planeB h, map_extra h, map_need h, map_p8bad h, map_extraAxes h, map_bmissCount h, map_seven h, map_twoMiss h, map_planeBadAt h]

theorem map_planeBad  : f (planeBad o s e) = planeBad q s E := by
  simp only [planeBad, h.tt,h.ff,h.neg,h.and,h.or,h.map_lit,h.map_all,h.map_any,h.map_implies,h.map_eq,h.map_ge,h.map_le,h.map_exactly,Function.comp_def,f_ite (f := f), map_tri h, map_pairLive h, map_baseLive h, map_live h, map_shape h, map_miss h, map_ann h, map_annEq h, map_annPair h, map_slotAnnOK h, map_axisOK h, map_inPlane h, map_ownX h, map_ownZ h, map_bmiss h, map_planeB h, map_extra h, map_need h, map_p8bad h, map_extraAxes h, map_bmissCount h, map_seven h, map_twoMiss h, map_planeBadAt h, map_forcedEight h]

theorem map_accept  : f (accept o s e) = accept q s E := by
  simp only [accept, h.tt,h.ff,h.neg,h.and,h.or,h.map_lit,h.map_all,h.map_any,h.map_implies,h.map_eq,h.map_ge,h.map_le,h.map_exactly,Function.comp_def,f_ite (f := f), map_tri h, map_pairLive h, map_baseLive h, map_live h, map_shape h, map_miss h, map_ann h, map_annEq h, map_annPair h, map_slotAnnOK h, map_axisOK h, map_inPlane h, map_ownX h, map_ownZ h, map_bmiss h, map_planeB h, map_extra h, map_need h, map_p8bad h, map_extraAxes h, map_bmissCount h, map_seven h, map_twoMiss h, map_planeBadAt h, map_forcedEight h, map_planeBad h]

end M3Graph.Signal
