import CHigh222Proof01
import CHigh222Proof02
import CHigh222Proof04

/-! Canonical source body: HighSaturated -/

/-! A saturated physical W-column plane contains exactly eight of the
11 assigned labels. Together with its disjoint station triple it is
all assigned labels, so both extracted splits have the identical
ten exterior unknown labels. -/
open scoped Matrix BigOperators
namespace M3High222
open M3Graph M3Foundation M3Conductor M3Native M3Atoms M3SharpPlane M3PlaneFilter M3Integration
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I] [DecidableEq K]
variable {F:StationFamilies I ns222} {k d:Nat}

noncomputable def assignedLabels (F:StationFamilies I ns222):Finset I:=by
  classical
  exact Finset.univ.filter (fun i=>assigned ns222 (F.label i)=true)

theorem assigned_card (F:StationFamilies I ns222)
    (h:(baseLabels ns222 F.graph++singleCompletion ns222 F.graph).length=11):
    (assignedLabels F).card=11:=by
  classical
  have he:=((F.literal sizes222).completeLabelPerm sizes222).length_eq
  rw [h] at he
  have hset:(Finset.univ.filter (fun x:I=>assigned ns222 ((F.literal sizes222).label x)=true))=assignedLabels F:=by
    ext x; simp only [assignedLabels,Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  unfold LiteralIncidence.actualAssignedList at he
  rw [List.length_map,Finset.length_toList,hset] at he
  exact he.symm

theorem station_assigned (F:StationFamilies I ns222) (d j:Nat) (hd:d<3) (hj:j<ns222.size d)
    (i:I) (hi:i∈F.supports d j):i∈assignedLabels F:=by
  classical
  have hl:labAt (F.label i) d=j:=(F.label_mem sizes222 d j i hd hj).mpr hi
  have hasa:has ns222 d (F.label i)=true:=by simp [has,hl,hj]
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  have he:d=0∨d=1∨d=2:=by omega
  rcases he with rfl|rfl|rfl <;>simp [assigned,hasa]

theorem plane8_actual (C:HighFrame (K:=K) F k d) (hI:Fintype.card I≤21) (j:Fin (ns222.size d))
    (hcond:planeEightKnown F.graph k d j=true∨planeEightForced F.graph k d j=true):
    (C.fr.Wplane j).card=8 ∧ ∀i∈C.fr.Wplane j,i∈assignedLabels F:=by
  classical
  let fr:=C.fr
  let L:=F.literal sizes222
  have ha:=fr.other_lt;have hd:=fr.hd;have hne:=fr.other_ne_d
  rcases hcond with hknown|hforced
  · have hcount:=L.live_pred_exactly F.graph_bounded sizes222 8 (planePred ns222 F.graph (3-k-d) d j) _
      (fun x _=>inPlane_eq ns222 F.graph (3-k-d) d j ha hd hne x)
    change (planeEightKnown F.graph k d j)=_ at hcount
    rw [hknown] at hcount
    have hP8:L.actualCount (planePred ns222 F.graph (3-k-d) d j)=8:=of_decide_eq_true hcount.symm
    have hsub:=fr.literal_plane_subset sizes222 j
    have hc:=Finset.card_le_card hsub
    change L.actualCount (planePred ns222 F.graph (3-k-d) d j)≤(fr.Wplane j).card at hc
    have hcap:=fr.Wplane_card hI j
    have h8:(fr.Wplane j).card=8:=by omega
    have he:L.actualFilter (planePred ns222 F.graph (3-k-d) d j)=fr.Wplane j:=
      Finset.eq_of_subset_of_card_le hsub (by rw [h8];exact hP8.ge)
    refine ⟨h8,?_⟩
    intro i hi
    rw [←he] at hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩
  · have hf:=L.forcedEight_equiv F.graph_bounded sizes222 (3-k-d) d j ha hd hne
    change planeEightForced F.graph k d j=_ at hf
    rw [hforced] at hf
    have he:=Bool.and_eq_true_iff.mp hf.symm
    have hneed:=of_decide_eq_true he.2
    have hno:=fr.seven_no_exact_all hI sizes222 j C.coverA C.coverB he.1
    obtain ⟨h8,hass⟩:=fr.forced_eight_all_assigned hI sizes222 j he.1 hneed hno
    exact ⟨h8,fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,hass i hi⟩⟩

theorem plane_station_partition (C:HighFrame (K:=K) F k d) (j:Fin (ns222.size d))
    (hA:(assignedLabels F).card=11) (h8:(C.fr.Wplane j).card=8)
    (has:∀i∈C.fr.Wplane j,i∈assignedLabels F):
    C.fr.Wplane j∪F.supports d j=assignedLabels F:=by
  classical
  let fr:=C.fr
  have hD:=fr.d_facts j
  have hdis:Disjoint (fr.Wplane j) (F.supports d j):=by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have hw: wRow fr.T (fr.drow j) i=0:=(fr.Wplane_mem i j).mp hi
    have hn:fr.T.gamma (Matrix.vecMulVec (fr.dcol j) (fr.drow j)) i≠0:=by
      have he:i∈activeSlice fr.T (Matrix.vecMulVec (fr.dcol j) (fr.drow j)):=hD.2.2.symm ▸ hj
      simpa only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and] using he
    exact hn (by rw [gamma_outer_wRow,hw,zero_dotProduct])
  have hc:(F.supports d j).card=3:=F.size3 d j fr.hd j.isLt
  have hsub:fr.Wplane j∪F.supports d j⊆assignedLabels F:=
    Finset.union_subset has (fun i hi=>station_assigned F d j fr.hd j.isLt i hi)
  apply Finset.eq_of_subset_of_card_le hsub
  rw [Finset.card_union_of_disjoint hdis,h8,hc,hA]

noncomputable def highSplit (C:HighFrame (K:=K) F k d) (hI:Fintype.card I=21)
    (j:Fin (ns222.size d)) (h8:(C.fr.Wplane j).card=8):
    TwinPlaneSplit C.fr.T (C.fr.dcol j) (C.fr.drow j) (C.fr.Wplane j):=by
  classical
  let fr:=C.fr
  have hD:=fr.d_facts j
  have h3:(activeSlice fr.T (Matrix.vecMulVec (fr.dcol j) (fr.drow j))).card=3:=by
    rw [hD.2.2];exact F.size3 d j fr.hd j.isLt
  exact Classical.choice (saturated_W_plane8_full_split fr.minimal (by simp) (by simp) (by simp) hI
    (exact_plane_capacity8 fr.minimal.1.rotate.rotate (by omega))
    (exact_point_capacity3 fr.minimal.1.reverse.rotate (by omega))
    (exact_fullrow_four_capacity fr.minimal.1 (by omega))
    (fr.dcol j) (fr.drow j) hD.1 hD.2.1 h3 (fr.Wplane j) h8
    (fun i hi=>(fr.Wplane_mem i j).mp hi))

theorem highSplit_exterior (C:HighFrame (K:=K) F k d) (j:Fin (ns222.size d))
    (hI:Fintype.card I=21) (h8:(C.fr.Wplane j).card=8)
    (hpart:C.fr.Wplane j∪F.supports d j=assignedLabels F) (i:I):
    i∈(highSplit C hI j h8).group 0∪(highSplit C hI j h8).group 1↔i∉assignedLabels F:=by
  rw [(highSplit C hI j h8).exterior i,(C.fr.d_facts j).2.2,←hpart,Finset.mem_union,not_or]

#print axioms plane8_actual
#print axioms plane_station_partition
#print axioms highSplit
#print axioms highSplit_exterior
end M3High222
