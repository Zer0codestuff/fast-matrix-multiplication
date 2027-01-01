import ChartFrames627
import ChartCrossScales730
/-! Pairwise literal dyad geometry of the exact 627 assigned support. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K]

structure CrossScales627 {T:Tape730 (K:=K)} {D:AxisNormalized627 T} (F:Frames627 T D):Prop where
  A0b0 : VecScale730 (F.A0.b 0) vecJ
  A0b1 : VecScale730 (F.A0.b 1) vec0
  A0d0 : VecScale730 (F.A0.d 0) vec1
  A1b0 : VecScale730 (F.A1.b 0) vecJ
  A1b1 : VecScale730 (F.A1.b 1) vec1
  A1d0 : VecScale730 (F.A1.d 0) vec0
  B0b0 : VecScale730 (F.B0.b 0) p1_627
  B0d0 : VecScale730 (F.B0.d 0) vec0
  B0d1 : VecScale730 (F.B0.d 1) vec2
  B1b0 : VecScale730 (F.B1.b 0) p0_627
  B1d0 : VecScale730 (F.B1.d 0) vec0
  B1d1 : VecScale730 (F.B1.d 1) vec1
  C0b0 : VecScale730 (F.C0.b 0) vec0
  C0b1 : VecScale730 (F.C0.b 1) vec1
  C0d0 : VecScale730 (F.C0.d 0) vec0
  C0d1 : VecScale730 (F.C0.d 1) vec1
  C1b0 : VecScale730 (F.C1.b 0) vec0
  C1d1 : VecScale730 (F.C1.d 1) vec1
  C2b0 : VecScale730 (F.C2.b 0) vec1
  C2d1 : VecScale730 (F.C2.d 1) vec0

theorem crossScales627 {T:Tape730 (K:=K)} {D:AxisNormalized627 T} (F:Frames627 T D):CrossScales627 F:=by
  have hW0:=held_intersection730 (T.W 0) _ _ _ _ (F.A0.dNZ 0) p0_ne627
    frame_vec1_ne730 (F.B1.bNZ 0) (F.A0.hV 0) (F.B1.hU 0)
  have hV0:=held_intersection730 (T.V 0) _ _ _ _ frame_vec0_ne730 (F.A0.bNZ 0)
    (F.C0.dNZ 0) vecJ_ne730 (F.A0.hU 0) (F.C0.hV 0)
  have hV5:=held_intersection730 (T.V 5) _ _ _ _ frame_vec0_ne730 (F.A0.bNZ 1)
    (F.C2.dNZ 1) frame_vec0_ne730 (F.A0.hU 1) (F.C2.hV 1)
  have hW1:=held_intersection730 (T.W 1) _ _ _ _ (F.A1.dNZ 0) p1_ne730
    frame_vec0_ne730 (F.B0.bNZ 0) (F.A1.hV 0) (F.B0.hU 0)
  have hV1:=held_intersection730 (T.V 1) _ _ _ _ frame_vec1_ne730 (F.A1.bNZ 0)
    (F.C0.dNZ 1) vecJ_ne730 (F.A1.hU 0) (F.C0.hV 1)
  have hV4:=held_intersection730 (T.V 4) _ _ _ _ frame_vec1_ne730 (F.A1.bNZ 1)
    (F.C1.dNZ 1) frame_vec1_ne730 (F.A1.hU 1) (F.C1.hV 1)
  have hU1:=held_intersection730 (T.U 1) _ _ _ _ (F.B0.dNZ 0) frame_vec1_ne730
    frame_vec0_ne730 (F.C0.bNZ 1) (F.B0.hV 0) (F.C0.hU 1)
  have hU2:=held_intersection730 (T.U 2) _ _ _ _ (F.B0.dNZ 1) frame_vec1_ne730
    frame_vec2_ne730 (F.C2.bNZ 0) (F.B0.hV 1) (F.C2.hU 0)
  have hU0:=held_intersection730 (T.U 0) _ _ _ _ (F.B1.dNZ 0) frame_vec0_ne730
    frame_vec0_ne730 (F.C0.bNZ 0) (F.B1.hV 0) (F.C0.hU 0)
  have hU3:=held_intersection730 (T.U 3) _ _ _ _ (F.B1.dNZ 1) frame_vec0_ne730
    frame_vec1_ne730 (F.C1.bNZ 0) (F.B1.hV 1) (F.C1.hU 0)
  exact ⟨hV0.2,hV5.2,hW0.1,hV1.2,hV4.2,hW1.1,hW1.2.symm,hU1.1,hU2.1,hW0.2.symm,hU0.1,hU3.1,hU0.2.symm,hU1.2.symm,hV0.1.symm,hV1.1.symm,hU3.2.symm,hV4.1.symm,hU2.2.symm,hV5.1.symm⟩

#print axioms crossScales627
end M3Low627
