import ChartFrames730
/-! Pairwise intersections of actual held factors fix all literal
directions shared between two stations. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K]

theorem held_intersection730 (M:Mat3 (K:=K)) (a b c d:Vec3 K)
    (ha:a≠0) (hb:b≠0) (hc:c≠0) (hd:d≠0)
    (h1:M=Matrix.vecMulVec a b) (h2:M=Matrix.vecMulVec c d):
    VecScale730 a c∧VecScale730 b d:=
  ⟨outer_left_scale730 _ _ _ _ ha hb hc hd (h1.symm.trans h2),
    outer_right_scale730 _ _ _ _ ha hb hc hd (h1.symm.trans h2)⟩

structure CrossScales730 {T:Tape730 (K:=K)} {D:AxisNormalized730 T} (F:Frames730 T D):Prop where
  A0b0 : VecScale730 (F.A0.b 0) vec0
  A0b1 : VecScale730 (F.A0.b 1) vec1
  A0d0 : VecScale730 (F.A0.d 0) vec0
  A0d1 : VecScale730 (F.A0.d 1) vec1
  A0d2 : VecScale730 (F.A0.d 2) vec2
  A1b0 : VecScale730 (F.A1.b 0) vecJ
  A1b1 : VecScale730 (F.A1.b 1) vec1
  A1d0 : VecScale730 (F.A1.d 0) vec0
  B0b0 : VecScale730 (F.B0.b 0) p0_730
  B0b1 : VecScale730 (F.B0.b 1) p1_730
  B0d0 : VecScale730 (F.B0.d 0) vec2
  B0d1 : VecScale730 (F.B0.d 1) vec0
  B1b0 : VecScale730 (F.B1.b 0) p0_730
  B1d0 : VecScale730 (F.B1.d 0) vec1
  B1d1 : VecScale730 (F.B1.d 1) vec0
  C0b0 : VecScale730 (F.C0.b 0) b0_730
  C0b1 : VecScale730 (F.C0.b 1) (b1_730 D.eps)
  C0d0 : VecScale730 (F.C0.d 0) vec1
  C1b0 : VecScale730 (F.C1.b 0) (b1_730 D.eps)
  C1d0 : VecScale730 (F.C1.d 0) vec0
  C1d1 : VecScale730 (F.C1.d 1) vec1
  C2b0 : VecScale730 (F.C2.b 0) b0_730
  C2d0 : VecScale730 (F.C2.d 0) vec0
  C2d1 : VecScale730 (F.C2.d 1) vec2
  C2d2 : VecScale730 (F.C2.d 2) ![-1,1,D.z]

theorem crossScales730 {T:Tape730 (K:=K)} {D:AxisNormalized730 T} (F:Frames730 T D):CrossScales730 F:=by
  -- V0, V1, V2, V4: A/C intersections.
  have v0:=held_intersection730 (T.V 0) _ _ _ _ frame_vec0_ne730 (F.A0.bNZ 0)
    (F.C2.dNZ 0) frame_vec0_ne730 (F.A0.hU 0) (F.C2.hV 0)
  have v1:=held_intersection730 (T.V 1) _ _ _ _ frame_vec0_ne730 (F.A0.bNZ 1)
    (F.C1.dNZ 0) frame_vec1_ne730 (F.A0.hU 1) (F.C1.hV 0)
  have v2:=held_intersection730 (T.V 2) _ _ _ _ frame_vec1_ne730 (F.A1.bNZ 0)
    (F.C0.dNZ 0) vecJ_ne730 (F.A1.hU 0) (F.C0.hV 0)
  have v4:=held_intersection730 (T.V 4) _ _ _ _ frame_vec1_ne730 (F.A1.bNZ 1)
    (F.C1.dNZ 1) frame_vec1_ne730 (F.A1.hU 1) (F.C1.hV 1)
  -- W0,W1,W2: A/B intersections.
  have w0:=held_intersection730 (T.W 0) _ _ _ _ (F.A0.dNZ 0) p0_ne730
    frame_vec0_ne730 (F.B0.bNZ 0) (F.A0.hV 0) (F.B0.hU 0)
  have w1:=held_intersection730 (T.W 1) _ _ _ _ (F.A0.dNZ 1) p0_ne730
    frame_vec1_ne730 (F.B1.bNZ 0) (F.A0.hV 1) (F.B1.hU 0)
  have w2:=held_intersection730 (T.W 2) _ _ _ _ (F.A1.dNZ 0) p1_ne730
    frame_vec0_ne730 (F.B0.bNZ 1) (F.A1.hV 0) (F.B0.hU 1)
  -- U0,U1,U2,U3: B/C intersections.
  have u0:=held_intersection730 (T.U 0) _ _ _ _ (F.B0.dNZ 0) b0_ne730
    frame_vec2_ne730 (F.C2.bNZ 0) (F.B0.hV 0) (F.C2.hU 0)
  have u1:=held_intersection730 (T.U 1) _ _ _ _ (F.B1.dNZ 0) (b1_ne730 D.eps)
    frame_vec1_ne730 (F.C1.bNZ 0) (F.B1.hV 0) (F.C1.hU 0)
  have u2:=held_intersection730 (T.U 2) _ _ _ _ (F.B0.dNZ 1) b0_ne730
    frame_vec0_ne730 (F.C0.bNZ 0) (F.B0.hV 1) (F.C0.hU 0)
  have u3:=held_intersection730 (T.U 3) _ _ _ _ (F.B1.dNZ 1) (b1_ne730 D.eps)
    frame_vec0_ne730 (F.C0.bNZ 1) (F.B1.hV 1) (F.C0.hU 1)
  have hW5:=D.W5
  have he5:T.W 5=Matrix.vecMulVec (F.A0.d 2) p0_730:=F.A0.hV 2
  rw [he5] at hW5
  have w5:=projective_left_scale730 _ _ _ _ (F.A0.dNZ 2) p0_ne730 frame_vec2_ne730 p0_ne730 hW5
  have hV11:=D.V11
  have he11:T.V 11=Matrix.vecMulVec (F.C2.d 1) vec0:=F.C2.hV 1
  rw [he11] at hV11
  have v11:=projective_left_scale730 _ _ _ _ (F.C2.dNZ 1) frame_vec0_ne730 frame_vec2_ne730 frame_vec0_ne730 hV11
  have hV12:=D.V12
  have he12:T.V 12=Matrix.vecMulVec (F.C2.d 2) vec0:=F.C2.hV 2
  rw [he12] at hV12
  have hn:(![-1,1,D.z]:Vec3 K)≠0:=by intro hz;have he:=congrFun hz 1;simpa using he
  have v12:=projective_left_scale730 _ _ _ _ (F.C2.dNZ 2) frame_vec0_ne730 hn frame_vec0_ne730 hV12
  exact ⟨v0.2,v1.2,w0.1,w1.1,w5,v2.2,v4.2,w2.1,w0.2.symm,w2.2.symm,u0.1,u2.1,
    w1.2.symm,u1.1,u3.1,u2.2.symm,u3.2.symm,v2.1.symm,u1.2.symm,v1.1.symm,v4.1.symm,
    u0.2.symm,v0.1.symm,v11,v12⟩

#print axioms held_intersection730
#print axioms crossScales730
end M3Low223
