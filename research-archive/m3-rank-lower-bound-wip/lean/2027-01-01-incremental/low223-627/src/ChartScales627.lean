import ReciprocalAB627
/-! Complete projective reciprocal coordinates of all held factors.
Coordinate permutations merely transport explicitly verified pairings. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K]

def swap01Vec627 (v:Vec3 K):Vec3 K:=![v 1,v 0,v 2]
def swap12Vec627 (v:Vec3 K):Vec3 K:=![v 0,v 2,v 1]

theorem swap01_invol627 (v:Vec3 K):swap01Vec627 (swap01Vec627 v)=v:=by
  funext j;fin_cases j <;>rfl

theorem swap12_invol627 (v:Vec3 K):swap12Vec627 (swap12Vec627 v)=v:=by
  funext j;fin_cases j <;>rfl

theorem swap01_dot627 (u v:Vec3 K):dotProduct (swap01Vec627 u) (swap01Vec627 v)=dotProduct u v:=by
  simp [dotProduct,Fin.sum_univ_three,swap01Vec627];ring

theorem swap12_dot627 (u v:Vec3 K):dotProduct (swap12Vec627 u) (swap12Vec627 v)=dotProduct u v:=by
  simp [dotProduct,Fin.sum_univ_three,swap12Vec627];ring

theorem swap01_scale627 {u v:Vec3 K}(h:VecScale730 u v):
    VecScale730 (swap01Vec627 u) (swap01Vec627 v):=by
  obtain ⟨k,hk,rfl⟩:=h
  exact ⟨k,hk,by funext j;fin_cases j <;> rfl⟩

theorem swap12_scale627 {u v:Vec3 K}(h:VecScale730 u v):
    VecScale730 (swap12Vec627 u) (swap12Vec627 v):=by
  obtain ⟨k,hk,rfl⟩:=h
  exact ⟨k,hk,by funext j;fin_cases j <;> rfl⟩

theorem swap01_nonzero627 {v:Vec3 K}(h:v≠0):swap01Vec627 v≠0:=by
  intro hz;apply h
  rw [←swap01_invol627 v,hz]
  funext j;fin_cases j <;> simp [swap01Vec627]

theorem swap12_nonzero627 {v:Vec3 K}(h:v≠0):swap12Vec627 v≠0:=by
  intro hz;apply h
  rw [←swap12_invol627 v,hz]
  funext j;fin_cases j <;> simp [swap12Vec627]

structure ChartScales627 {T:Tape730 (K:=K)} {D:AxisNormalized627 T} (F:Frames627 T D) where
  z1:K
  z2:K
  z3:K
  z4:K
  z5:K
  z6:K
  z7:K
  z8:K
  z9:K
  z10:K
  A0b2:VecScale730 (F.A0.b 2) ![z1,0,1]
  A0d1:VecScale730 (F.A0.d 1) ![1,z1-1,-z1]
  A0d2:VecScale730 (F.A0.d 2) ![0,-1,1]
  A1b2:VecScale730 (F.A1.b 2) ![0,z2,1]
  A1d1:VecScale730 (F.A1.d 1) ![z2-1,1,-z2]
  A1d2:VecScale730 (F.A1.d 2) ![-1,0,1]
  B0b1:VecScale730 (F.B0.b 1) ![0,-z3,1]
  B0b2:VecScale730 (F.B0.b 2) vec1
  B0d2:VecScale730 (F.B0.d 2) ![-1,1,z3]
  B1b1:VecScale730 (F.B1.b 1) ![0,1,-z4]
  B1b2:VecScale730 (F.B1.b 2) vec2
  B1d2:VecScale730 (F.B1.d 2) ![-1,z4,1]
  C0b2:VecScale730 (F.C0.b 2) vec2
  C0d2:VecScale730 (F.C0.d 2) vec2
  C1b1:VecScale730 (F.C1.b 1) ![z5*z7-z6,1,-z5]
  C1b2:VecScale730 (F.C1.b 2) ![-z7,0,1]
  C1d0:VecScale730 (F.C1.d 0) ![1,z6,z7]
  C1d2:VecScale730 (F.C1.d 2) ![0,z5,1]
  C2b1:VecScale730 (F.C2.b 1) ![1,z8*z10-z9,-z8]
  C2b2:VecScale730 (F.C2.b 2) ![0,-z10,1]
  C2d0:VecScale730 (F.C2.d 0) ![z9,1,z10]
  C2d2:VecScale730 (F.C2.d 2) ![z8,0,1]

theorem chartScales627_exists {T:Tape730 (K:=K)} {D:AxisNormalized627 T}
    (F:Frames627 T D) (G:CrossScales627 F):Nonempty (ChartScales627 F):=by
  obtain ⟨A0⟩:=reciprocal_Acorner627 (fun i=>swap01Vec627 (F.A0.b i))
    (fun i=>swap01Vec627 (F.A0.d i)) (fun i=>swap01_nonzero627 (F.A0.bNZ i))
    (fun i=>swap01_nonzero627 (F.A0.dNZ i))
    (fun i j hij=>by rw [swap01_dot627];exact F.A0.cross i j hij)
    (fun i=>by rw [swap01_dot627];exact F.A0.own i)
    (swap01_scale627 G.A0b0) (swap01_scale627 G.A0b1) (swap01_scale627 G.A0d0)
  obtain ⟨A1⟩:=reciprocal_Acorner627 _ _ F.A1.bNZ F.A1.dNZ F.A1.cross F.A1.own
    G.A1b0 G.A1b1 G.A1d0
  obtain ⟨B0⟩:=reciprocal_Bcorner627 (fun i=>swap12Vec627 (F.B0.b i))
    (fun i=>swap12Vec627 (F.B0.d i)) (fun i=>swap12_nonzero627 (F.B0.bNZ i))
    (fun i=>swap12_nonzero627 (F.B0.dNZ i))
    (fun i j hij=>by rw [swap12_dot627];exact F.B0.cross i j hij)
    (fun i=>by rw [swap12_dot627];exact F.B0.own i)
    (swap12_scale627 G.B0b0) (swap12_scale627 G.B0d0) (swap12_scale627 G.B0d1)
  obtain ⟨B1⟩:=reciprocal_Bcorner627 _ _ F.B1.bNZ F.B1.dNZ F.B1.cross F.B1.own
    G.B1b0 G.B1d0 G.B1d1
  have C0b2:=scale_vec2_730 (F.C0.b 2) (F.C0.bNZ 2)
    (by have hh:=G.C0d0.dot_zero_left.mp (F.C0.cross 0 2 (by decide));rwa [dot_vec0_730] at hh)
    (by have hh:=G.C0d1.dot_zero_left.mp (F.C0.cross 1 2 (by decide));rwa [dot_vec1_730] at hh)
  have C0d2:=scale_vec2_730 (F.C0.d 2) (F.C0.dNZ 2)
    (by have hh:=G.C0b0.dot_zero_right.mp (F.C0.cross 2 0 (by decide));rwa [dotProduct_comm,dot_vec0_730] at hh)
    (by have hh:=G.C0b1.dot_zero_right.mp (F.C0.cross 2 1 (by decide));rwa [dotProduct_comm,dot_vec1_730] at hh)
  obtain ⟨C1⟩:=reciprocal_corner627 _ _ F.C1.cross F.C1.own G.C1b0 G.C1d1
  obtain ⟨C2⟩:=reciprocal_corner627 (fun i=>swap01Vec627 (F.C2.b i))
    (fun i=>swap01Vec627 (F.C2.d i))
    (fun i j hij=>by rw [swap01_dot627];exact F.C2.cross i j hij)
    (fun i=>by rw [swap01_dot627];exact F.C2.own i)
    (swap01_scale627 G.C2b0) (swap01_scale627 G.C2d1)
  refine ⟨⟨A0.x,A1.x,B0.x,B1.x,C1.x,C1.y,C1.z,C2.x,C2.y,C2.z,
    ?_,?_,?_,A1.b2,A1.d1,A1.d2,?_,?_,?_,B1.b1,B1.b2,B1.d2,C0b2,C0d2,
    C1.b1,C1.b2,C1.d0,C1.d2,?_,?_,?_,?_⟩⟩
  · have h:=swap01_scale627 A0.b2
    rw [swap01_invol627] at h
    simpa [swap01Vec627,vec2,vec1] using h
  · have h:=swap01_scale627 A0.d1
    rw [swap01_invol627] at h
    simpa [swap01Vec627,vec2,vec1] using h
  · have h:=swap01_scale627 A0.d2
    rw [swap01_invol627] at h
    simpa [swap01Vec627,vec2,vec1] using h
  · have h:=swap12_scale627 B0.b1
    rw [swap12_invol627] at h
    simpa [swap12Vec627,vec2,vec1] using h
  · have h:=swap12_scale627 B0.b2
    rw [swap12_invol627] at h
    simpa [swap12Vec627,vec2,vec1] using h
  · have h:=swap12_scale627 B0.d2
    rw [swap12_invol627] at h
    simpa [swap12Vec627,vec2,vec1] using h
  · have h:=swap01_scale627 C2.b1
    rw [swap01_invol627] at h
    simpa [swap01Vec627,vec2,vec1] using h
  · have h:=swap01_scale627 C2.b2
    rw [swap01_invol627] at h
    simpa [swap01Vec627,vec2,vec1] using h
  · have h:=swap01_scale627 C2.d0
    rw [swap01_invol627] at h
    simpa [swap01Vec627,vec2,vec1] using h
  · have h:=swap01_scale627 C2.d2
    rw [swap01_invol627] at h
    simpa [swap01Vec627,vec2,vec1] using h

#print axioms swap01_dot627
#print axioms swap12_dot627
#print axioms swap01_scale627
#print axioms swap12_scale627
#print axioms chartScales627_exists
end M3Low627
