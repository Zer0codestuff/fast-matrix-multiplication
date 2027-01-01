import AxisSupport627
import ChartFrames730
/-! All ordered reciprocal held frames over the normalized physical axes.
The labels, their two held directions, and actual support completeness
are derived, not imposed on the given tape. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K]

def p0_627 : Vec3 K:=![1,0,1]
def p1_627 : Vec3 K:=![1,1,0]
def b0_627 : Vec3 K:=vec1
def b1_627 : Vec3 K:=vec0

theorem p0_ne627:(p0_627:Vec3 K)≠0:=by intro h;have hh:=congrFun h 0;simpa [p0_627] using hh
def idxA0_627:Fin 3→Fin 21:=![0,5,6]
def idxA1_627:Fin 3→Fin 21:=![1,4,7]
def idxB0_627:Fin 3→Fin 21:=![1,2,8]
def idxB1_627:Fin 3→Fin 21:=![0,3,9]
def idxC0_627:Fin 3→Fin 21:=![0,1,10]
def idxC1_627:Fin 3→Fin 21:=![3,4,11]
def idxC2_627:Fin 3→Fin 21:=![2,5,12]

structure Frames627 (T:Tape730 (K:=K)) (D:AxisNormalized627 T) where
  A0:HeldTriple730 T.rotate vec0 p0_627 idxA0_627
  A1:HeldTriple730 T.rotate vec1 p1_627 idxA1_627
  B0:HeldTriple730 T.rotate.rotate vec0 b0_627 idxB0_627
  B1:HeldTriple730 T.rotate.rotate vec1 b1_627 idxB1_627
  C0:HeldTriple730 T vec0 vecJ idxC0_627
  C1:HeldTriple730 T vec1 vec1 idxC1_627
  C2:HeldTriple730 T vec2 vec0 idxC2_627

theorem frames627_exists {T:Tape730 (K:=K)} (D:AxisNormalized627 T):Nonempty (Frames627 T D):=by
  classical
  obtain ⟨A0⟩:=held_at_set730 D.exact.rotate _ _ frame_vec0_ne730 p0_ne627 idxA0_627 (by decide)
    A0set627 (by decide) D.stations.A0 (by decide)
  obtain ⟨A1⟩:=held_at_set730 D.exact.rotate _ _ frame_vec1_ne730 p1_ne730 idxA1_627 (by decide)
    A1set627 (by decide) D.stations.A1 (by decide)
  obtain ⟨B0⟩:=held_at_set730 D.exact.rotate.rotate _ _ frame_vec0_ne730 frame_vec1_ne730 idxB0_627 (by decide)
    B0set627 (by decide) D.stations.B0 (by decide)
  obtain ⟨B1⟩:=held_at_set730 D.exact.rotate.rotate _ _ frame_vec1_ne730 frame_vec0_ne730 idxB1_627 (by decide)
    B1set627 (by decide) D.stations.B1 (by decide)
  obtain ⟨C0⟩:=held_at_set730 D.exact _ _ frame_vec0_ne730 vecJ_ne730 idxC0_627 (by decide)
    C0set627 (by decide) D.stations.C0 (by decide)
  obtain ⟨C1⟩:=held_at_set730 D.exact _ _ frame_vec1_ne730 frame_vec1_ne730 idxC1_627 (by decide)
    C1set627 (by decide) D.stations.C1 (by decide)
  obtain ⟨C2⟩:=held_at_set730 D.exact _ _ frame_vec2_ne730 frame_vec0_ne730 idxC2_627 (by decide)
    C2set627 (by decide) D.stations.C2 (by decide)
  exact ⟨⟨A0,A1,B0,B1,C0,C1,C2⟩⟩


#print axioms frames627_exists
end M3Low627
