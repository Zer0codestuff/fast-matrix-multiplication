import AxisSupport730
/-! All ordered reciprocal held frames over the normalized physical axes.
The labels, their two held directions, and actual support completeness
are derived, not imposed on the given tape. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K]

def p0_730 : Vec3 K:=![0,1,1]
def p1_730 : Vec3 K:=![1,1,0]
def b0_730 : Vec3 K:=![1,1,0]
def b1_730 (e:K):Vec3 K:=![1,0,e]

theorem frame_vec0_ne730:(vec0:Vec3 K)≠0:=by intro h;have hh:=congrFun h 0;simpa [vec0] using hh
theorem frame_vec1_ne730:(vec1:Vec3 K)≠0:=by intro h;have hh:=congrFun h 1;simpa [vec1] using hh
theorem frame_vec2_ne730:(vec2:Vec3 K)≠0:=by intro h;have hh:=congrFun h 2;simpa [vec2] using hh
theorem vecJ_ne730:(vecJ:Vec3 K)≠0:=by intro h;have hh:=congrFun h 0;simpa [vecJ] using hh
theorem p0_ne730:(p0_730:Vec3 K)≠0:=by intro h;have hh:=congrFun h 1;simpa [p0_730] using hh
theorem p1_ne730:(p1_730:Vec3 K)≠0:=by intro h;have hh:=congrFun h 0;simpa [p1_730] using hh
theorem b0_ne730:(b0_730:Vec3 K)≠0:=p1_ne730
theorem b1_ne730 (e:K):b1_730 e≠0:=by intro h;have hh:=congrFun h 0;simpa [b1_730] using hh

def idxA0_730:Fin 3→Fin 21:=![0,1,5]
def idxA1_730:Fin 3→Fin 21:=![2,4,6]
def idxB0_730:Fin 3→Fin 21:=![0,2,7]
def idxB1_730:Fin 3→Fin 21:=![1,3,8]
def idxC0_730:Fin 3→Fin 21:=![2,3,9]
def idxC1_730:Fin 3→Fin 21:=![1,4,10]
def idxC2_730:Fin 3→Fin 21:=![0,11,12]

structure Frames730 (T:Tape730 (K:=K)) (D:AxisNormalized730 T) where
  A0:HeldTriple730 T.rotate vec0 p0_730 idxA0_730
  A1:HeldTriple730 T.rotate vec1 p1_730 idxA1_730
  B0:HeldTriple730 T.rotate.rotate vec0 b0_730 idxB0_730
  B1:HeldTriple730 T.rotate.rotate vec1 (b1_730 D.eps) idxB1_730
  C0:HeldTriple730 T vec0 vecJ idxC0_730
  C1:HeldTriple730 T vec1 vec1 idxC1_730
  C2:HeldTriple730 T vec2 vec0 idxC2_730

theorem held_at_set730 {T:Tape730 (K:=K)} (h:T.BrentExact)
    (a r:Vec3 K) (ha:a≠0) (hr:r≠0)
    (idx:Fin 3→Fin 21) (hinj:Function.Injective idx) (S:Finset (Fin 21)) (hS:S.card=3)
    (hs:activeSlice T (Matrix.vecMulVec a r)=S) (hidx:∀j,idx j∈S):
    Nonempty (HeldTriple730 T a r idx):=by
  apply heldTriple730_exists h a r ha hr idx hinj
  · rw [hs];exact hS
  · rw [hs];exact hidx

theorem frames730_exists {T:Tape730 (K:=K)} (D:AxisNormalized730 T):Nonempty (Frames730 T D):=by
  classical
  obtain ⟨A0⟩:=held_at_set730 D.exact.rotate _ _ frame_vec0_ne730 p0_ne730 idxA0_730 (by decide)
    A0set (by decide) D.stations.A0 (by decide)
  obtain ⟨A1⟩:=held_at_set730 D.exact.rotate _ _ frame_vec1_ne730 p1_ne730 idxA1_730 (by decide)
    A1set (by decide) D.stations.A1 (by decide)
  obtain ⟨B0⟩:=held_at_set730 D.exact.rotate.rotate _ _ frame_vec0_ne730 b0_ne730 idxB0_730 (by decide)
    B0set (by decide) D.stations.B0 (by decide)
  obtain ⟨B1⟩:=held_at_set730 D.exact.rotate.rotate _ _ frame_vec1_ne730 (b1_ne730 D.eps) idxB1_730 (by decide)
    B1set (by decide) D.stations.B1 (by decide)
  obtain ⟨C0⟩:=held_at_set730 D.exact _ _ frame_vec0_ne730 vecJ_ne730 idxC0_730 (by decide)
    C0set (by decide) D.stations.C0 (by decide)
  obtain ⟨C1⟩:=held_at_set730 D.exact _ _ frame_vec1_ne730 frame_vec1_ne730 idxC1_730 (by decide)
    C1set (by decide) D.stations.C1 (by decide)
  obtain ⟨C2⟩:=held_at_set730 D.exact _ _ frame_vec2_ne730 frame_vec0_ne730 idxC2_730 (by decide)
    C2set (by decide) D.stations.C2 (by decide)
  exact ⟨⟨A0,A1,B0,B1,C0,C1,C2⟩⟩

def VecScale730 (a b:Vec3 K):Prop:=∃c:K,c≠0∧a=c•b

theorem vecScale_of_line730 (a b:Vec3 K) (ha:a≠0) (h:K∙a=K∙b):VecScale730 a b:=by
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (show a∈K∙b by rw [←h];exact Submodule.mem_span_singleton_self _)
  exact ⟨c,fun hz=>ha (by simpa [hz] using hc.symm),hc.symm⟩

theorem outer_left_scale730 (a b c d:Vec3 K) (ha:a≠0) (hb:b≠0) (hc:c≠0) (hd:d≠0)
    (he:Matrix.vecMulVec a b=Matrix.vecMulVec c d):VecScale730 a c:=
  vecScale_of_line730 a c ha (outer_scaled_lines730 _ _ _ _ ha hc hb hd 1 one_ne_zero (by simpa using he)).1

theorem outer_right_scale730 (a b c d:Vec3 K) (ha:a≠0) (hb:b≠0) (hc:c≠0) (hd:d≠0)
    (he:Matrix.vecMulVec a b=Matrix.vecMulVec c d):VecScale730 b d:=
  vecScale_of_line730 b d hb (outer_scaled_lines730 _ _ _ _ ha hc hb hd 1 one_ne_zero (by simpa using he)).2

theorem projective_left_scale730 (a b c d:Vec3 K) (ha:a≠0) (hb:b≠0) (hc:c≠0) (hd:d≠0)
    (he:Projective730 (Matrix.vecMulVec a b) c d):VecScale730 a c:=by
  obtain ⟨k,hk,h⟩:=he
  exact vecScale_of_line730 a c ha (outer_scaled_lines730 _ _ _ _ ha hc hb hd k hk h).1

theorem projective_right_scale730 (a b c d:Vec3 K) (ha:a≠0) (hb:b≠0) (hc:c≠0) (hd:d≠0)
    (he:Projective730 (Matrix.vecMulVec a b) c d):VecScale730 b d:=by
  obtain ⟨k,hk,h⟩:=he
  exact vecScale_of_line730 b d hb (outer_scaled_lines730 _ _ _ _ ha hc hb hd k hk h).2

theorem VecScale730.dot_zero_left {a b c:Vec3 K} (h:VecScale730 a b):
    dotProduct a c=0↔dotProduct b c=0:=by
  obtain ⟨k,hk,rfl⟩:=h
  rw [smul_dotProduct,smul_eq_mul,mul_eq_zero]
  simp [hk]

theorem VecScale730.dot_zero_right {a b c:Vec3 K} (h:VecScale730 a b):
    dotProduct c a=0↔dotProduct c b=0:=by
  rw [dotProduct_comm c a,dotProduct_comm c b]
  exact h.dot_zero_left

theorem VecScale730.outer_left {a b r:Vec3 K} (h:VecScale730 a b):
    Projective730 (Matrix.vecMulVec a r) b r:=by
  obtain ⟨c,hc,rfl⟩:=h
  exact ⟨c,hc,by ext i j;simp [Matrix.vecMulVec_apply,mul_assoc]⟩

theorem VecScale730.outer_right {a b r:Vec3 K} (h:VecScale730 a b):
    Projective730 (Matrix.vecMulVec r a) r b:=by
  obtain ⟨c,hc,rfl⟩:=h
  exact ⟨c,hc,by ext i j;simp [Matrix.vecMulVec_apply,mul_comm,mul_left_comm,mul_assoc]⟩

theorem VecScale730.symm {a b:Vec3 K} (h:VecScale730 a b):VecScale730 b a:=by
  obtain ⟨c,hc,rfl⟩:=h
  exact ⟨c⁻¹,inv_ne_zero hc,by rw [smul_smul,inv_mul_cancel₀ hc,one_smul]⟩

theorem VecScale730.trans {a b c:Vec3 K} (h:VecScale730 a b) (h':VecScale730 b c):VecScale730 a c:=by
  obtain ⟨k,hk,he⟩:=h
  obtain ⟨j,hj,hf⟩:=h'
  exact ⟨k*j,mul_ne_zero hk hj,by rw [he,hf,smul_smul]⟩

#print axioms frames730_exists
#print axioms vecScale_of_line730
#print axioms outer_left_scale730
#print axioms outer_right_scale730
#print axioms projective_left_scale730
#print axioms projective_right_scale730
#print axioms VecScale730.dot_zero_left
#print axioms VecScale730.dot_zero_right
#print axioms VecScale730.outer_left
#print axioms VecScale730.outer_right
#print axioms VecScale730.symm
#print axioms VecScale730.trans
end M3Low223
