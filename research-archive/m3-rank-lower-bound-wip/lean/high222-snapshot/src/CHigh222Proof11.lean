import CHigh222Proof10

/-! Canonical source body: HighNativeSandwich -/

/-! Native double contractions in physical trace coordinates. The
first is identically zero for disjoint old A/C stations; the second
always lands in the shared pointline, with no projector normalization. -/
open scoped Matrix BigOperators
namespace M3High222
open M3Foundation M3Conductor M3Native M3Atoms M3SharpPlane M3PlaneFilter M3Twin
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem alpha_leftRow (T:(MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)) (p x:(Fin 3 → K)) (i:I):
    T.alpha (Matrix.vecMulVec x p) i=dotProduct (leftApply p (T.U i)) x:=by
  rw [leftApply_eq_vecMul]
  exact gamma_outer_wRow T.rotate x p i

theorem beta_leftRow (T:(MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)) (r x:(Fin 3 → K)) (i:I):
    T.beta (Matrix.vecMulVec x r) i=dotProduct (leftApply r (T.V i)) x:=by
  rw [leftApply_eq_vecMul]
  exact gamma_outer_wRow T.rotate.rotate x r i

theorem gamma_rightCol (T:(MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)) (a y:(Fin 3 → K)) (i:I):
    T.gamma (Matrix.vecMulVec a y) i=dotProduct ((T.W i).mulVec a) y:=by
  rw [dotProduct_comm]
  exact M3Twin.alpha_outer_eval T.rotate.rotate a y i

theorem native_zero_sandwich_V {T:(MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)} (h:T.BrentExact) (p a:(Fin 3 → K)) (hpa:dotProduct p a=0)
    (x y:(Fin 3 → K)):
    (∑ i:I,(dotProduct (leftApply p (T.U i)) x*dotProduct ((T.W i).mulVec a) y) • T.V i)=0:=by
  calc
    _ = ∑ i:I,(T.gamma (Matrix.vecMulVec a y) i*T.alpha (Matrix.vecMulVec x p) i) • T.V i:=by
      apply Finset.sum_congr rfl
      intro i hi
      rw [alpha_leftRow,gamma_rightCol,mul_comm]
    _=Matrix.vecMulVec x p*Matrix.vecMulVec a y:=h.mul_cycleAC _ _
    _=0:=by simp [Matrix.vecMulVec_mul_vecMulVec,hpa]

theorem native_point_sandwich_U {T:(MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)} (h:T.BrentExact) (r a:(Fin 3 → K)) (x y:(Fin 3 → K)):
    (∑ i:I,(dotProduct (leftApply r (T.V i)) x*dotProduct ((T.W i).mulVec a) y) • T.U i)∈K∙Matrix.vecMulVec a r:=by
  have he:(∑ i:I,(dotProduct (leftApply r (T.V i)) x*dotProduct ((T.W i).mulVec a) y) • T.U i)=
      Matrix.vecMulVec a y*Matrix.vecMulVec x r:=by
    calc
      _ = ∑ i:I,(T.beta (Matrix.vecMulVec x r) i*T.gamma (Matrix.vecMulVec a y) i) • T.U i:=by
        simp_rw [beta_leftRow,gamma_rightCol]
      _ = _:=h.mul_cycleCB _ _
  rw [he]
  refine Submodule.mem_span_singleton.mpr ⟨dotProduct y x,?_⟩
  simp [Matrix.vecMulVec_mul_vecMulVec]

#print axioms native_zero_sandwich_V
#print axioms native_point_sandwich_U
end M3High222
