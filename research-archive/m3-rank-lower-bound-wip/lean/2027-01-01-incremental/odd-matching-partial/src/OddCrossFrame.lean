import AxisSupport730
import ArbitraryPlaneTerminal730

/-! Simultaneous all-characteristic gauge for the three crossed
2-by-2 pairings in the odd matching graph. The unused physical third
axis is chosen in the simultaneous row kernel. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3Low223
variable {K:Type*} [Field K] [IsAlgClosed K]
local notation "V" => (Fin 3→K)
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

def oldAxis (j:Fin 2):Fin 3:=⟨j.val,j.isLt.trans (by decide : 2<3)⟩

def oppositeAxis (j:Fin 2):Fin 3:=if j=0 then 1 else 0

structure CrossFrame (c r:Fin 2→V) where
  frame : Frame3 K
  weight : Fin 2→K
  weightNZ : ∀j,weight j≠0
  col : ∀j,frame.N.mulVec (c j)=basisE (oldAxis j)
  row : ∀j,Matrix.vecMul (r j) frame.M=weight j•basisE (oppositeAxis j)

set_option maxHeartbeats 800000 in
theorem crossed_pair_frame666 (c r:Fin 2→V)
    (h00:dotProduct (r 0) (c 0)=0) (h11:dotProduct (r 1) (c 1)=0)
    (h01:dotProduct (r 0) (c 1)≠0) (h10:dotProduct (r 1) (c 0)≠0):
    Nonempty (CrossFrame c r):=by
  classical
  obtain ⟨z,hz,hz0,hz1⟩:=two_rows_common_nonzero730 (r 0) (r 1)
  let C:Fin 3→V:=![c 0,c 1,z]
  have hLI:LinearIndependent K C:=by
    apply Fintype.linearIndependent_iff.mpr
    intro s hs j
    rw [Fin.sum_univ_three] at hs
    change s 0•c 0+s 1•c 1+s 2•z=0 at hs
    have h0:=congrArg (dotLin (r 1)) hs
    rw [map_add,map_add,map_smul,map_smul,map_smul,map_zero] at h0
    change s 0*dotProduct (r 1) (c 0)+s 1*dotProduct (r 1) (c 1)+s 2*dotProduct (r 1) z=0 at h0
    rw [h11,mul_zero,add_zero,hz1,mul_zero,add_zero] at h0
    have hs0:s 0=0:=(mul_eq_zero.mp h0).resolve_right h10
    have h1:=congrArg (dotLin (r 0)) hs
    rw [map_add,map_add,map_smul,map_smul,map_smul,map_zero] at h1
    change s 0*dotProduct (r 0) (c 0)+s 1*dotProduct (r 0) (c 1)+s 2*dotProduct (r 0) z=0 at h1
    rw [h00,mul_zero,zero_add,hz0,mul_zero,add_zero] at h1
    have hs1:s 1=0:=(mul_eq_zero.mp h1).resolve_right h01
    rw [hs0,hs1,zero_smul,zero_smul,zero_add,zero_add] at hs
    have hs2:s 2=0:=(smul_eq_zero.mp hs).resolve_right hz
    fin_cases j <;> assumption
  let F:=Frame3.ofCols C hLI
  let d:Fin 2→K:=![dotProduct (r 0) (c 1),dotProduct (r 1) (c 0)]
  refine ⟨⟨F,d,?_,?_,?_⟩⟩
  · intro j;fin_cases j
    · exact h01
    · exact h10
  · intro j
    have he:F.M.col (oldAxis j)=c j:=by
      funext i
      fin_cases j <;> rfl
    rw [←he,frame_inverse_col]
  · intro j
    funext k
    change dotProduct (r j) (C k)=(d j•basisE (oppositeAxis j)) k
    fin_cases j <;>fin_cases k <;> simp [C,d,oppositeAxis,basisE,h00,h11,hz0,hz1]

/-- The diagonal missing and crossed present pairing data are used
separately on the three physical spaces. No global gauge compatibility
constraint is required: row rescaling changes only rank-one tests. -/
structure OddCrossAxes where
  q : Fin 2→V
  p : Fin 2→V
  t : Fin 2→V
  b : Fin 2→V
  a : Fin 2→V
  r : Fin 2→V
  qp0 : ∀j,dotProduct (p j) (a j)=0
  qp1 : dotProduct (p 0) (a 1)≠0
  qp2 : dotProduct (p 1) (a 0)≠0
  bq0 : ∀j,dotProduct (b j) (q j)=0
  bq1 : dotProduct (b 0) (q 1)≠0
  bq2 : dotProduct (b 1) (q 0)≠0
  rt0 : ∀j,dotProduct (r j) (t j)=0
  rt1 : dotProduct (r 0) (t 1)≠0
  rt2 : dotProduct (r 1) (t 0)≠0

structure OddGauge (X:OddCrossAxes (K:=K)) where
  P : CrossFrame X.a X.p
  Q : CrossFrame X.q X.b
  S : CrossFrame X.t X.r

namespace OddGauge
variable {X:OddCrossAxes (K:=K)} (D:OddGauge X)

def gauge3 : Gauge3 K:=
  ⟨D.P.frame.N,D.P.frame.M,D.Q.frame.N,D.Q.frame.M,D.S.frame.N,D.S.frame.M,
    D.P.frame.NM,D.P.frame.MN,D.Q.frame.NM,D.Q.frame.MN,D.S.frame.NM,D.S.frame.MN⟩

theorem normalA_support666 (T:Tape) (j:Fin 2):
    activeSlice (D.gauge3.applyTape T).rotate (Matrix.vecMulVec (basisE (oldAxis j)) (basisE (oppositeAxis j)))=
    activeSlice T.rotate (Matrix.vecMulVec (X.q j) (X.p j)):=by
  have he:=D.gauge3.matchedA T (X.q j) (X.p j)
  change activeSlice (D.gauge3.applyTape T).rotate
    (dyad (D.Q.frame.N.mulVec (X.q j)) (Matrix.vecMul (X.p j) D.P.frame.M))=_ at he
  rw [D.Q.col j,D.P.row j] at he
  have hs:=scaleOuter_support (D.gauge3.applyTape T).rotate
    (basisE (oldAxis j)) (basisE (oppositeAxis j)) 1 (D.P.weight j) one_ne_zero (D.P.weightNZ j)
  rw [one_smul] at hs
  rw [hs] at he
  exact he

theorem normalB_support666 (T:Tape) (j:Fin 2):
    activeSlice (D.gauge3.applyTape T).rotate.rotate (Matrix.vecMulVec (basisE (oldAxis j)) (basisE (oppositeAxis j)))=
    activeSlice T.rotate.rotate (Matrix.vecMulVec (X.t j) (X.b j)):=by
  have he:=D.gauge3.matchedB T (X.t j) (X.b j)
  change activeSlice (D.gauge3.applyTape T).rotate.rotate
    (dyad (D.S.frame.N.mulVec (X.t j)) (Matrix.vecMul (X.b j) D.Q.frame.M))=_ at he
  rw [D.S.col j,D.Q.row j] at he
  have hs:=scaleOuter_support (D.gauge3.applyTape T).rotate.rotate
    (basisE (oldAxis j)) (basisE (oppositeAxis j)) 1 (D.Q.weight j) one_ne_zero (D.Q.weightNZ j)
  rw [one_smul] at hs
  rw [hs] at he
  exact he

theorem normalC_support666 (T:Tape) (j:Fin 2):
    activeSlice (D.gauge3.applyTape T) (Matrix.vecMulVec (basisE (oldAxis j)) (basisE (oppositeAxis j)))=
    activeSlice T (Matrix.vecMulVec (X.a j) (X.r j)):=by
  have he:=D.gauge3.matchedC T (X.a j) (X.r j)
  change activeSlice (D.gauge3.applyTape T)
    (dyad (D.P.frame.N.mulVec (X.a j)) (Matrix.vecMul (X.r j) D.S.frame.M))=_ at he
  rw [D.P.col j,D.S.row j] at he
  have hs:=scaleOuter_support (D.gauge3.applyTape T)
    (basisE (oldAxis j)) (basisE (oppositeAxis j)) 1 (D.S.weight j) one_ne_zero (D.S.weightNZ j)
  rw [one_smul] at hs
  rw [hs] at he
  exact he

end OddGauge

theorem odd_cross_gauge666 (X:OddCrossAxes (K:=K)):Nonempty (OddGauge X):=by
  obtain ⟨P⟩:=crossed_pair_frame666 X.a X.p (X.qp0 0) (X.qp0 1) X.qp1 X.qp2
  obtain ⟨Q⟩:=crossed_pair_frame666 X.q X.b (X.bq0 0) (X.bq0 1) X.bq1 X.bq2
  obtain ⟨S⟩:=crossed_pair_frame666 X.t X.r (X.rt0 0) (X.rt0 1) X.rt1 X.rt2
  exact ⟨⟨P,Q,S⟩⟩

#print axioms crossed_pair_frame666
#print axioms OddGauge.normalA_support666
#print axioms OddGauge.normalB_support666
#print axioms OddGauge.normalC_support666
#print axioms odd_cross_gauge666
end M3Odd222
