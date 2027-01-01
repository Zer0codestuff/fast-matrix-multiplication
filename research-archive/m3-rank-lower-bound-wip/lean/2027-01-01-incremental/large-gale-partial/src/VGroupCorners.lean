import VFullactiveGroup

/-! Literal group restrictions of the native double-top and X,Y,K
corners. The exact coefficient support, not a row-space relaxation,
justifies every restricted sum. -/
noncomputable section
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
variable {D:ExactTriangleChart K} {J:Finset (Fin 10)}
local notation "TFwd" => M3Foundation.TwoTriangle.forward
local notation "TRev" => M3Foundation.TwoTriangle.reverse

theorem sum_subtype_eq_full {X:Type*} [AddCommMonoid X]
    (J:Finset (Fin 10)) (f:Fin 10→X) (hz:∀i∉J,f i=0):
    (∑ i:{i // i∈J},f i)=∑ i:Fin 10,f i:=by
  calc
    _=∑ i∈J,f i:=(Finset.sum_subtype J (fun _=>Iff.rfl) f).symm
    _=_:=Finset.sum_subset (Finset.subset_univ J) (fun i _ hi=>hz i hi)

namespace VFullactiveGroup
variable (G:VFullactiveGroup D J)

def leftCorner (_G:VFullactiveGroup D J) (i:{i // i∈J}):Vec3 K:=(D.R.U i).col 0
def rightCorner (_G:VFullactiveGroup D J) (i:{i // i∈J}):Vec3 K:=(D.R.W i).row 1
def yProbe (_G:VFullactiveGroup D J) (ell:Vec3 K) (i:{i // i∈J}):K:=dotProduct ell ((D.R.W i).col 2)
def kProbe (_G:VFullactiveGroup D J) (q:Vec3 K) (i:{i // i∈J}):K:=dotProduct ((D.R.U i).row 2) q

def cornerProj (ell q:Vec3 K):G.E→ₗ[K](Fin 3→K):=(cornerCoord ell q).comp G.physical

theorem X_corner (x:G.E):
    (∑ i:{i // i∈J},G.coeff x i • dyad (G.leftCorner i) (G.rightCorner i))=
      (G.physical x) 1 0 • cornerD:=by
  calc
    _=∑ i:Fin 10,D.residualCoeffV x.val i • dyad ((D.R.U i).col 0) ((D.R.W i).row 1):=by
      apply sum_subtype_eq_full J (fun i:Fin 10=>D.residualCoeffV x.val i • dyad ((D.R.U i).col 0) ((D.R.W i).row 1))
      intro i hi;rw [G.coeff_outside_zero x i hi,zero_smul]
    _=_:=D.normalized_corner_X x.val

theorem Y_corner (ell q:Vec3 K) (he:ell 1=0) (x:G.E):
    (∑ i:{i // i∈J},(G.coeff x i*G.yProbe ell i) • G.leftCorner i)=
      G.cornerProj ell q x 1 • (![0,0,1]:Vec3 K):=by
  calc
    _=∑ i:Fin 10,(D.residualCoeffV x.val i*dotProduct ell ((D.R.W i).col 2)) • (D.R.U i).col 0:=by
      apply sum_subtype_eq_full J (fun i:Fin 10=>(D.residualCoeffV x.val i*dotProduct ell ((D.R.W i).col 2)) • (D.R.U i).col 0)
      intro i hi;rw [G.coeff_outside_zero x i hi,zero_mul,zero_smul]
    _=_:=D.normalized_corner_Y x.val ell he

theorem K_corner (ell q:Vec3 K) (hq:q 0+q 1=0) (x:G.E):
    (∑ i:{i // i∈J},(G.coeff x i*G.kProbe q i) • G.rightCorner i)=
      G.cornerProj ell q x 2 • (![0,0,1]:Vec3 K):=by
  calc
    _=∑ i:Fin 10,(D.residualCoeffV x.val i*dotProduct ((D.R.U i).row 2) q) • (D.R.W i).row 1:=by
      apply sum_subtype_eq_full J (fun i:Fin 10=>(D.residualCoeffV x.val i*dotProduct ((D.R.U i).row 2) q) • (D.R.W i).row 1)
      intro i hi;rw [G.coeff_outside_zero x i hi,zero_mul,zero_smul]
    _=_:=D.normalized_corner_K x.val q hq

theorem top_first_corner (x:G.E):
    (∑ i:{i // i∈J},G.coeff x i*
      ((maskEval (TFwd (D.C.x 5)) (D.R.U i)) 0*
      (maskEval (TRev (D.C.x 1)) (D.R.W i)) 0))=-(G.physical x) 1 0:=by
  have he:=congrArg (fun M:Matrix (Fin 2) (Fin 2) K=>M 0 0) (D.normalized_doubleTop x.val)
  have he':(∑ i:Fin 10,D.residualCoeffV x.val i*
      ((maskEval (TFwd (D.C.x 5)) (D.R.U i)) 0*
      (maskEval (TRev (D.C.x 1)) (D.R.W i)) 0))=-(G.physical x) 1 0:=by
    simpa [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,
      M3Foundation.TwoTriangle.doubleTop,physical] using he
  rw [←he']
  apply sum_subtype_eq_full J (fun i:Fin 10=>D.residualCoeffV x.val i*((maskEval (TFwd (D.C.x 5)) (D.R.U i)) 0*(maskEval (TRev (D.C.x 1)) (D.R.W i)) 0))
  intro i hi;rw [G.coeff_outside_zero x i hi,zero_mul]

theorem top_first_both_nonzero (hX:∃x:G.E,(G.physical x) 1 0≠0):
    G.p 0≠0 ∧ G.q 0≠0:=by
  classical
  obtain ⟨x,hx⟩:=hX
  have hex:∃i:{i // i∈J},
      (maskEval (TFwd (D.C.x 5)) (D.R.U i)) 0*
      (maskEval (TRev (D.C.x 1)) (D.R.W i)) 0≠0:=by
    by_contra hn
    have hz:∀i:{i // i∈J},(maskEval (TFwd (D.C.x 5)) (D.R.U i)) 0*
        (maskEval (TRev (D.C.x 1)) (D.R.W i)) 0=0:=by
      intro i;by_contra hh;exact hn ⟨i,hh⟩
    have hh:=G.top_first_corner x
    have hsum:(∑ i:{i // i∈J},G.coeff x i*
        ((maskEval (TFwd (D.C.x 5)) (D.R.U i)) 0*
         (maskEval (TRev (D.C.x 1)) (D.R.W i)) 0))=0:=by simp [hz]
    rw [hsum] at hh
    exact hx (neg_eq_zero.mp hh.symm)
  obtain ⟨i,hi⟩:=hex
  exact ⟨line_first_nonzero_base _ _ (fun h=>hi (by rw [h,zero_mul])) (G.topU i i.property),
    line_first_nonzero_base _ _ (fun h=>hi (by rw [h,mul_zero])) (G.topW i i.property)⟩

theorem corners_first_nonzero (hX:∃x:G.E,(G.physical x) 1 0≠0):
    (∀i:{i // i∈J},G.leftCorner i 0≠0)∧
    ∀i:{i // i∈J},G.rightCorner i 0≠0:=by
  obtain ⟨hp,hq⟩:=G.top_first_both_nonzero hX
  constructor
  · intro i
    have he:=line_first_nonzero _ _ hp (G.topUNZ i i.property) (G.topU i i.property)
    have hU:D.R.U i 1 0≠0:=by simpa [maskEval,M3Foundation.TwoTriangle.forward,M3Foundation.TwoTriangle.ev_coord] using he
    change D.R.U i 0 0≠0
    rw [(D.residual_U_constraints i).1]
    exact neg_ne_zero.mpr hU
  · intro i
    have he:=line_first_nonzero _ _ hq (G.topWNZ i i.property) (G.topW i i.property)
    simpa [rightCorner,Matrix.row,maskEval,M3Foundation.TwoTriangle.reverse,M3Foundation.TwoTriangle.ev_coord] using he

end VFullactiveGroup
#print axioms VFullactiveGroup.X_corner
#print axioms VFullactiveGroup.Y_corner
#print axioms VFullactiveGroup.K_corner
#print axioms VFullactiveGroup.corners_first_nonzero
end M3TwoTriangle
