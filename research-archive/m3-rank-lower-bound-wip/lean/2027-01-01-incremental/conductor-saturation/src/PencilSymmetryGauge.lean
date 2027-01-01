import RankTwoPencilPenalty
import RegularPencilPenalty
import NativeCenterGauge
/-! Simultaneous symmetry is preserved by physical basis congruence.
The rank-two chart and identity chart use only actual invertible
matrix transformations, not an external pencil canonical form. -/
open scoped Matrix
namespace M3Foundation
open Module M3Native Matrix
variable {K:Type*} [Field K]

theorem matrix_between_penalty_bases
    (bP bS:Module.Basis (Fin 3) K (Fin 3→K)) (A:PenaltyMat K):
    basisLeft bS*A*basisRight bP=LinearMap.toMatrix bP bS A.mulVecLin:=by
  calc
    _=basisLeft bS*(LinearMap.toMatrix (Pi.basisFun K (Fin 3)) (Pi.basisFun K (Fin 3)) A.mulVecLin)*basisRight bP:=by
      rw [LinearMap.toMatrix_eq_toMatrix',Matrix.toMatrix'_mulVecLin]
    _=_:=by
      rw [basisLeft,basisRight,←LinearMap.toMatrix_comp (Pi.basisFun K (Fin 3)) (Pi.basisFun K (Fin 3)) bS,
        LinearMap.id_comp,←LinearMap.toMatrix_comp bP (Pi.basisFun K (Fin 3)) bS,LinearMap.comp_id]

theorem symmetryBank_congruence (A:PenaltyMat K)
    (E:Submodule K (PenaltyMat K)) (hE:E≤symmetryBank A)
    (P R Ri:PenaltyMat K) (hR:R*Ri=1):
    E.map (centerGaugeLin P.transpose R)≤symmetryBank (Ri*A*P):=by
  rintro C ⟨C0,hC,rfl⟩
  have hs:(C0*A).transpose=C0*A:=by
    ext i j
    exact (mem_symmetryBank_iff _ _).mp (hE hC) j i
  have hmul:(P.transpose*C0*R)*(Ri*A*P)=P.transpose*(C0*A)*P:=by
    calc
      _=P.transpose*C0*(R*Ri)*A*P:=by simp only [Matrix.mul_assoc]
      _=_:=by rw [hR,Matrix.mul_one,Matrix.mul_assoc P.transpose C0 A]
  have hh:((P.transpose*C0*R)*(Ri*A*P)).transpose=(P.transpose*C0*R)*(Ri*A*P):=by
    rw [hmul,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,hs]
    simp only [Matrix.mul_assoc]
  apply (mem_symmetryBank_iff _ _).mpr
  intro i j
  change ((P.transpose*C0*R)*(Ri*A*P)) i j=((P.transpose*C0*R)*(Ri*A*P)) j i
  exact congrFun (congrFun hh j) i

theorem rankTwo_gauge_joint_penalty (A B:PenaltyMat K) (hr:A.rank=2)
    (hjoint:∀ u:Fin 3→K,A.mulVec u=0→B.mulVec u=0→u=0)
    (E:Submodule K (PenaltyMat K)) (hA:E≤symmetryBank A) (hB:E≤symmetryBank B):
    Module.finrank K E≤4:=by
  classical
  have hAr:Module.finrank K A.mulVecLin.range=2:=(Matrix.finrank_range_mulVecLin _).trans hr
  obtain ⟨bP,bS,hchart⟩:=rankTwo_linear_chart A.mulVecLin
    (by rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin])
    (by rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]) hAr
  let P:=basisRight bP
  let Pinv:=basisLeft bP
  let R:=basisRight bS
  let Ri:=basisLeft bS
  have hP:P*Pinv=1:=basisRightLeft bP
  have hPi:Pinv*P=1:=basisLeftRight bP
  have hR:R*Ri=1:=basisRightLeft bS
  let A':=Ri*A*P
  let B':=Ri*B*P
  have hA':A'=rankTwoDiag:=by
    change basisLeft bS*A*basisRight bP=rankTwoDiag
    rw [matrix_between_penalty_bases,hchart]
  let F:=centerGaugeLin P.transpose R
  let E':=E.map F
  have hPt:Pinv.transpose*P.transpose=1:=by rw [←Matrix.transpose_mul,hP,Matrix.transpose_one]
  have hf:Function.Injective F:=centerGaugeLin_injective _ _ _ _ hPt hR
  have hEA:E'≤symmetryBank (rankTwoDiag:PenaltyMat K):=by
    rw [←hA']
    exact symmetryBank_congruence A E hA P R Ri hR
  have hEB:E'≤symmetryBank B':=symmetryBank_congruence B E hB P R Ri hR
  have hcol:∃ i:Fin 3,B' i 2≠0:=by
    by_contra hn
    push Not at hn
    let v:Fin 3→K:=Pi.single 2 1
    have hv:v≠0:=by intro he;have hh:=congrFun he 2;simp [v] at hh
    have ha:A'.mulVec v=0:=by
      change A'.mulVec (Pi.single 2 (1:K))=0
      rw [hA',Matrix.mulVec_single_one]
      funext i
      fin_cases i <;> simp [Matrix.col_apply,rankTwoDiag,Matrix.diagonal_apply]
    have hb:B'.mulVec v=0:=by
      change B'.mulVec (Pi.single 2 (1:K))=0
      rw [Matrix.mulVec_single_one]
      funext i
      exact hn i
    have hRA:R*A'=A*P:=by
      change R*(Ri*A*P)=A*P
      calc
        _=(R*Ri)*A*P:=by simp only [Matrix.mul_assoc]
        _=_:=by rw [hR,Matrix.one_mul]
    have hRB:R*B'=B*P:=by
      change R*(Ri*B*P)=B*P
      calc
        _=(R*Ri)*B*P:=by simp only [Matrix.mul_assoc]
        _=_:=by rw [hR,Matrix.one_mul]
    have hau:A.mulVec (P.mulVec v)=0:=by
      rw [Matrix.mulVec_mulVec,←hRA,←Matrix.mulVec_mulVec,ha,Matrix.mulVec_zero]
    have hbu:B.mulVec (P.mulVec v)=0:=by
      rw [Matrix.mulVec_mulVec,←hRB,←Matrix.mulVec_mulVec,hb,Matrix.mulVec_zero]
    have hx:=hjoint _ hau hbu
    have hh:=congrArg (fun x:Fin 3→K=>Pinv.mulVec x) hx
    rw [Matrix.mulVec_mulVec,hPi,Matrix.one_mulVec,Matrix.mulVec_zero] at hh
    exact hv hh
  have hd:=rankTwo_pencil_penalty B' E' hEA hEB hcol
  exact ((E.equivMapOfInjective F hf).finrank_eq).trans_le hd

theorem regular_gauge_scalar_of_five (A B:PenaltyMat K) (hdet:IsUnit A.det)
    (E:Submodule K (PenaltyMat K)) (hA:E≤symmetryBank A) (hB:E≤symmetryBank B)
    (he:5≤Module.finrank K E):∃ a:K,B=a•A:=by
  classical
  let F:=centerGaugeLin (1:PenaltyMat K) A
  let E':=E.map F
  let D:=A⁻¹*B
  have hf:Function.Injective F:=centerGaugeLin_injective _ (1:PenaltyMat K) _ A⁻¹
    (by simp) (Matrix.mul_nonsing_inv A hdet)
  have hdim:Module.finrank K E=Module.finrank K E':=(E.equivMapOfInjective F hf).finrank_eq
  have hEA:E'≤symmetryBank (1:PenaltyMat K):=by
    rintro C ⟨C0,hC,rfl⟩
    apply (mem_symmetryBank_iff _ _).mpr
    intro i j
    change (((1:PenaltyMat K)*C0*A)*(1:PenaltyMat K)) i j=(((1:PenaltyMat K)*C0*A)*(1:PenaltyMat K)) j i
    rw [Matrix.one_mul,Matrix.mul_one]
    exact (mem_symmetryBank_iff _ _).mp (hA hC) i j
  have hEB:E'≤symmetryBank D:=by
    rintro C ⟨C0,hC,rfl⟩
    apply (mem_symmetryBank_iff _ _).mpr
    intro i j
    change (((1:PenaltyMat K)*C0*A)*(A⁻¹*B)) i j=(((1:PenaltyMat K)*C0*A)*(A⁻¹*B)) j i
    have hm:(C0*A)*(A⁻¹*B)=C0*B:=by
      calc
        _=C0*(A*A⁻¹)*B:=by simp only [Matrix.mul_assoc]
        _=_:=by rw [Matrix.mul_nonsing_inv A hdet,Matrix.mul_one]
    rw [Matrix.one_mul,hm]
    exact (mem_symmetryBank_iff _ _).mp (hB hC) i j
  by_cases hScalar:∃ a:K,D=a•1
  · obtain ⟨a,ha⟩:=hScalar
    refine ⟨a,?_⟩
    calc
      B=(A*A⁻¹)*B:=by rw [Matrix.mul_nonsing_inv A hdet,Matrix.one_mul]
      _=A*D:=by simp only [D,Matrix.mul_assoc]
      _=a•A:=by rw [ha,Matrix.mul_smul,Matrix.mul_one]
  · have hns:∀ a:K,D≠a•1:=fun a ha=>hScalar ⟨a,ha⟩
    have hh:Module.finrank K E'≤4:=regular_pencil_penalty D E' hEA hEB hns
    rw [←hdim] at hh
    omega

#print axioms symmetryBank_congruence
#print axioms rankTwo_gauge_joint_penalty
#print axioms regular_gauge_scalar_of_five
end M3Foundation
