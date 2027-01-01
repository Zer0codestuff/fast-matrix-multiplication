import H5RootNativeProjection
import H5ExtraUQuotient
import N17ScalarShift

/-! A scalar matrix plus a fixed column bank meets every full
rowbank in dimension at most one. A nonzero scalar coefficient
would express an invertible 3×3 matrix as two rank-one maps. -/
noncomputable section
namespace M3Integration
open Classical Module
open scoped Matrix BigOperators
variable {F:Type*} [Field F]

def scalarPlusPoint (r:Fin 3→F):Submodule F (MatThree F):=F∙(1:MatThree F)⊔(rootColumnBankLin r).range

theorem row_col_bank_intersection_line (r s:Fin 3→F) (hs:s≠0):
    (rootColumnBankLin r).range⊓(rootRowBankLin s).range≤F∙Matrix.vecMulVec r s := by
  intro X hX
  obtain ⟨a,ha⟩:=hX.1
  obtain ⟨b,hb⟩:=hX.2
  obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord hs
  have he:b=(a j/s j) • r:=by
    funext p
    have hh:=congrFun (congrFun (ha.trans hb.symm) p) j
    change r p*a j=b p*s j at hh
    change b p=(a j/s j)*r p
    apply mul_right_cancel₀ hj
    rw [mul_comm (a j/s j),mul_assoc,div_mul_cancel₀ _ hj]
    exact hh.symm
  refine Submodule.mem_span_singleton.mpr ⟨a j/s j,?_⟩
  rw [←hb,he]
  change _=Matrix.vecMulVec ((a j/s j) • r) s
  rw [Matrix.smul_vecMulVec]

theorem scalar_plus_point_rowbank_intersection (r s:Fin 3→F) (hs:s≠0):
    scalarPlusPoint r⊓(rootRowBankLin s).range≤F∙Matrix.vecMulVec r s := by
  intro X hX
  obtain ⟨Y,hY,Z,hZ,hYZ⟩:=Submodule.mem_sup.mp hX.1
  obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp hY
  obtain ⟨b,hb⟩:=hZ
  obtain ⟨c,hc⟩:=hX.2
  have h0:a=0:=by
    by_contra hn
    have he:a • (1:MatThree F)=X-Z:=by rw [←hYZ,←ha,add_sub_cancel_right]
    have heRank:(a • (1:MatThree F)).rank=3:=by
      apply Eq.trans (Matrix.rank_of_det_ne_zero (show (a • (1:MatThree F)).det≠0 by
        rw [Matrix.det_smul,Matrix.det_one,mul_one];exact pow_ne_zero _ hn))
      exact Fintype.card_fin 3
    have hXr:X.rank≤1:=by rw [←hc];exact Matrix.rank_vecMulVec_le c s
    have hZr:(-Z).rank≤1:=by
      rw [←hb,show -(rootColumnBankLin r b)=Matrix.vecMulVec (-r) b from by ext i j;simp [rootColumnBankLin,Matrix.vecMulVec_apply,Matrix.neg_apply,Pi.neg_apply,neg_mul]]
      exact Matrix.rank_vecMulVec_le _ _
    have hh:=matrix_three_rank_add_le X (-Z)
    have hbad:(X+(-Z)).rank=3:=by rw [←sub_eq_add_neg,←he,heRank]
    omega
  have hY0:Y=0:=by rw [←ha,h0,zero_smul]
  have he:Z=X:=by simpa [hY0] using hYZ
  apply row_col_bank_intersection_line r s hs
  exact ⟨⟨b,hb.trans he⟩,hX.2⟩

theorem scalar_plus_point_rowbank_rank_le_one (r s:Fin 3→F) (hs:s≠0):
    Module.finrank F (scalarPlusPoint r⊓(rootRowBankLin s).range:Submodule F (MatThree F))≤1 := by
  have h:=Submodule.finrank_mono (scalar_plus_point_rowbank_intersection r s hs)
  by_cases hz:Matrix.vecMulVec r s=0
  · rw [hz,Submodule.span_zero_singleton,finrank_bot] at h
    omega
  · rw [finrank_span_singleton hz] at h
    exact h

set_option pp.fullNames true
#print axioms row_col_bank_intersection_line
#print axioms scalar_plus_point_rowbank_intersection
#print axioms scalar_plus_point_rowbank_rank_le_one
end M3Integration
