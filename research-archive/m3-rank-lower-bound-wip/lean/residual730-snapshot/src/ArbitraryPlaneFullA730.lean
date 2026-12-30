import ArbitraryPlaneCount730
import ProjectedPairForbidden730
import ChartFrames730
import StationaryRanks
import Weighted233AtomProducts
/-! Full A station projects to exactly two dimensions modulo an
arbitrary physical V-row bank. No C-station assumption. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem point_row_intersection730 (q r:(Fin 3→K)) (hq:q≠0) (hr:r≠0):
    pointBank (Q:=Fin 3) q⊓rowOnlyBank (P:=Fin 3) (K∙r)=K∙Matrix.vecMulVec q r:=by
  apply le_antisymm
  · intro M hM
    by_cases hz:M=0
    · rw [hz];exact Submodule.zero_mem _
    obtain ⟨s,hs⟩:=pointBank_outer_exists q M hM.1
    have hh:M.transpose∈pointBank r:=hM.2
    obtain ⟨a,ha⟩:=pointBank_outer_exists r M.transpose hh
    have ha':M=Matrix.vecMulVec a r:=by
      have he:=congrArg Matrix.transpose ha
      simpa only [Matrix.transpose_transpose,Matrix.transpose_vecMulVec] using he
    obtain ⟨c,hc,he⟩:=dyad_intersection M q r hq hr hz ⟨s,hs⟩ ⟨a,ha'⟩
    exact Submodule.mem_span_singleton.mpr ⟨c,he.symm⟩
  · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    constructor
    · exact pointBank_outer730 q r
    · change (Matrix.vecMulVec q r).transpose∈pointBank r
      rw [Matrix.transpose_vecMulVec]
      exact pointBank_outer730 r q

theorem point_row_sum_finrank730 (q r:(Fin 3→K)) (hq:q≠0) (hr:r≠0):
    Module.finrank K ↥(rowOnlyBank (P:=Fin 3) (K∙r)⊔pointBank (Q:=Fin 3) q)=5:=by
  have he:=Submodule.finrank_sup_add_finrank_inf_eq (pointBank (Q:=Fin 3) q) (rowOnlyBank (P:=Fin 3) (K∙r))
  have hnon:Matrix.vecMulVec q r≠0:=dyad_ne_zero q r hq hr
  rw [point_row_intersection730 q r hq hr,finrank_span_singleton hnon,
    pointBank_finrank q hq,rowOnlyBank_finrank,finrank_span_singleton hr,Fintype.card_fin,mul_one] at he
  rw [sup_comm]
  omega

theorem fullA_exterior_rank730 {T:Tape730 (K:=K)} (h:T.BrentExact)
    (q p r:(Fin 3→K)) (hq:q≠0) (hp:p≠0) (hr:r≠0)
    (G:Finset (Fin 21)) (hg:activeSlice T.rotate (Matrix.vecMulVec q p)=G) (h3:G.card=3):
    Module.finrank K (exteriorBeta T r G).range=2:=by
  have hV:activeV T G=pointBank q:=by
    change activeU T.rotate G=pointBank q
    rw [←hg]
    exact rankOne_support3_bank h.rotate q p hq hp (by simp) (by rwa [hg])
  have he:=exterior_beta_rank_rowbank T r hr G
  rw [hV,point_row_sum_finrank730 q r hq hr,Fintype.card_fin] at he
  omega

#print axioms point_row_intersection730
#print axioms point_row_sum_finrank730
#print axioms fullA_exterior_rank730
end M3Low223
