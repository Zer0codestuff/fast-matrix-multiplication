import TwoTrianglePhysicalChart
import PlaneSelectors

/-! Native double projection through the common third physical axis:
only two old solo matrices can survive, so each ten-label residual
bank has literal span at least seven. This is a true physical span
bound, not an assumed code dimension. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
local notation "STape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) TriangleSlots

def bankSpan (v:Fin 10→Mat3 K):Submodule K (Mat3 K):=Submodule.span K (Set.range v)

theorem beta_outer_right (T:STape) (s q:Vec3 K) (i:TriangleSlots):
    T.beta (dyad s q) i=dotProduct q ((T.V i).mulVec s):=
  M3PlaneFilter.alpha_outer_eval T.rotate s q i

theorem third_probe_rank_lower {T:STape} (h:T.BrentExact) (j k:Fin 11)
    (hz:∀i:Fin 11,i≠j→i≠k→(T.V (Sum.inl i)).mulVec ![0,0,1]=0∨
      wRow T ![0,0,1] (Sum.inl i)=0):
    7≤Module.finrank K (bankSpan (fun i:Fin 10=>T.U (Sum.inr i))) :=by
  classical
  let X:=bankSpan (fun i:Fin 10=>T.U (Sum.inr i))
  let f:Fin 2→Mat3 K:=![T.U (Sum.inl j),T.U (Sum.inl k)]
  let Y:=Submodule.span K (Set.range f)
  let H:=X⊔Y
  have hdyad:∀a q:Vec3 K,dyad a q∈H:=by
    intro a q
    let C:Mat3 K:=dyad a ![0,0,1]
    let B:Mat3 K:=dyad ![0,0,1] q
    have he:C*B=dyad a q:=by
      rw [show C=dyad a ![0,0,1] from rfl,show B=dyad ![0,0,1] q from rfl,dyad_mul]
      simp [dotProduct,Fin.sum_univ_succ]
    rw [←he,←h.mul_cycleCB C B]
    apply Submodule.sum_mem
    intro z hz'
    rcases z with i|i
    · by_cases hi:i=j
      · subst i
        apply Submodule.smul_mem
        apply (show Y≤H from le_sup_right)
        exact Submodule.subset_span ⟨0,rfl⟩
      · by_cases hik:i=k
        · subst i
          apply Submodule.smul_mem
          apply (show Y≤H from le_sup_right)
          exact Submodule.subset_span ⟨1,rfl⟩
        · rcases hz i hi hik with hv|hw
          · have hb:T.beta B (Sum.inl i)=0:=by
              rw [show B=dyad ![0,0,1] q from rfl,beta_outer_right,hv,dotProduct_zero]
            rw [hb,zero_mul,zero_smul];exact Submodule.zero_mem _
          · have hc:T.gamma C (Sum.inl i)=0:=by
              rw [show C=Matrix.vecMulVec a ![0,0,1] from rfl,gamma_outer_wRow,hw,zero_dotProduct]
            rw [hc,mul_zero,zero_smul];exact Submodule.zero_mem _
    · apply Submodule.smul_mem
      apply (show X≤H from le_sup_left)
      exact Submodule.subset_span ⟨i,rfl⟩
  have htop:H=⊤:=by
    apply top_unique
    intro A hA
    have he:A=∑ j:Fin 3,dyad (A.col j) (basisE j):=by
      ext p q
      simp [dyad,Matrix.vecMulVec_apply,Matrix.col,Matrix.transpose_apply,basisE,Pi.single_apply,Matrix.sum_apply,mul_ite]
    rw [he]
    exact Submodule.sum_mem _ (fun j _=>hdyad (A.col j) (basisE j))
  have hydim:Module.finrank K Y≤2:=by
    have he:=LinearMap.finrank_range_le (bankMap (K:=K) f)
    rw [bankMap_range,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at he
    exact he
  have hd:=Submodule.finrank_sup_add_finrank_inf_eq X Y
  change Module.finrank K H+Module.finrank K ↥(X⊓Y)=Module.finrank K X+Module.finrank K Y at hd
  rw [htop,finrank_top,Module.finrank_matrix,Fintype.card_fin,Module.finrank_self,mul_one] at hd
  change 7≤Module.finrank K X
  omega

#print axioms third_probe_rank_lower
end M3TwoTriangle
