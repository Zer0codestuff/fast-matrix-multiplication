import NormalCommonRowChoice
import RankOnePairGeometry
import MatrixLLD
import MMRank.RankOneMatrixSpaces
/-! Elementary rank-one normal spaces and the first rank-two point of
an upper-rank-two row evaluation space. -/
namespace M3Foundation
open scoped BigOperators Matrix
open M3Conductor M3Native M3Pointcap
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem outer_nonzero_factors (C:Matrix (Fin 3) (Fin 3) K) (hC:C≠0) (hr:C.rank≤1):
    ∃ a r:Fin 3→K,a≠0∧r≠0∧C=Matrix.vecMulVec a r:=by
  obtain ⟨a,r,he⟩:=MMRank.exists_vecMulVec_of_rank_le_one C hr
  have ha:a≠0:=by intro hz;apply hC;rw [← he,hz,Matrix.zero_vecMulVec]
  have hr':r≠0:=by intro hz;apply hC;rw [← he,hz,Matrix.vecMulVec_zero]
  exact ⟨a,r,ha,hr',he.symm⟩

theorem outer_mem_columnBank_of_line (a b r:Fin 3→K) (ha:a≠0)
    (he:K∙a=K∙b):Matrix.vecMulVec b r∈normalColumnBank a:=by
  have hh:b∈K∙a:=by rw [he];exact Submodule.mem_span_singleton_self _
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hh
  refine ⟨c • r,?_⟩
  ext p q
  rw [← hc]
  change a p*(c*r q)=(c*a p)*r q
  ring

theorem outer_mem_rowBank_of_line (a r s:Fin 3→K) (he:K∙r=K∙s):
    Matrix.vecMulVec a s∈rowOnlyBank (P:=Fin 3) (K∙r):=by
  intro p
  change a p • s∈K∙r
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

theorem normal_rankone_space_rectangular
    (N:Submodule K (Matrix (Fin 3) (Fin 3) K)) (hN:Module.finrank K N=3)
    (hRank:∀ C∈N,C.rank≤1):
    (∃ a:Fin 3→K,a≠0∧N=normalColumnBank a)∨
    (∃ r:Fin 3→K,r≠0∧N=rowOnlyBank (P:=Fin 3) (K∙r)):=by
  classical
  have hN0:N≠⊥:=by intro he;rw [he,finrank_bot] at hN;omega
  obtain ⟨C,hC,hC0⟩:=N.ne_bot_iff.mp hN0
  rcases MMRank.rank_le_one_space_common_factor N hRank with ⟨a,ha⟩|⟨r,hr⟩
  · left
    have ha0:a≠0:=by
      intro hz
      obtain ⟨r,he⟩:=ha C hC
      rw [hz,Matrix.zero_vecMulVec] at he
      exact hC0 he.symm
    have hle:N≤normalColumnBank a:=fun D hD=>ha D hD
    exact ⟨a,ha0,Submodule.eq_of_le_of_finrank_le hle (by rw [hN,normalColumnBank_finrank a ha0,Fintype.card_fin])⟩
  · right
    have hr0:r≠0:=by
      intro hz
      obtain ⟨a,he⟩:=hr C hC
      rw [hz,Matrix.vecMulVec_zero] at he
      exact hC0 he.symm
    have hle:N≤rowOnlyBank (P:=Fin 3) (K∙r):=by
      intro D hD p
      obtain ⟨a,he⟩:=hr D hD
      rw [← he]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    exact ⟨r,hr0,Submodule.eq_of_le_of_finrank_le hle (by rw [hN,rowOnlyBank_finrank,finrank_span_singleton hr0,Fintype.card_fin,mul_one])⟩

set_option backward.isDefEq.respectTransparency false in
theorem normal_row_eval_rank_two_exists
    (N:Submodule K (Matrix (Fin 3) (Fin 3) K)) (hN:Module.finrank K N=3)
    (hrectCol:∀ a:Fin 3→K,a≠0→N≠normalColumnBank a)
    (hrectRow:∀ r:Fin 3→K,r≠0→N≠rowOnlyBank (P:=Fin 3) (K∙r)) :
    ∃ s:Fin 3→K,2≤Module.finrank K (normalRowEvaluation N s).range := by
  by_contra! h
  have hCross(C D:N) (s:Fin 3→K) (a b:Fin 3):
      (C.val.transpose.mulVec s) a*(D.val.transpose.mulVec s) b=
      (C.val.transpose.mulVec s) b*(D.val.transpose.mulVec s) a:=by
    let R:=(normalRowEvaluation N s).range
    have hC:Matrix.vecMul s C.val∈R:=⟨C,rfl⟩
    have hD:Matrix.vecMul s D.val∈R:=⟨D,rfl⟩
    by_cases hz:Matrix.vecMul s C.val=0
    · have hCt:C.val.transpose.mulVec s=0:=by simpa [Matrix.mulVec_transpose] using hz
      simp [hCt]
    · have hline:K∙(Matrix.vecMul s C.val)=R:=by
        apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hC)
        rw [finrank_span_singleton hz]
        exact Nat.le_of_lt_succ (h s)
      rw [← hline] at hD
      obtain ⟨d,hd⟩:=Submodule.mem_span_singleton.mp hD
      have he:D.val.transpose.mulVec s=d • C.val.transpose.mulVec s:=by
        simpa [Matrix.mulVec_transpose] using hd.symm
      rw [he]
      simp [Pi.smul_apply,smul_eq_mul]
      ring
  have hRank:∀ C∈N,C.rank≤1:=by
    intro C hC
    by_contra! hC2
    let c:N:=⟨C,hC⟩
    have hNle:N≤K∙C:=by
      intro D hD
      let d:N:=⟨D,hD⟩
      have hct:2≤C.transpose.rank:=by rw [Matrix.rank_transpose];omega
      obtain ⟨z,hz⟩:=matrix_proportional_of_pointwise_cross C.transpose D.transpose hct (hCross c d)
      have hh:=congrArg Matrix.transpose hz
      simp only [Matrix.transpose_transpose,Matrix.transpose_smul] at hh
      exact Submodule.mem_span_singleton.mpr ⟨z,hh.symm⟩
    have hd:=Submodule.finrank_mono hNle
    have hC0:C≠0:=by intro he;rw [he,Matrix.rank_zero] at hC2;omega
    rw [hN,finrank_span_singleton hC0] at hd
    omega
  rcases normal_rankone_space_rectangular N hN hRank with ⟨a,ha,he⟩|⟨r,hr,he⟩
  · exact hrectCol a ha he
  · exact hrectRow r hr he

#print axioms normal_rankone_space_rectangular
#print axioms normal_row_eval_rank_two_exists
end M3Foundation
