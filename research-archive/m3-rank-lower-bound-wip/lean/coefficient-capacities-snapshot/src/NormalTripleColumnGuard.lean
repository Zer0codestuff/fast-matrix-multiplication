import NormalGeometry
import DiagonalCenterFive
/-! Finite linear avoidance of rank-one normal columns for a
three-dimensional nonrectangular normal space. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Conductor M3Native M3Pointcap
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem normal_triple_column_guard
    (N:Submodule K (Matrix (Fin 3) (Fin 3) K)) (hN:Module.finrank K N=3)
    (hrect:∀ r:Fin 3→K,r≠0→N≠rowOnlyBank (P:=Fin 3) (K∙r)) :
    ∃ H:Fin 3→Submodule K (Fin 3→K), (∀ j,H j≠⊤)∧
      ∀ eta:Fin 3→K,(∀ j,eta∉H j)→eta≠0∧Disjoint N (normalColumnBank eta) := by
  classical
  by_cases hn:normalRankOneColumns N=⊤
  · let X:Set (Fin 3→K):={a|∃ r:Fin 3→K,r≠0∧Matrix.vecMulVec a r∈N}
    obtain ⟨v,hv,hspan,hli⟩:=Submodule.exists_fun_fin_finrank_span_eq K X
    have hd:Module.finrank K (Submodule.span K X)=3:=by
      change Module.finrank K (normalRankOneColumns N)=3
      rw [hn,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
    let e:=finCongr hd.symm
    let a:Fin 3→Fin 3→K:=v ∘ e
    have ha:LinearIndependent K a:=hli.comp _ e.injective
    have hX(j:Fin 3):a j∈X:=hv (e j)
    choose r hr0 hrN using hX
    have haSpan:Submodule.span K (Set.range a)=⊤:=by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card ha,Fintype.card_fin,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
    let A:=Module.Basis.mk ha (by rw [haSpan])
    have hAx(j:Fin 3):A j=a j:=by simp [A]
    let M:Fin 3→N:=fun j=>⟨Matrix.vecMulVec (a j) (r j),hrN j⟩
    have hproper(j:Fin 3):(dotLin (r j)).ker≠⊤:=by
      intro he
      exact hr0 j (dotLin_injective (by simpa using LinearMap.ker_eq_top.mp he))
    obtain ⟨x,hx⟩:=exists_avoid_fintype (fun j=>(dotLin (r j)).ker) hproper
    have hweight(j:Fin 3):dotProduct (r j) x≠0:=fun he=>hx j (LinearMap.mem_ker.mpr he)
    let L : N→ₗ[K](Fin 3→K):=(rightApply (S:=Fin 3) x).comp N.subtype
    have hLM(j:Fin 3):L (M j)=dotProduct (r j) x • a j:=by
      change (Matrix.vecMulVec (a j) (r j)).mulVec x=_
      rw [Matrix.vecMulVec_mulVec,op_smul_eq_smul]
    have hMi:LinearIndependent K M:=by
      apply LinearIndependent.of_comp L
      have hh:=ha.units_smul (fun j=>(Units.mk0 _ (hweight j)))
      convert hh using 1
      funext j
      exact hLM j
    have hmSpan:Submodule.span K (Set.range M)=⊤:=by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hMi,Fintype.card_fin,hN]
    let B:=Module.Basis.mk hMi (by rw [hmSpan])
    have hB(j:Fin 3):B j=M j:=by simp [B]
    let H:Fin 3→Submodule K (Fin 3→K):=fun j=>(A.coord j).ker
    have hH(j:Fin 3):H j≠⊤:=by
      intro he
      have hz:=LinearMap.congr_fun (LinearMap.ker_eq_top.mp he) (A j)
      simp at hz
    refine ⟨H,hH,?_⟩
    intro eta heta
    have hη(j:Fin 3):A.coord j eta≠0:=fun he=>heta j (LinearMap.mem_ker.mpr he)
    have heta0:eta≠0:=fun he=>heta 0 (he.symm ▸ (H 0).zero_mem)
    refine ⟨heta0,?_⟩
    apply disjoint_iff_inf_le.mpr
    intro C hC
    change C=0
    obtain ⟨r',hC'⟩:=hC.2
    have he:Matrix.vecMulVec eta r'=C:=hC'
    by_cases hr':r'=0
    · rw [← he,hr']; simp
    let c:N:=⟨C,hC.1⟩
    have hsum:∑ j,B.repr c j • Matrix.vecMulVec (a j) (r j)=C:=by
      have hh:=congrArg (fun z:N=>z.val) (B.sum_repr c)
      change N.subtype (∑ j,(B.repr c) j • B j)=_ at hh
      rw [map_sum] at hh
      simp only [map_smul] at hh
      simpa only [hB,M,Submodule.subtype_apply] using hh
    have hrow(j:Fin 3):B.repr c j • r j=A.coord j eta • r' := by
      funext k
      let F:Matrix (Fin 3) (Fin 3) K→ₗ[K]K:={
        toFun C:=A.coord j (fun i=>C i k)
        map_add' C E:=by
          change A.coord j ((fun i=>C i k)+(fun i=>E i k))=_
          exact map_add (A.coord j) _ _
        map_smul' c C:=by
          change A.coord j (c • (fun i=>C i k))=_
          exact map_smul (A.coord j) _ _ }
      have hh:=congrArg F (hsum.trans he.symm)
      rw [map_sum] at hh
      simp only [map_smul] at hh
      have hF(l:Fin 3):F (Matrix.vecMulVec (a l) (r l))=if j=l then r l k else 0:=by
        change A.coord j (fun i=>a l i*r l k)=_
        rw [show (fun i=>a l i*r l k)=r l k • a l from by funext i; exact mul_comm _ _,map_smul,← hAx l]
        by_cases h:j=l <;> simp [Module.Basis.coord_apply,Finsupp.single_apply,h,eq_comm]
      have hF':F (Matrix.vecMulVec eta r')=r' k*A.coord j eta:=by
        change A.coord j (fun i=>eta i*r' k)=_
        rw [show (fun i=>eta i*r' k)=r' k • eta from by funext i; exact mul_comm _ _,map_smul,smul_eq_mul]
      simp_rw [hF,hF'] at hh
      simpa [smul_eq_mul,eq_comm,mul_comm (r' k)] using hh
    have hμ(j:Fin 3):B.repr c j≠0:=by
      intro hz
      have hh:=hrow j
      rw [hz,zero_smul] at hh
      exact hr' ((smul_eq_zero.mp hh.symm).resolve_left (hη j))
    have hrLine(j:Fin 3):r j∈K∙r':=by
      refine Submodule.mem_span_singleton.mpr ⟨A.coord j eta/(B.repr c j),?_⟩
      funext k
      have hh:=congrFun (hrow j) k
      change B.repr c j*r j k=A.coord j eta*r' k at hh
      change (A.coord j eta/(B.repr c j))*r' k=r j k
      field_simp [hμ j]
      linear_combination -hh
    have hle:N≤rowOnlyBank (P:=Fin 3) (K∙r'):=by
      intro Y hY
      let y:N:=⟨Y,hY⟩
      have hh:=congrArg (fun z:N=>z.val) (B.sum_repr y)
      change N.subtype (∑ j,(B.repr y) j • B j)=_ at hh
      rw [map_sum] at hh
      simp only [map_smul] at hh
      change (∑ j,(B.repr y) j • (B j).val)=Y at hh
      rw [← hh]
      apply Submodule.sum_mem
      intro j hj
      apply Submodule.smul_mem
      rw [hB j]
      intro p
      change a j p • r j∈K∙r'
      exact Submodule.smul_mem _ _ (hrLine j)
    have hE:N=rowOnlyBank (P:=Fin 3) (K∙r'):=by
      apply Submodule.eq_of_le_of_finrank_le hle
      rw [hN,rowOnlyBank_finrank,finrank_span_singleton hr',Fintype.card_fin,mul_one]
    exact (hrect r' hr' hE).elim
  · refine ⟨fun _=>normalRankOneColumns N,fun _=>hn,?_⟩
    intro eta heta
    exact ⟨fun he=>heta 0 (he.symm ▸ (normalRankOneColumns N).zero_mem),normalColumnBank_disjoint N eta (heta 0)⟩

#print axioms normal_triple_column_guard
end M3Foundation
