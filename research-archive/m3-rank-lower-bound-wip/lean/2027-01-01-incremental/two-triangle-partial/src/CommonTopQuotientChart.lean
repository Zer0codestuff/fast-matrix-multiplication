import PointProjectionCapacity

/-! Explicit top-two-row projection coordinates. The two fixed
known labels 9 and10 are independent in the U-zero-mask section;
a fixed additional nonzero top direction contributes exactly one
possible quotient coordinate. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]
local notation "TFwd" => M3Foundation.TwoTriangle.forward

def topProjZ₀ : Fin 6→K:=![0,0,0,0,0,1]
def topProjZ₁ (s:K):Fin 6→K:=![0,-s,1,0,0,0]
def topProjDir (p:Fin 2→K):Fin 6→K:=![-p 0,p 1,0,p 0,0,0]

def topZeroSpan (s:K):Submodule K (Fin 6→K):=Submodule.span K (Set.range (![topProjZ₀,topProjZ₁ s]:Fin 2→Fin 6→K))
def topRatioSpan (s:K) (p:Fin 2→K):Submodule K (Fin 6→K):=Submodule.span K (Set.range (![topProjZ₀,topProjZ₁ s,topProjDir p]:Fin 3→Fin 6→K))

theorem topZeroSpan_le_ratio (s:K) (p:Fin 2→K):topZeroSpan s≤topRatioSpan s p:=by
  apply Submodule.span_le.mpr
  rintro x ⟨i,rfl⟩
  fin_cases i
  · exact Submodule.subset_span ⟨0,rfl⟩
  · exact Submodule.subset_span ⟨1,rfl⟩

theorem topZeroSpan_rank (s:K):Module.finrank K (topZeroSpan s)=2:=by
  have hli:LinearIndependent K (![topProjZ₀,topProjZ₁ s]:Fin 2→Fin 6→K):=by
    apply linearIndependent_fin2.mpr
    refine ⟨?_,?_⟩
    · intro hz;have he:=congrFun hz (2:Fin 6);simpa [topProjZ₁] using he
    · intro c hc
      have he:=congrFun hc (5:Fin 6)
      simpa [topProjZ₀,topProjZ₁,Pi.smul_apply] using he
  rw [topZeroSpan,finrank_span_eq_card hli,Fintype.card_fin]

theorem topRatioSpan_rank_le (s:K) (p:Fin 2→K):Module.finrank K (topRatioSpan s p)≤3:=by
  have h:=LinearMap.finrank_range_le (bankMap (K:=K) (![topProjZ₀,topProjZ₁ s,topProjDir p]:Fin 3→Fin 6→K))
  rw [bankMap_range,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at h
  exact h

theorem topProjection_formula (M:Mat3 K) (s:K) (h0:M 0 0=-M 1 0) (h1:M 1 1=0):
    topTwoRows M=M 1 2 • topProjZ₀+M 0 2 • topProjZ₁ s+topProjDir (maskEval (TFwd s) M):=by
  funext i;fin_cases i <;>simp [topTwoRows,topProjZ₀,topProjZ₁,topProjDir,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,h0,h1,maskEval,M3Foundation.TwoTriangle.forward,M3Foundation.TwoTriangle.ev_add,M3Foundation.TwoTriangle.ev_smul,
    M3Foundation.TwoTriangle.ev_coord] <;>ring

theorem topProjection_zero_mem (M:Mat3 K) (s:K) (h0:M 0 0=-M 1 0) (h1:M 1 1=0)
    (hz:maskEval (TFwd s) M=0):topTwoRows M∈topZeroSpan s:=by
  rw [topProjection_formula M s h0 h1,hz]
  have he:topProjDir (0:Fin 2→K)=0:=by funext i;fin_cases i <;>simp [topProjDir]
  rw [he,add_zero]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0,rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1,rfl⟩))

theorem topProjection_ratio_mem (M:Mat3 K) (s:K) (h0:M 0 0=-M 1 0) (h1:M 1 1=0)
    (p:Fin 2→K) (hr:maskEval (TFwd s) M∈K∙p):topTwoRows M∈topRatioSpan s p:=by
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hr
  rw [topProjection_formula M s h0 h1,←hc]
  have he:topProjDir (c • p)=c • topProjDir p:=by
    funext j;fin_cases j <;>simp [topProjDir,Pi.smul_apply,smul_eq_mul] <;>ring
  rw [he]
  apply Submodule.add_mem
  · apply Submodule.add_mem
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0,rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1,rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2,rfl⟩)

def projectedTopMask (s:K):(Fin 6→K)→ₗ[K](Fin 2→K) where
  toFun z:=![z 3,z 1+s*z 2]
  map_add' x y:=by funext i;fin_cases i <;>simp [Pi.add_apply] <;>ring
  map_smul' c x:=by funext i;fin_cases i <;>simp [Pi.smul_apply,smul_eq_mul] <;>ring

theorem projectedTopMask_eq (s:K) (M:Mat3 K):projectedTopMask s (topTwoRows M)=maskEval (TFwd s) M:=by
  funext i;fin_cases i <;>simp [projectedTopMask,topTwoRows,maskEval,M3Foundation.TwoTriangle.forward,
    M3Foundation.TwoTriangle.ev_add,M3Foundation.TwoTriangle.ev_smul,M3Foundation.TwoTriangle.ev_coord]

theorem projectedTopMask_zeroSpan (s:K):topZeroSpan s≤(projectedTopMask s).ker:=by
  apply Submodule.span_le.mpr
  rintro z ⟨i,rfl⟩
  apply LinearMap.mem_ker.mpr
  fin_cases i <;>funext j <;>fin_cases j <;>simp [projectedTopMask,topProjZ₀,topProjZ₁] <;>ring

theorem quotient_top_nonzero_adds_dimension (s:K) (H:Submodule K (Fin 6→K))
    (hH:topZeroSpan s≤H) (z:Fin 6→K) (hz:z∈H) (hp:projectedTopMask s z≠0):3≤Module.finrank K H:=by
  have hn:z∉topZeroSpan s:=fun he=>hp (LinearMap.mem_ker.mp (projectedTopMask_zeroSpan s he))
  have hne:topZeroSpan s≠H:=fun he=>hn (he.symm ▸ hz)
  have hlt:topZeroSpan s<H:=lt_of_le_of_ne hH hne
  have he:=Submodule.finrank_lt_finrank_of_lt hlt
  rw [topZeroSpan_rank] at he
  omega

#print axioms topZeroSpan_rank
#print axioms topProjection_zero_mem
#print axioms topProjection_ratio_mem
#print axioms quotient_top_nonzero_adds_dimension
end M3TwoTriangle
