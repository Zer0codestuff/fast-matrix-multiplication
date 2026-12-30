import RankTwoCrossGraphSpace
/-! Full upper cross and nonzero lower cross give a three-dimensional
alternating matrix space after a fixed invertible left gauge. -/
namespace M3Native
open scoped BigOperators Matrix
open M3Foundation M3Conductor M3Pointcap
variable {K:Type*} [Field K] [Infinite K]

set_option backward.isDefEq.respectTransparency false in
theorem rankTwo_full_b_alternating_gauge
    (L:Submodule K (Matrix (Fin 3) (Fin 3) K)) (hL:Module.finrank K L≤3)
    (hDiag:rankTwoDiag∈L) (hSing:∀ M∈L,M.det=0)
    (hB:Function.Surjective (rankTwoB.domRestrict L))
    (hC:∃ M∈L,rankTwoC M≠0) :
    Module.finrank K L=3 ∧ ∃ P:Matrix (Fin 3) (Fin 3) K,P.det≠0∧
      ∀ M∈L,∃ a x y:K,P*M= !![0,a,y;-a,0,-x;-y,x,0] := by
  classical
  obtain ⟨κ,hκ⟩:=rankTwo_b_full_graph L hDiag hSing hB
  have hκ0:κ≠0:=by
    intro hz
    obtain ⟨M,hM,hC0⟩:=hC
    apply hC0
    rw [hκ M hM,hz]
    simp
  obtain ⟨M0,hM0⟩:=hB (Pi.single 0 1)
  obtain ⟨M1,hM1⟩:=hB (Pi.single 1 1)
  have hB0:rankTwoB M0.val=Pi.single 0 1:=hM0
  have hB1:rankTwoB M1.val=Pi.single 1 1:=hM1
  have hC0:rankTwoC M0.val=![0,κ]:=by rw [hκ _ M0.property,hB0];simp [Pi.single_apply]
  have hC1:rankTwoC M1.val=![-κ,0]:=by rw [hκ _ M1.property,hB1];simp [Pi.single_apply]
  have hd0:M0.val 2 2=0:=(rankTwo_det_singular_line M0.val (fun t=>hSing _ (L.add_mem M0.property (L.smul_mem t hDiag)))).1
  have hd1:M1.val 2 2=0:=(rankTwo_det_singular_line M1.val (fun t=>hSing _ (L.add_mem M1.property (L.smul_mem t hDiag)))).1
  let f:Fin 3→Matrix (Fin 3) (Fin 3) K:=![rankTwoDiag,M0.val,M1.val]
  have hli:LinearIndependent K f:=by
    apply Fintype.linearIndependent_iff.mpr
    intro c he j
    have hh:=congrArg (rankTwoB (K:=K)) he
    rw [map_sum,map_zero] at hh
    simp only [map_smul,Fin.sum_univ_three,f,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons] at hh
    have hbD:rankTwoB (rankTwoDiag (K:=K))=0:=by funext k;fin_cases k <;>simp [rankTwoB,rankTwoDiag]
    change c 0 • rankTwoB rankTwoDiag+c 1 • rankTwoB M0.val+c 2 • rankTwoB M1.val=0 at hh
    rw [hbD,hB0,hB1,smul_zero,zero_add] at hh
    have hc1:c 1=0:=by simpa [Pi.single_apply,Pi.smul_apply,smul_eq_mul] using congrFun hh 0
    have hc2:c 2=0:=by simpa [Pi.single_apply,Pi.smul_apply,smul_eq_mul] using congrFun hh 1
    have hc0:c 0=0:=by
      rw [Fin.sum_univ_three,hc1,hc2,zero_smul,zero_smul,add_zero,add_zero] at he
      have hz:=congrFun (congrFun he 0) 0
      simpa [f,rankTwoDiag,Matrix.smul_apply,smul_eq_mul] using hz
    fin_cases j <;> assumption
  have hspan:Submodule.span K (Set.range f)=L:=by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      fin_cases j <;> first | exact hDiag | exact M0.property | exact M1.property
    · rw [finrank_span_eq_card hli,Fintype.card_fin]
      exact hL
  let B:Matrix (Fin 2) (Fin 2) K:=fun i j=>M0.val i.castSucc j.castSucc
  let C:Matrix (Fin 2) (Fin 2) K:=fun i j=>M1.val i.castSucc j.castSucc
  have hChart(a x y:K):rankTwoGraphChart B C κ a x y=a • rankTwoDiag+x • M0.val+y • M1.val:=by
    have hb00:M0.val 0 2=1:=by simpa [rankTwoB] using congrFun hB0 0
    have hb01:M0.val 1 2=0:=by simpa [rankTwoB] using congrFun hB0 1
    have hb10:M1.val 0 2=0:=by simpa [rankTwoB] using congrFun hB1 0
    have hb11:M1.val 1 2=1:=by simpa [rankTwoB] using congrFun hB1 1
    have hc00:M0.val 2 0=0:=congrFun hC0 0
    have hc01:M0.val 2 1=κ:=congrFun hC0 1
    have hc10:M1.val 2 0=-κ:=congrFun hC1 0
    have hc11:M1.val 2 1=0:=congrFun hC1 1
    ext i j;fin_cases i <;> fin_cases j <;>
      simp [rankTwoGraphChart,rankTwoDiag,Matrix.diagonal_apply,Matrix.smul_apply,Matrix.add_apply,
        B,C,hb00,hb01,hb10,hb11,hc00,hc01,hc10,hc11,hd0,hd1] <;> ring
  have hChartSing(a x y:K):(rankTwoGraphChart B C κ a x y).det=0:=by
    apply hSing
    rw [hChart]
    exact L.add_mem (L.add_mem (L.smul_mem _ hDiag) (L.smul_mem _ M0.property)) (L.smul_mem _ M1.property)
  let P:=rankTwoGraphRotate κ*rankTwoGraphShear B C κ
  have hP:P.det≠0:=by rw [Matrix.det_mul,rankTwoGraphRotate_det,rankTwoGraphShear_det,mul_one];exact inv_ne_zero hκ0
  have hL3:Module.finrank K L=3:=by rw [← hspan,finrank_span_eq_card hli,Fintype.card_fin]
  refine ⟨hL3,P,hP,?_⟩
  intro M hM
  rw [← hspan] at hM
  obtain ⟨c,hc⟩:=(Submodule.mem_span_range_iff_exists_fun K).mp hM
  have he:M=rankTwoGraphChart B C κ (c 0) (c 1) (c 2):=by
    rw [hChart,← hc,Fin.sum_univ_three]
    rfl
  rw [he]
  refine ⟨c 0+B 0 0*c 1+C 1 1*c 2,c 1,c 2,?_⟩
  exact rankTwoGraphChart_alternating B C κ hκ0 hChartSing _ _ _

#print axioms rankTwo_full_b_alternating_gauge
end M3Native
