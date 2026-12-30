import RankTwoFullGraphGauge
import RankTwoCrossCompression
/-! Elementary all-field-over-infinite scalar classification of a singular
three-dimensional matrix space containing diag(1,1,0).  The alternatives
are common kernel, common image, a rank-two compression, or alternating
space after an invertible left gauge.  No external classification theorem. -/
namespace M3Native
open scoped BigOperators Matrix
open M3Foundation M3Conductor M3Pointcap
variable {K:Type*} [Field K] [Infinite K]

theorem submodule_fin2_one_line (H:Submodule K (Fin 2→K))
    (hH:Module.finrank K H=1):∃ b:Fin 2→K,b≠0∧H=K∙b := by
  have hn:H≠⊥:=by intro he;rw [he,finrank_bot] at hH;omega
  obtain ⟨b,hb,hb0⟩:=H.ne_bot_iff.mp hn
  refine ⟨b,hb0,?_⟩
  symm
  apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hb)
  rw [hH,finrank_span_singleton hb0]

set_option backward.isDefEq.respectTransparency false in
theorem rankTwo_space_classify
    (L:Submodule K (Matrix (Fin 3) (Fin 3) K)) (hL:Module.finrank K L≤3)
    (hDiag:rankTwoDiag∈L) (hSing:∀ M∈L,M.det=0):
    (∃ x:Fin 3→K,x≠0∧∀ M∈L,M.mulVec x=0) ∨
    (∃ x:Fin 3→K,x≠0∧∀ M∈L,Matrix.vecMul x M=0) ∨
    (∃ x y u:Fin 3→K,LinearIndependent K (![x,y]:Fin 2→Fin 3→K)∧u≠0∧
      ∀ M∈L,M.mulVec x∈K∙u∧M.mulVec y∈K∙u) ∨
    (Module.finrank K L=3 ∧ ∃ P:Matrix (Fin 3) (Fin 3) K,P.det≠0∧
      ∀ M∈L,∃ a x y:K,P*M= !![0,a,y;-a,0,-x;-y,x,0]) := by
  classical
  let B:=L.map (rankTwoB (K:=K))
  let C:=L.map (rankTwoC (K:=K))
  have hB2:Module.finrank K B≤2:=by simpa using Submodule.finrank_le B
  have hC2:Module.finrank K C≤2:=by simpa using Submodule.finrank_le C
  have h22(M:Matrix (Fin 3) (Fin 3) K)(hM:M∈L):M 2 2=0:=
    (rankTwo_det_singular_line M (fun t=>hSing _ (L.add_mem hM (L.smul_mem t hDiag)))).1
  by_cases hB0:B=⊥
  · left
    refine ⟨Pi.single 2 1,by simp,?_⟩
    intro M hM
    have hb:rankTwoB M∈B:=⟨M,hM,rfl⟩
    rw [hB0,Submodule.mem_bot] at hb
    have h0:M 0 2=0:=congrFun hb 0
    have h1:M 1 2=0:=congrFun hb 1
    funext j;fin_cases j <;>simp [Matrix.mulVec,dotProduct,Pi.single_apply,h0,h1,h22 M hM]
  right
  by_cases hC0:C=⊥
  · left
    refine ⟨Pi.single 2 1,by simp,?_⟩
    intro M hM
    have hc:rankTwoC M∈C:=⟨M,hM,rfl⟩
    rw [hC0,Submodule.mem_bot] at hc
    have h0:M 2 0=0:=congrFun hc 0
    have h1:M 2 1=0:=congrFun hc 1
    funext j;fin_cases j <;>simp [Matrix.vecMul,dotProduct,Pi.single_apply,h0,h1,h22 M hM]
  right
  have hBpos:0<Module.finrank K B:=by by_contra! h; exact hB0 (Submodule.finrank_eq_zero.mp (by omega))
  have hCpos:0<Module.finrank K C:=by by_contra! h; exact hC0 (Submodule.finrank_eq_zero.mp (by omega))
  have hBw:B≠⊥:=hB0
  have hCw:C≠⊥:=hC0
  obtain ⟨b,hb,hb0⟩:=B.ne_bot_iff.mp hBw
  obtain ⟨c,hc,hc0⟩:=C.ne_bot_iff.mp hCw
  obtain ⟨Mb,hMb,hbM⟩:=hb
  obtain ⟨Mc,hMc,hcM⟩:=hc
  have hBfull:Module.finrank K B=2→Function.Surjective (rankTwoB.domRestrict L):=by
    intro hd
    have ht:B=⊤:=Submodule.eq_top_of_finrank_eq (by simpa using hd)
    intro v
    obtain ⟨M,hM,hv⟩:v∈B:=by rw [ht];exact Submodule.mem_top
    exact ⟨⟨M,hM⟩,hv⟩
  have hCfull:Module.finrank K C=2→Function.Surjective (rankTwoC.domRestrict L):=by
    intro hd
    have ht:C=⊤:=Submodule.eq_top_of_finrank_eq (by simpa using hd)
    intro v
    obtain ⟨M,hM,hv⟩:v∈C:=by rw [ht];exact Submodule.mem_top
    exact ⟨⟨M,hM⟩,hv⟩
  by_cases hBdim:Module.finrank K B=2
  · right
    exact rankTwo_full_b_alternating_gauge L hL hDiag hSing (hBfull hBdim) ⟨Mc,hMc,hcM.symm ▸ hc0⟩
  by_cases hCdim:Module.finrank K C=2
  · right
    let L':=L.map ((Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap)
    have hDiag':rankTwoDiag∈L':=⟨rankTwoDiag,hDiag,by ext i j;fin_cases i <;>fin_cases j <;>simp [rankTwoDiag,Matrix.diagonal_apply]⟩
    have hSing':∀ M∈L',M.det=0:=by
      rintro M ⟨A,hA,rfl⟩
      change A.transpose.det=0
      rw [Matrix.det_transpose,hSing A hA]
    have hB':Function.Surjective (rankTwoB.domRestrict L'):=by
      intro v
      obtain ⟨M,hM⟩:=hCfull hCdim v
      refine ⟨⟨M.val.transpose,⟨M.val,M.property,rfl⟩⟩,?_⟩
      change rankTwoB M.val.transpose=v
      exact hM
    obtain ⟨κ,hκ⟩:=rankTwo_b_full_graph L' hDiag' hSing' hB'
    have hg(M:Matrix (Fin 3) (Fin 3) K)(hM:M∈L):rankTwoB M= ![-κ*(rankTwoC M 1),κ*(rankTwoC M 0)]:=
      hκ M.transpose ⟨M,hM,rfl⟩
    have hκ0:κ≠0:=by
      intro hz
      have hh:=hg Mb hMb
      rw [hbM,hz] at hh
      apply hb0
      funext j;fin_cases j
      · have hz:=congrFun hh 0
        change b 0= -0*rankTwoC Mb 1 at hz
        simpa using hz
      · have hz:=congrFun hh 1
        change b 1=0*rankTwoC Mb 0 at hz
        simpa using hz
    have hBs:Function.Surjective (rankTwoB.domRestrict L):=by
      intro v
      obtain ⟨M,hM⟩:=hCfull hCdim ![v 1/κ,-v 0/κ]
      refine ⟨M,?_⟩
      change rankTwoB M.val=v
      rw [hg M.val M.property]
      change rankTwoC M.val=_ at hM
      rw [hM]
      funext j;fin_cases j <;> simp <;> field_simp [hκ0] <;> ring
    exact rankTwo_full_b_alternating_gauge L hL hDiag hSing hBs ⟨Mc,hMc,hcM.symm ▸ hc0⟩
  left
  obtain ⟨b',hb',hBe⟩:=submodule_fin2_one_line B (by omega)
  obtain ⟨c',hc',hCe⟩:=submodule_fin2_one_line C (by omega)
  have hBline:∀ M∈L,rankTwoB M∈K∙b':=by intro M hM;rw [← hBe];exact ⟨M,hM,rfl⟩
  have hCline:∀ M∈L,rankTwoC M∈K∙c':=by intro M hM;rw [← hCe];exact ⟨M,hM,rfl⟩
  have hb'M:b'∈B:=by rw [hBe];exact Submodule.mem_span_singleton_self _
  have hc'M:c'∈C:=by rw [hCe];exact Submodule.mem_span_singleton_self _
  exact rankTwo_one_cross_compression L hDiag hSing b' c' hb' hc' hBline hCline hb'M hc'M

#print axioms rankTwo_space_classify
end M3Native
