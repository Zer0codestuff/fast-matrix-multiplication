import NormalRankOneSpace
import RankTwoLinearChart
import RankTwoSpaceClassification
/-! Return the rank-two chart classification to the physical normal matrices,
without transforming the tape or using original capacity on a projected tape. -/
namespace M3Foundation
open scoped BigOperators Matrix
open M3Conductor M3Native M3Pointcap
variable {K:Type*} [Field K] [IsAlgClosed K]

noncomputable def normalEvalInBases {N:Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (B:Module.Basis (Fin 3) K N) (C:Module.Basis (Fin 3) K (Fin 3→K)):
    (Fin 3→K)→ₗ[K]Matrix (Fin 3) (Fin 3) K where
  toFun s:=LinearMap.toMatrix B C (normalRowEvaluation N s)
  map_add' s t:=by
    ext i j
    simp only [LinearMap.toMatrix_apply,normalRowEvaluation,LinearMap.comp_apply,Submodule.subtype_apply,
      Matrix.add_apply]
    change C.repr (Matrix.vecMul (s+t) (B j).val) i=_
    rw [Matrix.add_vecMul,map_add]
    try rfl
  map_smul' c s:=by
    ext i j
    simp only [LinearMap.toMatrix_apply,normalRowEvaluation,LinearMap.comp_apply,Submodule.subtype_apply,
      Matrix.smul_apply]
    change C.repr (Matrix.vecMul (c • s) (B j).val) i=_
    rw [Matrix.smul_vecMul,map_smul]
    try rfl

theorem normalEvalInBases_mulVec {N:Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (B:Module.Basis (Fin 3) K N) (C:Module.Basis (Fin 3) K (Fin 3→K))
    (s:Fin 3→K) (x:N):
    (normalEvalInBases B C s).mulVec (B.equivFun x)=C.equivFun (Matrix.vecMul s x.val):=
  (normalRowEvaluation N s).toMatrix_mulVec_repr B C x

theorem normalEvalInBases_det_of_singular {N:Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (B:Module.Basis (Fin 3) K N) (C:Module.Basis (Fin 3) K (Fin 3→K))
    (s:Fin 3→K) (h:¬Function.Injective (normalRowEvaluation N s)):
    (normalEvalInBases B C s).det=0:=by
  by_contra hn
  apply h
  intro x y he
  apply B.equivFun.injective
  apply Matrix.mulVec_injective_of_det_ne_zero hn
  rw [normalEvalInBases_mulVec,normalEvalInBases_mulVec]
  exact congrArg C.equivFun he

theorem normal_all_rows_zero (C:Matrix (Fin 3) (Fin 3) K)
    (h:∀ s:Fin 3→K,Matrix.vecMul s C=0):C=0:=by
  ext i j
  have hh:=congrFun (h (Pi.single i 1)) j
  simpa [Matrix.vecMul,dotProduct,Pi.single_apply] using hh

theorem normalEval_common_kernel_impossible
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (B:Module.Basis (Fin 3) K N) (C:Module.Basis (Fin 3) K (Fin 3→K))
    (x:Fin 3→K) (hx:x≠0) (h:∀ s,(normalEvalInBases B C s).mulVec x=0):False:=by
  let X:=B.equivFun.symm x
  have hx':B.equivFun X=x:=B.equivFun.apply_symm_apply x
  have hX:∀ s:Fin 3→K,Matrix.vecMul s X.val=0:=by
    intro s
    apply C.equivFun.injective
    rw [map_zero,← normalEvalInBases_mulVec B C]
    rw [hx']
    exact h s
  apply hx
  have hzero:X=0:=Subtype.ext (normal_all_rows_zero X.val hX)
  have hh:=congrArg B.equivFun hzero
  rw [hx',map_zero] at hh
  exact hh

theorem normalEval_common_image_rowplane
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (B:Module.Basis (Fin 3) K N) (C:Module.Basis (Fin 3) K (Fin 3→K))
    (x:Fin 3→K) (hx:x≠0) (h:∀ s,Matrix.vecMul x (normalEvalInBases B C s)=0):
    ∃ R:Submodule K (Fin 3→K),Module.finrank K R=2∧N≤rowOnlyBank (P:=Fin 3) R := by
  let f: (Fin 3→K)→ₗ[K]K:=(dotLin x).comp C.equivFun.toLinearMap
  have hf:f≠0:=by
    intro he
    apply hx
    apply dotLin_injective
    apply LinearMap.ext
    intro v
    obtain ⟨r,rfl⟩:=C.equivFun.surjective v
    have hh:=LinearMap.congr_fun he r
    change dotProduct x (C.equivFun r)=0 at hh
    change dotProduct x (C.equivFun r)=dotProduct 0 (C.equivFun r)
    simpa using hh
  let R:=f.ker
  have hd:Module.finrank K R=2:=by
    have hh:=nonzeroForm_ker_finrank f hf
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    change Module.finrank K R+1=3 at hh
    omega
  refine ⟨R,hd,?_⟩
  intro A hA i
  let T:N:=⟨A,hA⟩
  have he:Matrix.vecMul (Pi.single i 1) A=fun j=>A i j:=by
    funext j
    simp [Matrix.vecMul,dotProduct,Pi.single_apply]
  apply LinearMap.mem_ker.mpr
  change dotProduct x (C.equivFun (fun j=>A i j))=0
  rw [← he,← normalEvalInBases_mulVec B C (Pi.single i 1) T,Matrix.dotProduct_mulVec,h]
  simp

theorem normalEval_line_of_compression
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (B:Module.Basis (Fin 3) K N) (C:Module.Basis (Fin 3) K (Fin 3→K))
    (x u:Fin 3→K) (h:∀ s,(normalEvalInBases B C s).mulVec x∈K∙u):
    (B.equivFun.symm x).val∈rowOnlyBank (P:=Fin 3) (K∙(C.equivFun.symm u)) := by
  intro i
  let T:=B.equivFun.symm x
  have hh:=h (Pi.single i 1)
  have hEq: (normalEvalInBases B C (Pi.single i 1)).mulVec x = C.equivFun (fun j=>T.val i j):=by
    have hT:B.equivFun T=x:=B.equivFun.apply_symm_apply x
    rw [← hT, normalEvalInBases_mulVec]
    congr 1
    funext j
    simp [Matrix.vecMul,dotProduct,Pi.single_apply]
  rw [hEq] at hh
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hh
  refine Submodule.mem_span_singleton.mpr ⟨c,?_⟩
  have he:=congrArg C.equivFun.symm hc
  rw [map_smul,C.equivFun.symm_apply_apply] at he
  exact he

set_option backward.isDefEq.respectTransparency false in
theorem normal_singular_classification
    (N:Submodule K (Matrix (Fin 3) (Fin 3) K)) (hN:Module.finrank K N=3)
    (hrectCol:∀ a:Fin 3→K,a≠0→N≠normalColumnBank a)
    (hrectRow:∀ r:Fin 3→K,r≠0→N≠rowOnlyBank (P:=Fin 3) (K∙r))
    (hSing:∀ s:Fin 3→K,¬Function.Injective (normalRowEvaluation N s)):
    (∃ R:Submodule K (Fin 3→K),Module.finrank K R=2∧N≤rowOnlyBank (P:=Fin 3) R) ∨
    (∃ (r:Fin 3→K) (x y:N),r≠0∧LinearIndependent K (![x,y]:Fin 2→N)∧
      x.val∈rowOnlyBank (P:=Fin 3) (K∙r)∧y.val∈rowOnlyBank (P:=Fin 3) (K∙r)) ∨
    (∃ B:Module.Basis (Fin 3) K N,∃ C:(Fin 3→K)≃ₗ[K](Fin 3→K),
      (∀ s:Fin 3→K,∃ a x y:K,(fun i j=>C (Matrix.vecMul s (B j).val) i)= !![0,a,y;-a,0,-x;-y,x,0])∧
      (∀ s t:Fin 3→K,(∀ j,C (Matrix.vecMul s (B j).val)=C (Matrix.vecMul t (B j).val))→ s=t)) := by
  obtain ⟨s,hs⟩:=normal_row_eval_rank_two_exists N hN hrectCol hrectRow
  have hr:Module.finrank K (normalRowEvaluation N s).range=2:=by
    have hh:=LinearMap.finrank_range_add_finrank_ker (normalRowEvaluation N s)
    rw [hN] at hh
    have hk:(normalRowEvaluation N s).ker≠⊥:=fun he=>hSing s (LinearMap.ker_eq_bot.mp he)
    have hp:0<Module.finrank K (normalRowEvaluation N s).ker:=by by_contra! h; exact hk (Submodule.finrank_eq_zero.mp (by omega))
    omega
  obtain ⟨B,C,hChart⟩:=rankTwo_linear_chart (normalRowEvaluation N s) hN (by simp) hr
  let A:=normalEvalInBases B C
  let L:=A.range
  have hL:Module.finrank K L≤3:=by
    have hh:=LinearMap.finrank_range_add_finrank_ker A
    change Module.finrank K L+Module.finrank K A.ker=Module.finrank K (Fin 3→K) at hh
    simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    omega
  have hD:rankTwoDiag∈L:=⟨s,hChart⟩
  have hS:∀ M∈L,M.det=0:=by rintro _ ⟨s,rfl⟩;exact normalEvalInBases_det_of_singular B C s (hSing s)
  rcases rankTwo_space_classify L hL hD hS with ⟨x,hx,hxK⟩|⟨x,hx,hxI⟩|⟨x,y,u,hxy,hu,hxyC⟩|⟨hL3,P,hP,hAlt⟩
  · exact (normalEval_common_kernel_impossible B C x hx (fun s=>hxK _ ⟨s,rfl⟩)).elim
  · left
    exact normalEval_common_image_rowplane B C x hx (fun s=>hxI _ ⟨s,rfl⟩)
  · right;left
    refine ⟨C.equivFun.symm u,B.equivFun.symm x,B.equivFun.symm y,fun hz=>hu (by
      have he:=congrArg C.equivFun hz
      rw [C.equivFun.apply_symm_apply,map_zero] at he
      exact he),?_,?_,?_⟩
    · have hh:=hxy.map' B.equivFun.symm.toLinearMap (LinearMap.ker_eq_bot.mpr B.equivFun.symm.injective)
      convert hh using 1
      funext j;fin_cases j <;>rfl
    · exact normalEval_line_of_compression B C x u (fun s=>(hxyC _ ⟨s,rfl⟩).1)
    · exact normalEval_line_of_compression B C y u (fun s=>(hxyC _ ⟨s,rfl⟩).2)
  · right;right
    have hPi:Function.Injective P.mulVecLin:=Matrix.mulVec_injective_of_det_ne_zero hP
    let Lp:=LinearEquiv.ofBijective P.mulVecLin ⟨hPi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hPi⟩
    let C':(Fin 3→K)≃ₗ[K](Fin 3→K):=C.equivFun.trans Lp
    have hcol(s:Fin 3→K)(j:Fin 3):C' (Matrix.vecMul s (B j).val)=(P*A s).col j:=by
      have hh:=normalEvalInBases_mulVec B C s (B j)
      rw [show B.equivFun (B j)=Pi.single j 1 by ext i; simp [Module.Basis.equivFun_apply,Module.Basis.repr_self,Finsupp.single_apply,Pi.single_apply,eq_comm]] at hh
      have hc:(A s).col j=C.equivFun (Matrix.vecMul s (B j).val):=by
        funext i
        have he:=congrFun hh i
        change (A s).mulVec (Pi.single j 1) i=_ at he
        simpa [Matrix.mulVec,dotProduct,Pi.single_apply,Matrix.col] using he
      change P.mulVec (C.equivFun (Matrix.vecMul s (B j).val))=(P*A s).col j
      rw [← hc]
      rfl

    refine ⟨B,C',?_,?_⟩
    · intro s
      obtain ⟨a,x,y,he⟩:=hAlt (A s) ⟨s,rfl⟩
      refine ⟨a,x,y,?_⟩
      ext i j
      rw [hcol,he]
      rfl
    · intro s t he
      have heq:P*A s=P*A t:=by ext i j;exact congrFun ((hcol s j).symm.trans ((he j).trans (hcol t j))) i
      have hAeq:A s=A t:=by
        ext i j
        have hh: P.mulVec ((A s).col j)=P.mulVec ((A t).col j):=by
          funext q; change (P*A s) q j=(P*A t) q j;rw [heq]
        exact congrFun (hPi hh) i
      have hAi:Function.Injective A:=by
        have hh:=LinearMap.finrank_range_add_finrank_ker A
        change Module.finrank K L+Module.finrank K A.ker=Module.finrank K (Fin 3→K) at hh
        rw [hL3,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
        exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
      exact hAi hAeq

#print axioms normal_singular_classification
end M3Foundation
