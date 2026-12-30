import NormalTripleResponseSurplus
/-! Row-aggregate-two adapted response, including the exact rank-nine
kernel surplus case. No full-native lower bound on the restricted tape. -/
namespace M3Foundation
open scoped BigOperators Matrix
open M3Conductor M3Native M3Pointcap
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]

def restrictOuterResponse (v:Fin 3→K) (W:Submodule K (Fin 3→K)) :
    (Matrix (Fin 3) (Fin 3) K→ₗ[K](Fin 2→K))→ₗ[K](W→ₗ[K](Fin 2→K)) where
  toFun Q:=Q.comp ((outerColumnLin (P:=Fin 3) v).comp W.subtype)
  map_add' Q F:=LinearMap.add_comp _ _ _
  map_smul' c Q:=LinearMap.smul_comp _ _ _

theorem rowBank_annihilator_kills (R:Submodule K (Fin 3→K)) (v:Fin 3→K)
    (hv:v∈laneAnnihilator R) (C:Matrix (Fin 3) (Fin 3) K)
    (hC:C∈rowOnlyBank (P:=Fin 3) R) : C.mulVec v=0 := by
  funext p
  have hh:dotProduct v (fun j=>C p j)=0:=
    (Submodule.mem_dualAnnihilator (dotLin v)).mp hv _ (hC p)
  change dotProduct (fun j=>C p j) v=0
  rwa [dotProduct_comm]

set_option backward.isDefEq.respectTransparency false in
theorem normal_rowplane_response_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (h:T.RestrictedExact (normalTests N)) (hN:Module.finrank K N=3)
    (hI:Fintype.card I≤15) (hi:Function.Injective T.gammaLin)
    (D:NormalComplement (J:=Fin 3) N) (eta:Fin 3→K) (heta0:eta≠0)
    (heta:Disjoint N (normalColumnBank eta))
    (r theta:Fin 2→Fin 3→K) (hr:LinearIndependent K r)
    (hη:∀ j,dotProduct (r j) eta=0) (hDη:∀ j,dotProduct (D.s j) eta=0)
    (hdual:∀ j k,dotProduct (r j) (theta k)=if j=k then 1 else 0)
    (he:Module.finrank K (T.physicalE eta)=7)
    (hnz:∀ w:Fin 3→K,w≠0→∀ B∈normalTests N,
      (∀ i,T.maskLin eta w i*T.beta B i=0)→B=0)
    (R:Submodule K (Fin 3→K)) (hR:Module.finrank K R≤2)
    (hNR:N≤rowOnlyBank (P:=Fin 3) R)
    (hb:LinearIndependent K (![Matrix.vecMul (r 0) (D.basis 0).val,
      Matrix.vecMul (r 0) (D.basis 1).val]:Fin 2→Fin 3→K)) : False := by
  classical
  let E:=T.physicalE eta
  change Module.finrank K E=7 at he
  let V:=T.liftNormal D
  let L:=Submodule.span K (Set.range (V.physicalQ eta))
  let Phi:=normalPhi D theta r E
  let J:=Phi.range.map tracePairVector
  let B:=L.map (responseProject r)
  obtain ⟨hEta,hE⟩:=h.normal_triple_response_space hi D eta heta0 heta hDη
  have hL:Module.finrank K L≤15:=(finrank_range_le_card (V.physicalQ eta)).trans hI
  have hPhi:=normalPhi_kernel_and_saturation D eta heta0 theta r hη hdual E he L hL hEta hE
  have hKer:Module.finrank K Phi.ker≤9:=by
    have hh:=LinearMap.finrank_le_finrank_of_injective (normalPhiX_ker_injective D theta r E)
    change Module.finrank K Phi.ker≤Module.finrank K (Fin 3→Fin 3→K) at hh
    exact hh.trans (by simp [Module.finrank_pi_fintype])
  have hRj(j:Fin 3):Matrix.vecMul (r 0) (D.basis j).val∈R:=by
    have hT:=hNR (D.basis j).property
    have heq:Matrix.vecMul (r 0) (D.basis j).val=∑ p:Fin 3,r 0 p • (fun q=>(D.basis j).val p q):=by
      funext q; simp [Matrix.vecMul,dotProduct,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
    rw [heq]
    apply R.sum_mem
    intro p hp
    exact R.smul_mem _ (hT p)
  have hbudget:=normalPhi_plane_intersection_budget D theta r E R hb hRj
  change Module.finrank K Phi.ker≤_ at hbudget
  let A:=E⊓rowOnlyBank (P:=Fin 3) R
  change Module.finrank K Phi.ker≤Module.finrank K A+3 at hbudget
  have hk8lower:8≤Module.finrank K Phi.ker:=hPhi.1
  have hdAnn:=laneAnnihilator_finrank R
  rw [Fintype.card_fin] at hdAnn
  have hAnn:laneAnnihilator R≠⊥:=by
    intro heq; rw [heq,finrank_bot] at hdAnn; omega
  obtain ⟨v,hv,hv0⟩:=(laneAnnihilator R).ne_bot_iff.mp hAnn
  let F:E→ₗ[K](Fin 3→K):=(rightApply (S:=Fin 3) v).comp E.subtype
  have hImage:Module.finrank K F.range+Module.finrank K A≤7:=by
    let Z:A→ₗ[K]F.ker:={
      toFun C:=⟨⟨C.val,C.property.1⟩,LinearMap.mem_ker.mpr (rowBank_annihilator_kills R v hv C.val C.property.2)⟩
      map_add' C D:=rfl
      map_smul' c C:=rfl }
    have hZ:Function.Injective Z:=fun C D h=>Subtype.ext (congrArg (fun x:F.ker=>x.val.val) h)
    have hK:=LinearMap.finrank_le_finrank_of_injective hZ
    have hD:=LinearMap.finrank_range_add_finrank_ker (V:=↥E) (V₂:=Fin 3→K) F
    change _+_=Module.finrank K E at hD
    omega
  let W:=laneAnnihilator F.range
  have hWdim:=laneAnnihilator_finrank F.range
  rw [Fintype.card_fin] at hWdim
  change Module.finrank K W+_=3 at hWdim
  have hWP:1≤Module.finrank K W:=by omega
  have hTrace(w:Fin 3→K) (hw:w∈W) (x:E×E) (k:Fin 2):
      tracePairLin (Phi x k) (Matrix.vecMulVec v w)=0:=by
    have hmain(C:Matrix (Fin 3) (Fin 3) K) (hC:C∈E):tracePairLin C (Matrix.vecMulVec v w)=0:=by
      rw [tracePairLin_outer,← Matrix.dotProduct_mulVec]
      exact (Submodule.mem_dualAnnihilator (dotLin w)).mp hw _ ⟨⟨C,hC⟩,rfl⟩
    change tracePairMap ((if k=0 then x.1.val else x.2.val)-
      ∑ j,Matrix.vecMulVec (normalPhiX D theta E x j) (Matrix.vecMul (r k) (D.basis j).val)) (Matrix.vecMulVec v w)=0
    rw [map_sub,LinearMap.sub_apply,map_sum,LinearMap.sum_apply]
    have hmain':tracePairMap (if k=0 then x.1.val else x.2.val) (Matrix.vecMulVec v w)=0:=by
      by_cases hk:k=0 <;> simp only [hk,if_true,if_false] <;> first | exact hmain _ x.1.property | exact hmain _ x.2.property
    rw [hmain']
    apply sub_eq_zero.mpr
    symm
    apply Finset.sum_eq_zero
    intro j hj
    change tracePairLin (Matrix.vecMulVec (normalPhiX D theta E x j) (Matrix.vecMul (r k) (D.basis j).val)) (Matrix.vecMulVec v w)=0
    rw [tracePairLin_outer,Matrix.vecMul_vecMulVec,smul_dotProduct,smul_eq_mul,← Matrix.dotProduct_mulVec,
      rowBank_annihilator_kills R v hv _ (hNR (D.basis j).property),dotProduct_zero,mul_zero]
  have hCommon:∃ w:Fin 3→K,w≠0∧∀ i,responseProject r (V.physicalQ eta i) (Matrix.vecMulVec v w)=0:=by
    by_cases hk8:Module.finrank K Phi.ker≤8
    · have hSat:=hPhi.2 hk8
      have hWnot:W≠⊥:=by intro heq; rw [heq,finrank_bot] at hWP; omega
      obtain ⟨w,hw,hw0⟩:=W.ne_bot_iff.mp hWnot
      refine ⟨w,hw0,fun i=>?_⟩
      exact normalPhi_saturated_annihilator D theta r E L hSat _ (hTrace w hw)
        (V.physicalQ eta i) (Submodule.subset_span ⟨i,rfl⟩)
    · have hk9:Module.finrank K Phi.ker=9:=by omega
      have hW2:2≤Module.finrank K W:=by omega
      let Q:I→Matrix (Fin 3) (Fin 3) K→ₗ[K](Fin 2→K):=fun i=>responseProject r (V.physicalQ eta i)
      have hBspan:Submodule.span K (Set.range Q)=B:=by
        change Submodule.span K (Set.range Q)=(Submodule.span K (Set.range (V.physicalQ eta))).map (responseProject r)
        rw [Submodule.map_span]
        congr 1
        ext x; constructor
        · rintro ⟨i,rfl⟩
          exact ⟨V.physicalQ eta i,⟨i,rfl⟩,rfl⟩
        · rintro ⟨q,⟨i,rfl⟩,rfl⟩
          exact ⟨i,rfl⟩
      have hJB:J≤B:=normalPhi_projected_budget D theta r hdual E L hE
      have hJ:Module.finrank K J=5:=by
        have hd:=LinearMap.finrank_range_add_finrank_ker (V:=↥E×↥E) (V₂:=Fin 2→Matrix (Fin 3) (Fin 3) K) Phi
        simp only [Module.finrank_prod,he,hk9] at hd
        have hh:Module.finrank K J=Module.finrank K Phi.range:=(Submodule.equivMapOfInjective _ tracePairVector_injective Phi.range).finrank_eq.symm
        omega
      have hB:=responseProject_baseline_budget eta heta0 r hη L hEta
      change 9+Module.finrank K B≤Module.finrank K L at hB
      let G:=restrictOuterResponse v W
      have hJ0:∀ q∈J,G q=0:=by
        rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
        apply LinearMap.ext
        intro w
        funext k
        exact hTrace w.val w.property x k
      have hRank(i:I):Module.finrank K (G (Q i)).range≤1:=by
        let y:Fin 2→K:=fun k=>dotProduct (r k) ((V.V i).mulVec v)
        have hle:(G (Q i)).range≤K∙y:=by
          rintro _ ⟨w,rfl⟩
          refine Submodule.mem_span_singleton.mpr ⟨V.maskLin eta w.val i,?_⟩
          funext k
          change V.maskLin eta w.val i*y k=dotProduct (r k) (V.physicalQ eta i (Matrix.vecMulVec v w.val))
          rw [MatrixTape.physicalQ_outer,dotProduct_smul,smul_eq_mul]
          try rfl
        have hh:=Submodule.finrank_mono hle
        by_cases hy:y=0
        · rw [hy,Submodule.span_zero_singleton,finrank_bot] at hh
          omega
        · rw [finrank_span_singleton hy] at hh
          exact hh
      obtain ⟨w,hw,hwZ⟩:=response_one_surplus_common_kernel Q G J (hBspan.symm ▸ hJB) hJ0
        (by rw [hBspan]; omega) hW2 hRank
      exact ⟨w.val,fun hz=>hw (Subtype.ext hz),hwZ⟩
  obtain ⟨w,hw0,hw⟩:=hCommon
  let S:=evalLineBank eta v
  have hNS:N≤S:=by
    intro C hC
    change C.mulVec v∈K∙eta
    rw [rowBank_annihilator_kills R v hv C (hNR hC)]
    exact Submodule.zero_mem _
  have hS7:=evalLineBank_dim_le_seven eta v heta0 hv0
  have hSN:Module.finrank K ↥(S⊔N)≤8:=by rw [sup_eq_left.mpr hNS]; exact hS7.trans (by decide)
  apply h.normal_lifted_support_not_small D eta w hw0 hnz S hSN
  intro i hm
  change (V.V i).mulVec v∈K∙eta
  apply vector_in_line_of_ann_pair eta heta0 r hr hη
  intro k
  have hh:=congrFun (hw i) k
  change dotProduct (r k) (V.physicalQ eta i (Matrix.vecMulVec v w))=0 at hh
  rw [MatrixTape.physicalQ_outer,dotProduct_smul,smul_eq_mul] at hh
  have hm':V.maskLin eta w i≠0:=hm
  exact (mul_eq_zero.mp hh).resolve_left hm'

#print axioms normal_rowplane_response_impossible
end M3Foundation
