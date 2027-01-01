import FullPointSixDual
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Conductor M3Native Module
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]
theorem rowAggregate_full_nonzero_eval
    (E:Submodule K (FullPointMat K)) (hE:Module.finrank K (rowAggregate E)=3)
    (v:Fin 3→K) (hv:v≠0) : ∃ B∈E,B.mulVec v≠0 := by
  by_contra! h
  have hh:rowAggregate E≤(dotLin v).ker := by
    apply Submodule.span_le.mpr
    rintro r ⟨C,⟨B,hB,rfl⟩,j,rfl⟩
    apply LinearMap.mem_ker.mpr
    change dotProduct v (fun k=>B j k)=0
    rw [dotProduct_comm]
    exact congrFun (h B hB) j
  have htop:rowAggregate E=⊤:=Submodule.eq_top_of_finrank_eq (by
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin];exact hE)
  obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord hv
  have hz:Pi.single j (1:K)∈(dotLin v).ker:=hh (by rw [htop];exact Submodule.mem_top)
  have he:=LinearMap.mem_ker.mp hz
  change dotProduct v (Pi.single j 1)=0 at he
  rw [dotProduct_single,mul_one] at he
  exact hj he

theorem basis_first_columns_spans
    {J:Type*} [Fintype J] (A:Basis J K (FullPointMat K)) :
    Submodule.span K (Set.range fun i=>fun q=>A i q 0)=⊤ := by
  let f:FullPointMat K→ₗ[K](Fin 3→K):=rightApply (Pi.single 0 1)
  have hs:Function.Surjective f:=by
    intro x
    refine ⟨Matrix.vecMulVec x (Pi.single 0 1),?_⟩
    change (Matrix.vecMulVec x (Pi.single (0:Fin 3) (1:K))).mulVec (Pi.single 0 1)=x
    rw [Matrix.vecMulVec_mulVec,single_dotProduct,Pi.single_eq_same,mul_one,MulOpposite.op_one,one_smul]
  have hh:(Submodule.span K (Set.range A)).map f=⊤:=by
    rw [A.span_eq,Submodule.map_top,LinearMap.range_eq_top.mpr hs]
  rw [Submodule.map_span,←Set.range_comp] at hh
  have he:(f ∘ A)=(fun i q=>A i q 0):=by
    funext i q
    change (A i).mulVec (Pi.single 0 1) q=A i q 0
    simp [Matrix.mulVec_single_one,Matrix.col]
  rwa [he] at hh

theorem exact_nine_rankOne_eval_frame
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (G:Finset I) (E:Submodule K (FullPointMat K)) (hE:supported T.rotate.rotate G E)
    (hG:G.card=9) (hU:Module.finrank K (activeU T G)=9)
    (hrow:Module.finrank K (rowAggregate E)=3) :
    ∃ (v u:Fin 3→Fin 3→K),LinearIndependent K v∧(∀ j,u j≠0)∧
      (∀ B∈E,∀ j,B.mulVec (v j)∈K∙u j) := by
  have hG':G.card=Fintype.card (Fin 3)*Fintype.card (Fin 3):=by simpa using hG
  let A:=alphaDualBasis T G hG' (hU.trans hG.symm)
  let a:↥G→Fin 3→K:=fun i q=>A i q 0
  have hspan:Submodule.span K (Set.range a)=⊤:=basis_first_columns_spans A
  have hdim:Module.finrank K (Submodule.span K (Set.range a))=3:=by
    rw [hspan,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  obtain ⟨v0,hv0,_,hli0⟩:=Submodule.exists_fun_fin_finrank_span_eq K (Set.range a)
  let e:Fin 3≃Fin (Module.finrank K (Submodule.span K (Set.range a))):=finCongr hdim.symm
  have hmem(j:Fin 3):v0 (e j)∈Set.range a:=hv0 (e j)
  choose sel hsel using hmem
  let v:Fin 3→Fin 3→K:=fun j=>a (sel j)
  have hv:v=v0∘e:=funext hsel
  have hli:LinearIndependent K v:=by rw [hv];exact hli0.comp _ e.injective
  let u:Fin 3→Fin 3→K:=fun j q=>T.W (sel j).val q 0
  have huv(B:FullPointMat K)(hB:B∈E)(j:Fin 3):
      B.mulVec (v j)=T.beta B (sel j).val • u j := by
    have he:=alphaDualBasis_beta_slice T h G E hE hG' (hU.trans hG.symm) B hB (sel j)
    funext q
    exact congrFun (congrFun he q) 0
  have hu(j:Fin 3):u j≠0:=by
    intro hz
    obtain ⟨B,hB,hB0⟩:=rowAggregate_full_nonzero_eval E hrow (v j) (hli.ne_zero j)
    exact hB0 (by rw [huv B hB j,hz,smul_zero])
  refine ⟨v,u,hli,hu,?_⟩
  intro B hB j
  rw [huv B hB j]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

set_option pp.fullNames true
#print axioms rowAggregate_full_nonzero_eval
#print axioms basis_first_columns_spans
#print axioms exact_nine_rankOne_eval_frame
end M3Integration
