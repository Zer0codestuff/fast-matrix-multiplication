import H5NormalFrame

/-! A common projected output line on ordinary full-evaluation
nodes reflects to a literal common columnbank. Projection of
fixed literal columns is projectively injective at the rational
generic source. -/
noncomputable section
namespace M3Integration
open Classical Module M3Foundation M3Native M3Conductor M3Atoms
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem h5_ordinary_normal_eval_surjective {F:Type*} [Field F]
    (r:Fin 7→Fin 3→F) (D:H5RawFrame r) (N:H5LeftNullData r)
    (hRank:(movingHankel6 r).rank=5)
    (hLong:Module.finrank F (longNormalBank r)=4)
    (G:MatThree F) (a:Fin 3→F) (t:F) (hG:G.mulVec a=affineQuad t)
    (ht:(quinticPoly N.b).eval t≠0):
    Function.Surjective (normalEvalAt ((longNormalBank r).map (longPhysicalLin G)) a) := by
  let H:=longNormalBank r
  let f:= (evalLong t).domRestrict H
  have hR:Module.finrank F f.range=3:=by
    have hh:=rank_five_eval_rank r hRank hLong t
    rw [N.hExceptional,if_neg ht] at hh
    exact hh
  have hSurj:Function.Surjective f:=by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [hR,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  intro y
  obtain ⟨x,hx⟩:=hSurj y
  let X:H.map (longPhysicalLin G):=⟨longPhysicalLin G x.val,⟨x.val,x.property,rfl⟩⟩
  refine ⟨X,?_⟩
  change ((Matrix.of fun s p=>x.val (p,s))*G).mulVec a=y
  rw [←Matrix.mulVec_mulVec,hG]
  convert hx using 1
  funext q
  change ((Matrix.of fun s p=>x.val (p,s)).mulVec (affineQuad t)) q=(evalLong t x.val) q
  simp [evalLong,affineQuad,Matrix.mulVec,dotProduct,Fin.sum_univ_three] <;> ring

theorem h5_ordinary_output_line_core {F:Type*} [Field F]
    (U V:MatThree F) (eta a:Fin 3→F) (sigma:F) (hsigma:sigma≠0)
    (hU:U.mulVec eta=sigma • a) (H:Submodule F (MatThree F))
    (hSurj:Function.Surjective (normalEvalAt H a))
    (probe:Fin 2→Fin 3→F) (v:Fin 2→F)
    (hLine:∀X∈H,probeLin probe ((V*X*U).mulVec eta)∈F∙v):
    ∀q:Fin 3,probeLin probe (V.col q)∈F∙v := by
  intro q
  obtain ⟨X,hX⟩:=hSurj (Pi.single q 1)
  have hh:=hLine X.val X.property
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,hU,Matrix.mulVec_smul,Matrix.mulVec_smul,map_smul] at hh
  change X.val.mulVec a=Pi.single q 1 at hX
  rw [hX,Matrix.mulVec_single_one] at hh
  exact (Submodule.smul_mem_iff _ hsigma).mp hh

set_option pp.fullNames true
#print axioms h5_ordinary_normal_eval_surjective
#print axioms h5_ordinary_output_line_core
end M3Integration
