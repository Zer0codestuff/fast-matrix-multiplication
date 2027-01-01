import HinvParamCurve
import MovingHankelPhysicalNormal
import HinvProjectedResponseGroup
import FiveFixedConicQuadratic

/-! The invertible Hankel normal evaluation is onto the whole
physical three-space at every conic point, including infinity.
Its fibre is exactly one projective normal. -/
noncomputable section
namespace M3Integration
open Classical
open scoped Matrix BigOperators
open M3Foundation M3Native M3Conductor Module
variable {F:Type*} [Field F]

theorem longPhysicalLin_injective (G:MatThree F) (hG:G.det≠0):
    Function.Injective (longPhysicalLin G) := by
  intro x y he
  have hh:=congrArg (fun M:MatThree F=>M*G⁻¹) he
  change ((Matrix.of fun s p=>x (p,s))*G)*G⁻¹=
    ((Matrix.of fun s p=>y (p,s))*G)*G⁻¹ at hh
  rw [Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG),Matrix.mul_one,Matrix.mul_one] at hh
  funext j
  exact congrFun (congrFun hh j.2) j.1

theorem longPhysical_eval_gauge (G:MatThree F) (A:(Fin 3→F)≃ₗ[F](Fin 3→F))
    (hG:∀ x,G.mulVec (A x)=x) (x:Fin 3×Fin 3→F) (s t:F):
    (longPhysicalLin G x).mulVec (A (veroneseHom s t 2))=evalLongHom s t x := by
  change ((Matrix.of fun u p=>x (p,u))*G).mulVec (A (veroneseHom s t 2))=_
  rw [←Matrix.mulVec_mulVec,hG]
  funext q
  simp [Matrix.mulVec,dotProduct,evalLongHom,veroneseHom,Fin.sum_univ_three]
  ring

theorem hinv_normal_eval_surjective (r:Fin 7→Fin 3→F)
    (h:Function.Bijective (movingHankel6 r).mulVecLin)
    (hN:Module.finrank F (movingHankel5 r).mulVecLin.ker=4)
    (s t:F) (hn:s≠0∨t≠0):
    Function.Surjective ((evalLongHom s t).domRestrict (movingHankel5 r).mulVecLin.ker) := by
  let N:=(movingHankel5 r).mulVecLin.ker
  let f: N→ₗ[F](Fin 3→F):=(evalLongHom s t).domRestrict N
  let k:N:=⟨longNormalParam r h s t,(longNormalParam_mem r h s t hn).1⟩
  have hk:k≠0:=by
    intro hz
    exact longNormalParam_nonzero r h s t hn (congrArg (fun x:N=>x.val) hz)
  have hker:f.ker=F∙k:=by
    apply le_antisymm
    · intro x hx
      have hh:x.val∈(movingHankel5 r).mulVecLin.ker⊓(evalLongHom s t).ker:=
        ⟨x.property,LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hx)⟩
      obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (longNormalParam_unique r h s t hn _ hh)
      exact Submodule.mem_span_singleton.mpr ⟨c,Subtype.ext hc⟩
    · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      exact LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp (longNormalParam_mem r h s t hn).2)
  have hD:=f.finrank_range_add_finrank_ker
  rw [hker,finrank_span_singleton hk] at hD
  change Module.finrank F f.range+1=Module.finrank F N at hD
  have hRank:Module.finrank F f.range=3:=by change Module.finrank F N=4 at hN;omega
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [hRank,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]

theorem hinv_physical_eval_surjective (r:Fin 7→Fin 3→F)
    (h:Function.Bijective (movingHankel6 r).mulVecLin)
    (hN:Module.finrank F (movingHankel5 r).mulVecLin.ker=4)
    (G:MatThree F) (A:(Fin 3→F)≃ₗ[F](Fin 3→F))
    (hG:∀ x,G.mulVec (A x)=x) (s t:F) (hn:s≠0∨t≠0):
    Function.Surjective (normalEvalAt ((movingHankel5 r).mulVecLin.ker.map (longPhysicalLin G))
      (A (veroneseHom s t 2))) := by
  intro y
  obtain ⟨x,hx⟩:=hinv_normal_eval_surjective r h hN s t hn y
  let X:((movingHankel5 r).mulVecLin.ker.map (longPhysicalLin G)):=
    ⟨longPhysicalLin G x.val,⟨x.val,x.property,rfl⟩⟩
  refine ⟨X,?_⟩
  change (longPhysicalLin G x.val).mulVec (A (veroneseHom s t 2))=y
  rw [longPhysical_eval_gauge G A hG]
  exact hx

set_option pp.fullNames true
#print axioms longPhysicalLin_injective
#print axioms longPhysical_eval_gauge
#print axioms hinv_normal_eval_surjective
#print axioms hinv_physical_eval_surjective
end M3Integration
