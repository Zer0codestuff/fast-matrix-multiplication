import HinvPhysicalEvaluation
import HinvPolynomialParameter
import HinvResponseNodeCount

/-! Exact four-coordinate chart of the invertible short Hankel
normal bank. The raw matrix kernel is the quadratic Veronese;
the physical normal is its right gauge, and the basis used for
the native response frame is the same transported basis. -/
noncomputable section
namespace M3Integration
open Classical MvPolynomial Module
open scoped Matrix BigOperators
variable {F:Type*} [Field F]

def rawLongMatrixLin : (Fin 3×Fin 3→F)→ₗ[F]MatThree F where
  toFun x:=Matrix.of fun s p=>x (p,s)
  map_add' x y:=by ext s p;rfl
  map_smul' c x:=by ext s p;rfl

theorem rawLongMatrixLin_injective : Function.Injective (rawLongMatrixLin (F:=F)) := by
  intro x y he
  funext j
  exact congrFun (congrFun he j.2) j.1

theorem rawLong_eval_kernel (x:Fin 3×Fin 3→F) (s t:F):
    (rawLongMatrixLin x).mulVec (veroneseHom s t 2)=evalLongHom s t x := by
  funext q
  simp [rawLongMatrixLin,Matrix.mulVec,dotProduct,evalLongHom,veroneseHom,Fin.sum_univ_three]
  ring

theorem binaryVeronese_eval_hom (x:Fin 2→F):
    (fun j=>eval x (binaryVeronese j))=veroneseHom (x 0) (x 1) 2 := by
  funext j
  fin_cases j <;> simp [binaryVeronese,veroneseHom,map_pow,map_mul]

structure HinvCoordinateChart (r:Fin 7→Fin 3→F) (G:MatThree F) where
  N:Submodule F (MatThree F)
  hN:N=(movingHankel5 r).mulVecLin.ker.map (longPhysicalLin G)
  B:Basis (Fin 4) F N
  M:(Fin 4→F)→ₗ[F]MatThree F
  hM:Function.Injective M
  hPhysical:∀y,(B.equivFun.symm y).val=M y*G
  k:Fin 4→MvPolynomial (Fin 2) F
  hHom:∀i,(k i).IsHomogeneous 6
  hBase:BinaryBasepointFree k
  hK:SexticKernelParam M k
  hUnique:SexticUniqueKernelData M k

theorem hinv_coordinate_chart (r:Fin 7→Fin 3→F)
    (h:Function.Bijective (movingHankel6 r).mulVecLin)
    (hH:Module.finrank F (movingHankel5 r).mulVecLin.ker=4)
    (G:MatThree F) (hG:G.det≠0):Nonempty (HinvCoordinateChart r G) := by
  let H:=(movingHankel5 r).mulVecLin.ker
  let N:=H.map (longPhysicalLin G)
  let e:=Submodule.equivMapOfInjective (longPhysicalLin G) (longPhysicalLin_injective G hG) H
  let b:=Module.finBasisOfFinrankEq F H hH
  let B:=b.map e
  let b0:=b.equivFun.symm
  let M: (Fin 4→F)→ₗ[F]MatThree F :=rawLongMatrixLin.comp (H.subtype.comp b0.toLinearMap)
  have hM:Function.Injective M:=rawLongMatrixLin_injective.comp (H.subtype_injective.comp b0.injective)
  have hPhysical(y:Fin 4→F):(B.equivFun.symm y).val=M y*G:=by
    change (e (b0 y)).val=_
    rfl
  obtain ⟨P,hP⟩:=H.subtype.exists_leftInverse_of_injective H.ker_subtype
  let c:(Fin 3×Fin 3→F)→ₗ[F](Fin 4→F):=b.equivFun.toLinearMap.comp P
  have hc(x:Fin 3×Fin 3→F)(hx:x∈H):M (c x)=rawLongMatrixLin x:=by
    let x':H:=⟨x,hx⟩
    have he:P x=x':=congrArg (fun f:H→ₗ[F]H=>f x') hP
    change rawLongMatrixLin (b0 (b.equivFun (P x))).val=_
    rw [he,b.equivFun.symm_apply_apply]
  have hC(x:Fin 3×Fin 3→F)(hx:x∈H)(hx0:x≠0):c x≠0:=by
    intro hz
    have hh:=hc x hx
    rw [hz,map_zero] at hh
    exact hx0 (rawLongMatrixLin_injective (hh.symm.trans (map_zero _).symm))
  obtain ⟨k,hHom,hBase,hEval⟩:=long_parameter_coordinate_curve r h c hC
  have hRaw(x:Fin 2→F)(hx:x≠0):
    M (fun j=>eval x (k j))=rawLongMatrixLin (longNormalParam r h (x 0) (x 1)):=by
    have hn:x 0≠0∨x 1≠0:=by
      by_contra hn
      push Not at hn
      apply hx
      funext i
      fin_cases i <;> simp [hn.1,hn.2]
    have he:(fun j=>eval x (k j))=c (longNormalParam r h (x 0) (x 1)):=funext (hEval x)
    rw [he,hc _ (longNormalParam_mem r h (x 0) (x 1) hn).1]
  have hK:SexticKernelParam M k:=by
    intro x hx
    have hn:x 0≠0∨x 1≠0:=by
      by_contra hn
      push Not at hn
      apply hx
      funext i
      fin_cases i <;> simp [hn.1,hn.2]
    change M (fun j=>eval x (k j))≠0 ∧ (M (fun j=>eval x (k j))).mulVec (fun i=>eval x (binaryVeronese i))=0
    rw [hRaw x hx,binaryVeronese_eval_hom,rawLong_eval_kernel]
    refine ⟨?_,LinearMap.mem_ker.mp (longNormalParam_mem r h (x 0) (x 1) hn).2⟩
    intro hz
    exact longNormalParam_nonzero r h (x 0) (x 1) hn (rawLongMatrixLin_injective (hz.trans (map_zero _).symm))
  have hU:SexticUniqueKernelData M k:=by
    intro x hx y hy
    have hn:x 0≠0∨x 1≠0:=by
      by_contra hn
      push Not at hn
      apply hx
      funext i
      fin_cases i <;> simp [hn.1,hn.2]
    let z:H:=b0 y
    have hker:z.val∈(evalLongHom (x 0) (x 1)).ker:=by
      apply LinearMap.mem_ker.mpr
      rw [←rawLong_eval_kernel]
      rw [←binaryVeronese_eval_hom]
      exact hy
    obtain ⟨s,hs⟩:=Submodule.mem_span_singleton.mp
      (longNormalParam_unique r h (x 0) (x 1) hn z.val ⟨z.property,hker⟩)
    refine Submodule.mem_span_singleton.mpr ⟨s,?_⟩
    apply hM
    rw [map_smul,hRaw x hx,←map_smul,hs]
    rfl
  exact ⟨⟨N,rfl,B,M,hM,hPhysical,k,hHom,hBase,hK,hU⟩⟩

set_option pp.fullNames true
#print axioms rawLongMatrixLin_injective
#print axioms rawLong_eval_kernel
#print axioms hinv_coordinate_chart
end M3Integration
