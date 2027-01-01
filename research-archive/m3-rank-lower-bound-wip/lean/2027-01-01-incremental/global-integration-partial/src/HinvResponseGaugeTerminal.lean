import HinvSmoothConstantRank
import HinvConeConstantRank
import HinvSplitResponseTerminal

/-! An invertible ambient coordinate change preserves the sextic
curve's primitive degree and unique conic kernel. Pulling back a
constant-rank response quadric in standard Segre or cone coordinates
then invokes the corresponding elementary polynomial obstruction. -/
noncomputable section
namespace M3Integration
open Classical MvPolynomial
open scoped Matrix BigOperators
variable {F:Type*} [Field F] [IsAlgClosed F]

def reparamSextic (A:(Fin 4→F)≃ₗ[F](Fin 4→F))
    (k:Fin 4→MvPolynomial (Fin 2) F):Fin 4→MvPolynomial (Fin 2) F:=
  polynomialLinearImage A.toLinearMap k

theorem reparamSextic_eval (A:(Fin 4→F)≃ₗ[F](Fin 4→F))
    (k:Fin 4→MvPolynomial (Fin 2) F) (x:Fin 2→F):
    (fun j=>eval x (reparamSextic A k j))=A (fun j=>eval x (k j)):=
  funext (polynomialLinearImage_eval A.toLinearMap k x)

theorem reparamSextic_base (A:(Fin 4→F)≃ₗ[F](Fin 4→F))
    (k:Fin 4→MvPolynomial (Fin 2) F) (hk:BinaryBasepointFree k):
    BinaryBasepointFree (reparamSextic A k) := by
  intro x hx
  by_contra hn
  push Not at hn
  have he:(fun j=>eval x (reparamSextic A k j))=0:=funext hn
  rw [reparamSextic_eval] at he
  have hz:=A.injective (he.trans (map_zero A).symm)
  obtain ⟨i,hi⟩:=hk x hx
  exact hi (congrFun hz i)

theorem reparamSextic_kernel (A:(Fin 4→F)≃ₗ[F](Fin 4→F))
    (M:(Fin 4→F)→ₗ[F]MatThree F) (k:Fin 4→MvPolynomial (Fin 2) F)
    (hK:SexticKernelData M k):
    SexticKernelData (M.comp A.symm.toLinearMap) (reparamSextic A k) := by
  intro x hx
  change let T:=M (A.symm (fun j=>eval x (reparamSextic A k j)));T.adjugate≠0∧T.det=0∧T.mulVec (fun i=>eval x (binaryVeronese i))=0
  rw [reparamSextic_eval,A.symm_apply_apply]
  exact hK x hx

theorem reparamSextic_unique (A:(Fin 4→F)≃ₗ[F](Fin 4→F))
    (M:(Fin 4→F)→ₗ[F]MatThree F) (k:Fin 4→MvPolynomial (Fin 2) F)
    (hU:SexticUniqueKernelData M k):
    SexticUniqueKernelData (M.comp A.symm.toLinearMap) (reparamSextic A k) := by
  intro x hx y hy
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hU x hx (A.symm y) hy)
  refine Submodule.mem_span_singleton.mpr ⟨c,?_⟩
  rw [reparamSextic_eval,←map_smul,hc,A.apply_symm_apply]

theorem hinv_standard_response_cone
    (M:(Fin 4→F)→ₗ[F]MatThree F) (R:(Fin 4→F)→ₗ[F]Matrix (Fin 2) (Fin 2) F)
    (k:Fin 4→MvPolynomial (Fin 2) F) (hk:∀i,(k i).IsHomogeneous 6)
    (hbase:BinaryBasepointFree k) (hK:SexticKernelData M k)
    (hzero:∀x:Fin 2→F,(R (fun j=>eval x (k j))).det=0)
    (hSing:∀y:Fin 4→F,(R y).det=0→(M y).det=0)
    (hA:∀y:Fin 4→F,y≠0→(R y).det=0→(M y).det=0→(M y).adjugate≠0)
    (A:(Fin 4→F)≃ₗ[F](Fin 4→F))
    (hGauge:∀y,(R (A.symm y)).det=0↔y 0*y 2=(y 1)^2):False := by
  let k':=reparamSextic A k
  let M':=M.comp A.symm.toLinearMap
  have hk':∀i,(k' i).IsHomogeneous 6:=polynomialLinearImage_homogeneous A.toLinearMap k 6 hk
  have hb':BinaryBasepointFree k':=reparamSextic_base A k hbase
  have hK':SexticKernelData M' k':=reparamSextic_kernel A M k hK
  have hcone(x:Fin 2→F):eval x (k' 0)*eval x (k' 2)=(eval x (k' 1))^2:=by
    apply (hGauge (fun j=>eval x (k' j))).mp
    rw [reparamSextic_eval,A.symm_apply_apply]
    exact hzero x
  have hD:(coneMatrixFamily M').det=0:=by
    apply MvPolynomial.funext
    intro x
    rw [RingHom.map_det,map_zero]
    change ((coneMatrixFamily M').map (eval x)).det=0
    rw [coneMatrix_eval]
    exact hSing _ ((hGauge _).mpr (coneParam_eval_relation x))
  have hA'(y:Fin 4→F)(hy:y≠0)(hQ:y 0*y 2=(y 1)^2):(M' y).adjugate≠0:=by
    have hz:= (hGauge y).mpr hQ
    exact hA (A.symm y) (by intro hz;apply hy;exact A.symm.injective (hz.trans (map_zero _).symm)) hz (hSing _ hz)
  exact hinv_cone_constant_rank_impossible M' k' hk' hb' hK' hcone hD hA'

theorem hinv_standard_response_segre
    (M:(Fin 4→F)→ₗ[F]MatThree F) (R:(Fin 4→F)→ₗ[F]Matrix (Fin 2) (Fin 2) F)
    (k:Fin 4→MvPolynomial (Fin 2) F) (hk:∀i,(k i).IsHomogeneous 6)
    (hbase:BinaryBasepointFree k) (hK:SexticKernelData M k) (hU:SexticUniqueKernelData M k)
    (hzero:∀x:Fin 2→F,(R (fun j=>eval x (k j))).det=0)
    (hSing:∀y:Fin 4→F,(R y).det=0→(M y).det=0)
    (hA:∀y:Fin 4→F,y≠0→(R y).det=0→(M y).det=0→(M y).adjugate≠0)
    (A:(Fin 4→F)≃ₗ[F](Fin 4→F))
    (hGauge:∀y,(R (A.symm y)).det=0↔y 0*y 3=y 1*y 2):False := by
  let k':=reparamSextic A k
  let M':=M.comp A.symm.toLinearMap
  have hk':∀i,(k' i).IsHomogeneous 6:=polynomialLinearImage_homogeneous A.toLinearMap k 6 hk
  have hb':BinaryBasepointFree k':=reparamSextic_base A k hbase
  have hK':SexticKernelData M' k':=reparamSextic_kernel A M k hK
  have hU':SexticUniqueKernelData M' k':=reparamSextic_unique A M k hU
  have hQ:k' 0*k' 3=k' 1*k' 2:=by
    apply MvPolynomial.funext
    intro x
    simp only [map_mul]
    apply (hGauge (fun j=>eval x (k' j))).mp
    rw [reparamSextic_eval,A.symm_apply_apply]
    exact hzero x
  have hD:(segreMatrixFamily M').det=0:=by
    apply MvPolynomial.funext
    intro x
    let a:Fin 2→F:=![x 0,x 1]
    let b:Fin 2→F:=![x 2,x 3]
    have he:segreJoin a b=x:=by funext i;fin_cases i <;>rfl
    rw [←he,RingHom.map_det,map_zero]
    change ((segreMatrixFamily M').map (eval (segreJoin a b))).det=0
    rw [segreMatrix_eval]
    exact hSing _ ((hGauge _).mpr (by simp [segreCoords];ring))
  have hA'(y:Fin 4→F)(hy:y≠0)(hQ:y 0*y 3=y 1*y 2):(M' y).adjugate≠0:=by
    have hz:= (hGauge y).mpr hQ
    exact hA (A.symm y) (by intro hz;apply hy;exact A.symm.injective (hz.trans (map_zero _).symm)) hz (hSing _ hz)
  exact hinv_smooth_constant_rank_impossible M' k' hk' hb' hK' hU' hQ hD hA'

set_option pp.fullNames true
#print axioms reparamSextic_eval
#print axioms reparamSextic_base
#print axioms reparamSextic_kernel
#print axioms reparamSextic_unique
#print axioms hinv_standard_response_cone
#print axioms hinv_standard_response_segre
end M3Integration
