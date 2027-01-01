import ConductorRescaleDimension
import MatrixMapInjective
import PolynomialDyadFrameOpen
import AtomExtensions

/-! A concrete native conductor word and its physical first test
remain valid under arbitrary field extension. It is not necessary
to claim equality of the generic conductor dimensions after extension:
the five independent tests alone give the needed response bound. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Conductor M3Atoms Module
universe u
variable {F L:Type u} [Field F] [Field L] {I:Type*} [Fintype I] [DecidableEq I]

theorem mapped_maskLin (e:F→+*L)
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) (eta u:Fin 3→F) (i:I):
    (T.map e).maskLin (fun p=>e (eta p)) (fun p=>e (u p)) i=e (T.maskLin eta u i) := by
  rw [(T.map e).maskLin_dot,T.maskLin_dot]
  simp [MatrixTape.map,Matrix.mulVec,dotProduct,map_sum,map_mul]

theorem mapped_maskLin_expansion (e:F→+*L)
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→F) (u:Fin 3→L) (i:I):
    (T.map e).maskLin (fun p=>e (eta p)) u i=
      ∑ p:Fin 3,u p*e (T.maskLin eta (Pi.single p 1) i) := by
  rw [(T.map e).maskLin_dot,dotProduct]
  simp_rw [T.maskLin_dot,single_dotProduct,one_mul]
  simp [MatrixTape.map,Matrix.mulVec,dotProduct,map_sum,map_mul]

theorem conductorD_word_scalar_extension (e:F→+*L)
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→F)
    (w:I→F) (hw:w∈T.conductorD eta) :
    (fun i=>e (w i))∈(T.map e).conductorD (fun p=>e (eta p)) := by
  obtain ⟨C,hC⟩:=T.exists_conductor_rep eta w hw
  apply (conductorD_word_iff (T.map e) (fun p=>e (eta p)) _).mpr
  intro u
  refine ⟨∑ p:Fin 3,u p • (C (Pi.single p 1)).map e,?_⟩
  intro i
  rw [←MatrixTape.gammaLin_apply,map_sum]
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,MatrixTape.gammaLin_apply,
    gamma_map,hC,map_mul,mapped_maskLin_expansion,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  ring

theorem conductorE_word_scalar_extension (e:F→+*L)
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→F)
    (w:I→F) (hw:w∈T.conductorE eta) :
    (fun i=>e (w i))∈(T.map e).conductorE (fun p=>e (eta p)) := by
  change w∈productSpan (T.maskSpace eta) (T.conductorD eta) at hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨m,hm,d,hd,rfl⟩:=hw
    obtain ⟨u,rfl⟩:=hm
    have hm':(fun i=>e (T.maskLin eta u i))∈(T.map e).maskSpace (fun p=>e (eta p)):=by
      refine ⟨fun p=>e (u p),?_⟩
      funext i
      exact mapped_maskLin e T eta u i
    have hd':(fun i=>e (d i))∈(T.map e).conductorD (fun p=>e (eta p)):=
      conductorD_word_scalar_extension e T eta d hd
    have hprod:=mul_mem_productSpan hm' hd'
    change (fun i=>e ((T.maskLin eta u i)*d i))∈(T.map e).conductorE (fun p=>e (eta p))
    simp_rw [map_mul]
    exact hprod
  | zero =>
    have hh:(fun i:I=>e (0:F))=0:=by funext i;exact map_zero _
    change (fun _:I=>e (0:F))∈_
    rw [hh]
    exact Submodule.zero_mem _
  | add x y hx hy hx' hy' =>
    have hh:(fun i=>e ((x+y) i))=(fun i=>e (x i))+(fun i=>e (y i)):=by funext i;exact map_add _ _ _
    rw [hh]
    exact Submodule.add_mem _ hx' hy'
  | smul a x hx hx' =>
    have hh:(fun i=>e ((a • x) i))=e a • (fun i=>e (x i)):=by funext i;exact map_mul _ _ _
    rw [hh]
    exact Submodule.smul_mem _ _ hx'

theorem physicalE_test_scalar_extension (e:F→+*L)
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→F)
    (C:MatThree F) (hC:C∈T.physicalE eta) :
    C.map e∈(T.map e).physicalE (fun p=>e (eta p)) := by
  change T.gamma C∈T.conductorE eta at hC
  change (T.map e).gamma (C.map e)∈(T.map e).conductorE (fun p=>e (eta p))
  rw [show (T.map e).gamma (C.map e)=(fun i=>e (T.gamma C i)) from funext (gamma_map e T C)]
  exact conductorE_word_scalar_extension e T eta _ hC

theorem physical_test_linearIndependent_map {J:Type*} [Fintype J] [DecidableEq J]
    (e:F→+*L) (C:J→MatThree F) (hC:LinearIndependent F C):
    LinearIndependent L (fun j=> (C j).map e) := by
  let M:Matrix (Fin 3×Fin 3) J F:=fun p j=>C j p.1 p.2
  have hI:Function.Injective M.mulVecLin:=by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    apply funext
    intro j
    apply Fintype.linearIndependent_iff.mp hC x
    ext p q
    have hh:=congrFun (LinearMap.mem_ker.mp hx) (p,q)
    change (∑ j,C j p q*x j)=0 at hh
    simpa [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mul_comm] using hh
  have hI':Function.Injective (M.map e).mulVecLin:=matrix_map_mulVecLin_injective e M hI
  apply Fintype.linearIndependent_iff.mpr
  intro x hx j
  have hz:(M.map e).mulVecLin x=0:=by
    funext p
    have hh:=congrFun (congrFun hx p.1) p.2
    change (∑ j,e (C j p.1 p.2)*x j)=0
    simpa [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mul_comm] using hh
  exact congrFun (hI' (hz.trans (map_zero (M.map e).mulVecLin).symm)) j

set_option pp.fullNames true
#print axioms mapped_maskLin
#print axioms conductorD_word_scalar_extension
#print axioms conductorE_word_scalar_extension
#print axioms physicalE_test_scalar_extension
#print axioms physical_test_linearIndependent_map
end M3Integration
