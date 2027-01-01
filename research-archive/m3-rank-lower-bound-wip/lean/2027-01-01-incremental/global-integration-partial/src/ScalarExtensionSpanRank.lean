import MatrixMapInjective
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Finite literal column spans preserve their exact dimension
under an arbitrary field embedding. Both inequalities follow
from a basis of the original span and its mapped independence. -/
noncomputable section
namespace M3Integration
open Classical Module
open scoped Matrix BigOperators
variable {F L I J:Type*} [Field F] [Field L] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem vector_family_scalar_independent (e:F→+*L) (v:I→J→F)
    (h:LinearIndependent F v):LinearIndependent L (fun i j=>e (v i j)) := by
  let M:Matrix J I F:=fun j i=>v i j
  have hI:Function.Injective M.mulVecLin:=by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    apply funext
    intro i
    apply Fintype.linearIndependent_iff.mp h x
    funext j
    have hh:=congrFun (LinearMap.mem_ker.mp hx) j
    change (∑i,v i j*x i)=0 at hh
    simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using hh
  have hI':Function.Injective (M.map e).mulVecLin:=matrix_map_mulVecLin_injective e M hI
  apply Fintype.linearIndependent_iff.mpr
  intro x hx i
  have hz:(M.map e).mulVecLin x=0:=by
    funext j
    have hh:=congrFun hx j
    change (∑i,e (v i j)*x i)=0
    simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using hh
  exact congrFun (hI' (hz.trans (map_zero _).symm)) i

theorem scalar_extension_span_mem (e:F→+*L) (v:I→J→F) (x:J→F)
    (hx:x∈Submodule.span F (Set.range v)):
    (fun j=>e (x j))∈Submodule.span L (Set.range fun i j=>e (v i j)) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩:=hx
    exact Submodule.subset_span ⟨i,rfl⟩
  | zero =>
    have hh:(fun j:J=>e (0:F))=0:=by funext j;exact map_zero _
    change (fun j:J=>e (0:F))∈_
    rw [hh]
    exact Submodule.zero_mem _
  | add x y hx hy hx' hy' =>
    have hh:(fun j=>e ((x+y) j))=(fun j=>e (x j))+(fun j=>e (y j)):=by funext j;exact map_add _ _ _
    rw [hh]
    exact Submodule.add_mem _ hx' hy'
  | smul a x hx hx' =>
    have hh:(fun j=>e ((a • x) j))=e a • (fun j=>e (x j)):=by funext j;exact map_mul _ _ _
    rw [hh]
    exact Submodule.smul_mem _ _ hx'

theorem scalar_extension_span_finrank (e:F→+*L) (v:I→J→F):
    Module.finrank L (Submodule.span L (Set.range fun i j=>e (v i j)))=
      Module.finrank F (Submodule.span F (Set.range v)) := by
  let S:=Submodule.span F (Set.range v)
  let d:=Module.finrank F S
  let b:=Module.finBasis F S
  let u:Fin d→J→F:=fun j=>(b j).val
  have hU:LinearIndependent F u:=b.linearIndependent.map' S.subtype (LinearMap.ker_eq_bot.mpr S.subtype_injective)
  have hspan:Submodule.span F (Set.range u)=S:=by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact (b j).property
    · intro x hx
      let x':S:=⟨x,hx⟩
      have hh:∑j:Fin d,b.repr x' j • (b j).val=x:=by
        have he:=congrArg (fun y:S=>y.val) (b.sum_repr x')
        simpa only [Submodule.coe_sum,Submodule.coe_smul] using he
      rw [←hh]
      exact Submodule.sum_mem _ (fun j _=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩))
  have hEq:Submodule.span L (Set.range fun i j=>e (v i j))=
      Submodule.span L (Set.range fun i j=>e (u i j)):=by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply scalar_extension_span_mem e u
      rw [hspan]
      exact Submodule.subset_span ⟨i,rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact scalar_extension_span_mem e v _ (b i).property
  rw [hEq,finrank_span_eq_card (vector_family_scalar_independent e u hU),Fintype.card_fin]

set_option pp.fullNames true
#print axioms vector_family_scalar_independent
#print axioms scalar_extension_span_mem
#print axioms scalar_extension_span_finrank
end M3Integration
