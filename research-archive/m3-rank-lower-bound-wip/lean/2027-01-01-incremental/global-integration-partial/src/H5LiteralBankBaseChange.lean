import HinvScalarExtensionGroup
import H5RootNativeProjection

/-! Native fixed rowbanks and common-kernel freeness persist through
arbitrary field embeddings. This is separate from generic source
projection and does not infer a fixed gauge from a moving gauge. -/
noncomputable section
namespace M3Integration
open Classical Module M3Foundation M3Native M3Conductor M3Atoms
open scoped Matrix BigOperators
variable {F L J:Type*} [Field F] [Field L] [Fintype J] [DecidableEq J]

theorem scalar_extension_matrix_span_mem (e:F→+*L) (V:J→MatThree F) (X:MatThree F)
    (hX:X∈Submodule.span F (Set.range V)):
    X.map e∈Submodule.span L (Set.range fun j=>(V j).map e) := by
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨i,rfl⟩:=hX
    exact Submodule.subset_span ⟨i,rfl⟩
  | zero =>
    rw [Matrix.map_zero _ (map_zero _)]
    exact Submodule.zero_mem _
  | add X Y hX hY hX' hY' =>
    rw [Matrix.map_add _ (map_add e)]
    exact Submodule.add_mem _ hX' hY'
  | smul c X hX hX' =>
    have he:(c • X).map e=e c • X.map e:=by ext p q;exact map_mul e c (X p q)
    rw [he]
    exact Submodule.smul_mem _ _ hX'

theorem scalar_extension_root_rowbank (e:F→+*L) (V:J→MatThree F) (r:Fin 3→F)
    (hR:(rootRowBankLin r).range≤Submodule.span F (Set.range V)):
    (rootRowBankLin (fun j=>e (r j))).range≤Submodule.span L (Set.range fun j=>(V j).map e) := by
  rintro M ⟨a,rfl⟩
  let S:=Submodule.span L (Set.range fun j=>(V j).map e)
  have hBasis(p:Fin 3):(Matrix.vecMulVec (Pi.single p (1:F)) r).map e∈S:=
    scalar_extension_matrix_span_mem e V _ (hR ⟨_,rfl⟩)
  have he:rootRowBankLin (fun j=>e (r j)) a=∑p:Fin 3,a p • (Matrix.vecMulVec (Pi.single p (1:F)) r).map e:=by
    ext i j
    simp [rootRowBankLin,Matrix.vecMulVec_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Pi.single_apply]
    rw [Finset.sum_eq_single i (fun x _ hx=>by simp [Ne.symm hx]) (by simp)]
    simp
  rw [he]
  exact Submodule.sum_mem _ (fun p _=>Submodule.smul_mem _ _ (hBasis p))

theorem scalar_extension_common_kernel_free (e:F→+*L) (V:J→MatThree F)
    (hNo:∀k:Fin 3→F,k≠0→∃j,(V j).mulVec k≠0):
    ∀k:Fin 3→L,k≠0→∃j,(V j |>.map e).mulVec k≠0 := by
  let A:Matrix (J×Fin 3) (Fin 3) F:=fun p q=>V p.1 p.2 q
  have hA:Function.Injective A.mulVecLin:=(LinearMap.ker_eq_bot).mp (by
    apply (Submodule.eq_bot_iff _).mpr
    intro k hk
    by_contra hn
    obtain ⟨j,hj⟩:=hNo k hn
    apply hj
    funext p
    exact congrFun (LinearMap.mem_ker.mp hk) (j,p))
  have hA':Function.Injective (A.map e).mulVecLin:=matrix_map_mulVecLin_injective e A hA
  intro k hk
  by_contra! hAll
  apply hk
  apply hA'
  rw [map_zero]
  funext p
  exact congrFun (hAll p.1) p.2

set_option pp.fullNames true
#print axioms scalar_extension_matrix_span_mem
#print axioms scalar_extension_root_rowbank
#print axioms scalar_extension_common_kernel_free
end M3Integration
