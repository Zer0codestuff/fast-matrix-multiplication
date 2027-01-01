import RegularFixedSubspaceOpen
import RegularLawAxesOpen
/-! The common inner kernel chosen by fixed omitted U factors and the
old station point is a literal subspace. The whole thin tester space
is therefore literal, independently of any projective normalization
of its annihilator rows or common kernel vector. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

def stationInnerKernel (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (O:Finset I) (a:Fin 3→K):
    Submodule K (Fin 3→K) where
  carrier:={theta|∀ i∈O,(T.U i).mulVec theta∈K∙a}
  zero_mem':=by intro i hi;rw [Matrix.mulVec_zero];exact Submodule.zero_mem _
  add_mem':=by intro x y hx hy i hi;rw [Matrix.mulVec_add];exact (K∙a).add_mem (hx i hi) (hy i hi)
  smul_mem':=by intro t x hx i hi;rw [Matrix.mulVec_smul];exact (K∙a).smul_mem _ (hx i hi)

def stationThinTester (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (O:Finset I) (a:Fin 3→K):
    Submodule K (Matrix (Fin 3) (Fin 3) K):=
  columnBank (stationInnerKernel T O a)⊓(rightApply a).ker

def retainedAlphaFull (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (H:Finset I):
    Matrix (Fin 3) (Fin 3) K→ₗ[K](I→K):=
  (diagMul (fun i=>if i∈H then 1 else 0)).comp T.alphaLin

theorem retainedAlphaFull_apply (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (H:Finset I) (A:Matrix (Fin 3) (Fin 3) K) (i:I):
    retainedAlphaFull T H A i=if i∈H then T.alpha A i else 0:=by
  change (if i∈H then 1 else 0)*T.alpha A i=_
  by_cases hi:i∈H <;>simp [hi]

def stationThinMomentBank (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (O H:Finset I) (a:Fin 3→K):
    Submodule K (I→K):=(stationThinTester T O a).map (retainedAlphaFull T H)

theorem stationThinTester_scale (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (O:Finset I) (a:Fin 3→K) (c:K) (hc:c≠0):
    stationThinTester T O (c•a)=stationThinTester T O a:=by
  have hK:stationInnerKernel T O (c•a)=stationInnerKernel T O a:=by
    ext x
    change (∀ i∈O,(T.U i).mulVec x∈K∙(c•a))↔∀ i∈O,(T.U i).mulVec x∈K∙a
    rw [Submodule.span_singleton_smul_eq hc.isUnit]
  have hA:(rightApply (S:=Fin 3) (c•a)).ker=(rightApply a).ker:=by
    ext A
    change A.mulVec (c•a)=0↔A.mulVec a=0
    rw [Matrix.mulVec_smul]
    exact ⟨fun h=>(smul_eq_zero.mp h).resolve_left hc,fun h=>by rw [h,smul_zero]⟩
  rw [stationThinTester,stationThinTester,hK,hA]

def FixedI5MomentGeneric (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta a k:Fin 3→K) (O:Finset I):Prop:=
  ∀ H:Finset I,retainedRowProbe T H k eta∈stationThinMomentBank T O H a→
    (retainedRowProbe T H k).range≤stationThinMomentBank T O H a

def FixedI5MomentAxesGeneric (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K):Prop:=
  ∀ (O A:Finset I) (a s k:Fin 3→K),a≠0→s≠0→k≠0→A.card=3→
    activeSlice T (Matrix.vecMulVec a s)=A→
    Module.finrank K (commonVKernel T.reverse.rotate O)=1→k∈commonVKernel T.reverse.rotate O→
    FixedI5MomentGeneric T eta a k O

theorem fixed_I5_moment_axes_open_actual (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact):
    ∃ p:MvPolynomial (Fin 3) K,p≠0∧∀ eta,MvPolynomial.eval eta p≠0→FixedI5MomentAxesGeneric T eta:=by
  classical
  let J:=Finset I×Finset I×Finset I
  let a:J→Fin 3→K:=fun j=>stationAxisChoice T j.2.1
  let k:J→Fin 3→K:=fun j=>kernelAxisChoice T.reverse.rotate j.1
  let P:J→(Fin 3→K)→ₗ[K](I→K):=fun j=>retainedRowProbe T j.2.2 (k j)
  let D:J→Submodule K (I→K):=fun j=>stationThinMomentBank T j.1 j.2.2 (a j)
  obtain ⟨p,hp,hgen⟩:=fixed_subspace_open_family P D
  refine ⟨p,hp,fun eta he O A a' s' k' ha hs hk hA hset hd hK H=>?_⟩
  obtain ⟨ca,hca,hqa⟩:=stationAxisChoice_projective h a' s' ha hs A hA hset
  obtain ⟨ck,hck,hqk⟩:=kernelAxisChoice_projective T.reverse.rotate O hd k' hk hK
  let j:J:=(O,A,H)
  have hh:=hgen eta he j
  have hD:stationThinMomentBank T O H a'=D j:=by
    change stationThinMomentBank T O H a'=stationThinMomentBank T O H (stationAxisChoice T A)
    rw [hqa,stationThinMomentBank,stationThinMomentBank,stationThinTester_scale T O _ ca hca]
  exact fixed_subspace_open_transport (P j) (retainedRowProbe T H k') (D j) (stationThinMomentBank T O H a')
    LinearMap.id Function.injective_id ck hck eta
    (fun x=>by rw [hqk,retainedRowProbe_scale];rfl)
    (by rw [hD,Submodule.map_id]) hh

#print axioms fixed_I5_moment_axes_open_actual
end M3Atoms
