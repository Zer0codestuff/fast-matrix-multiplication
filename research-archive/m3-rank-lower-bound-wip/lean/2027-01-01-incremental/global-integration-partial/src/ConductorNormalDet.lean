import NormalResponseFrame
import QuadraticNormalGuard
import ConductorResponses
import ConductorGeometry
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Basis.VectorSpace
set_option maxHeartbeats 800000

/-! Actual two-dimensional physical-response determinant on normal
rank-one tests in the critical e=5 conductor.  No finite-projective
locus theorem is assumed. The generic zero-product condition is an
explicit existing Ivanov generic-mask interface. -/
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]

theorem critical_conductor_normalDetGuard
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact)
    (eta:Fin 3→K) (heta:eta≠0) (hi:Fintype.card I≤21)
    (he:Module.finrank K (T.conductorE eta)=5)
    (hgen:∀ v:Fin 3→K,v≠0→∀ B:MatThree K,
      (∀ i,T.maskLin eta v i*T.beta B i=0)→B=0) :
    ∃ F:MatThree K→ₗ[K] Matrix (Fin 2) (Fin 2) K,
      normalDetGuard (frobNormalBank (T.physicalE eta)) F := by
  classical
  let W:=frobNormalBank (T.physicalE eta)
  let tr:=Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K
  let L:=W.map tr.toLinearMap
  let N:=K∙eta
  let X:= (Fin 3→K) ⧸ N
  let pi:(Fin 3→K)→ₗ[K]X:=N.mkQ
  let proj:=physicalResponseProjection L pi
  let R:Submodule K (L→ₗ[K]X):=(physicalQSpan T eta).map proj
  have hpi:pi eta=0 := by
    change eta∈pi.ker
    change eta∈N.mkQ.ker
    rw [Submodule.ker_mkQ]
    exact Submodule.mem_span_singleton_self eta
  have hX:Module.finrank K X=2 := by
    have hh:=N.finrank_quotient_add_finrank
    change Module.finrank K X+Module.finrank K N=Module.finrank K (Fin 3→K) at hh
    have hN:Module.finrank K N=1:=finrank_span_singleton heta
    rw [hN,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    omega
  have hAnn (C:MatThree K) (hC:C∈T.physicalE eta) (z:MatThree K) (hz:z∈L):
      tracePairLin C z=0 := by
    obtain ⟨M,hM,rfl⟩:=hz
    have hh:=hM C hC
    change (∑ i:Fin 3,∑ j:Fin 3,C i j*M i j)=0
    simpa [mul_comm] using hh
  have hR:Module.finrank K R≤2 :=
    physical_response_rank_two hT eta heta (by decide) (by decide) (by decide) hi he L pi hpi hAnn
  have hTrOuter (u v:Fin 3→K):
      tr (Matrix.vecMulVec u v)=Matrix.vecMulVec v u := by
    ext i j
    simp [tr,Matrix.transpose_apply,Matrix.vecMulVec_apply,mul_comm]
  have hEval (u v:Fin 3→K) (hu:u≠0) (hv:v≠0)
      (hw:Matrix.vecMulVec u v∈W) :
      ∃ z:L,z.val=Matrix.vecMulVec v u ∧ Function.Surjective (normalResponseEval L R z) := by
    have hz:Matrix.vecMulVec v u∈L:=⟨Matrix.vecMulVec u v,hw,hTrOuter u v⟩
    let z:L:=⟨Matrix.vecMulVec v u,hz⟩
    refine ⟨z,rfl,LinearMap.range_eq_top.mp ?_⟩
    have hspan:=generic_rankone_response_span_top (T:=T) eta u hu v hv hgen
    have hle : (Submodule.span K (Set.range fun i=>T.maskLin eta u i • (T.V i).mulVec v)).map pi≤(normalResponseEval L R z).range := by
      rw [Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨q,⟨i,rfl⟩,rfl⟩
      have hRmem:proj (T.physicalQ eta i)∈R :=
        ⟨T.physicalQ eta i,Submodule.subset_span ⟨i,rfl⟩,rfl⟩
      refine ⟨⟨proj (T.physicalQ eta i),hRmem⟩,?_⟩
      change pi (T.physicalQ eta i (Matrix.vecMulVec v u))=_
      rw [T.physicalQ_outer]
    rw [hspan,Submodule.map_top,LinearMap.range_eq_top.mpr N.mkQ_surjective] at hle
    exact top_le_iff.mp hle
  have hLift (r:R):∃ f:MatThree K→ₗ[K](Fin 3→K),physicalResponseProjection L pi f=r.val := by
    obtain ⟨f,_,he⟩:=r.property
    exact ⟨f,he⟩
  exact normalGuard_of_two_response_space W L R pi hX hR hLift hEval

#print axioms critical_conductor_normalDetGuard
end M3Integration
