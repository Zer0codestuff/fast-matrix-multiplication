import MovingResponseFrame
import MovingHankelPhysicalNormal
import FrobNormalDimension
import NoFullConicRowbank

/-! Any five-dimensional genuine physical test bank, not necessarily
the entire conductor, has the rank-one normal response guard.
This supplies the fixed-plane scalar H5 branch without a projective
dimension theorem or an algebraic-geometric classification. -/
noncomputable section
namespace M3Integration
open Classical Module M3Foundation M3Native M3Conductor M3Atoms
open scoped Matrix BigOperators
variable {F I:Type*} [Field F] [IsAlgClosed F] [Fintype I] [DecidableEq I]

theorem native_subspace_normalDetGuard
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (hi:Fintype.card I=21) (eta:Fin 3→F) (heta:eta≠0)
    (E:Submodule F (MatThree F)) (hE:E≤T.physicalE eta) (he:Module.finrank F E=5)
    (hgen:∀u:Fin 3→F,u≠0→∀B:MatThree F,(∀i,T.maskLin eta u i*T.beta B i=0)→B=0):
    ∃A:MatThree F→ₗ[F]Matrix (Fin 2) (Fin 2) F,normalDetGuard (frobNormalBank E) A := by
  let W:=frobNormalBank E
  let tr:=Matrix.transposeLinearEquiv (Fin 3) (Fin 3) F F
  let N:=transposeE W
  have hn:Module.finrank F N=4:=by
    have hh:=physicalNormalBank_finrank E
    change Module.finrank F N+Module.finrank F E=9 at hh
    omega
  have hN:∀ X∈N,∀ C∈E,tracePairLin C X=0:=by
    intro X hX C hC
    obtain ⟨M,hM,rfl⟩:=hX
    have hh:=hM C hC
    change (∑i:Fin 3,∑j:Fin 3,C i j*M i j)=0
    simpa [mul_comm] using hh
  let B:=Module.finBasisOfFinrankEq F N hn
  obtain ⟨p,hp,hAnn⟩:=independent_annihilating_probes eta heta
  obtain ⟨b,_,hGuard⟩:=moving_response_frame_exists T h hi eta heta E hE he N hN B p hAnn hp hgen
  obtain ⟨Q,hQ⟩:=N.subtype.exists_leftInverse_of_injective N.ker_subtype
  let A:= (normalPairFrame N B b).comp (Q.comp tr.toLinearMap)
  refine ⟨A,?_⟩
  intro u v hu hv hmem
  have hTr:tr (Matrix.vecMulVec u v)=Matrix.vecMulVec v u:=by
    ext i j
    simp [tr,Matrix.transpose_apply,Matrix.vecMulVec_apply,mul_comm]
  have hX:Matrix.vecMulVec v u∈N:=⟨Matrix.vecMulVec u v,hmem,hTr⟩
  let X:N:=⟨Matrix.vecMulVec v u,hX⟩
  have hq:Q (tr (Matrix.vecMulVec u v))=X:=by
    rw [hTr]
    exact LinearMap.congr_fun hQ X
  change ((normalPairFrame N B b) (Q (tr (Matrix.vecMulVec u v)))).det≠0
  rw [hq]
  exact hGuard X u v hu hv rfl

theorem native_subspace_no_full_rowbank
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (hi:Fintype.card I=21) (eta:Fin 3→F) (heta:eta≠0)
    (E:Submodule F (MatThree F)) (hE:E≤T.physicalE eta) (he:Module.finrank F E=5)
    (hgen:∀u:Fin 3→F,u≠0→∀B:MatThree F,(∀i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (r:Fin 3→F) (hr:r≠0) (hfull:∀a:Fin 3→F,Matrix.vecMulVec a r∈E):False := by
  obtain ⟨A,hA⟩:=native_subspace_normalDetGuard T h hi eta heta E hE he hgen
  exact normalGuard_no_full_rowbank E he A hA r hr hfull

set_option pp.fullNames true
#print axioms native_subspace_normalDetGuard
#print axioms native_subspace_no_full_rowbank
end M3Integration
