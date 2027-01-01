import H5LeftNullExtension
import H5ThinOrdinaryTerminal
import H5HighOuterReflection
import SymbolicLowGroupCapacity
import SymbolicHankelRank

/-! Extend only the exact physical root-release problem to the
algebraic closure of the rational source field. Native chart,
quintic, active subsets and high-group lines all commute with
the embedding. -/
noncomputable section
namespace M3Integration
open Classical Module M3Foundation M3Native M3Conductor M3Atoms
open scoped Matrix BigOperators
variable {F L:Type*} [Field F] [Field L]

def h5MatrixEquiv (G:MatThree L) (hG:G.det≠0):(Fin 3→L)≃ₗ[L](Fin 3→L):=
  LinearEquiv.ofBijective G.mulVecLin ⟨Matrix.mulVec_injective_of_det_ne_zero hG,
    LinearMap.surjective_of_injective (Matrix.mulVec_injective_of_det_ne_zero hG)⟩

theorem h5_matrix_map_vecMulVec (e:F→+*L) (a b:Fin 3→F):
    (Matrix.vecMulVec a b).map e=Matrix.vecMulVec (fun q=>e (a q)) (fun q=>e (b q)):=by
  ext p q
  exact map_mul e (a p) (b q)

theorem h5_matrix_map_smul (e:F→+*L) (c:F) (M:MatThree F):
    (c • M).map e=e c • M.map e:=by
  ext p q
  exact map_mul e c (M p q)

theorem colbank_all_columns_iff (a:Fin 3→F) (M:MatThree F):
    M∈(rootColumnBankLin a).range↔∀q:Fin 3,M.col q∈F∙a:=by
  constructor
  · rintro ⟨b,rfl⟩ j
    refine Submodule.mem_span_singleton.mpr ⟨b j,?_⟩
    funext p
    exact mul_comm _ _
  · intro h
    choose b hb using fun j:Fin 3=>Submodule.mem_span_singleton.mp (h j)
    refine ⟨b,?_⟩
    ext p q
    have hh:=congrFun (hb q) p
    change b q*a p=M p q at hh
    exact (mul_comm _ _).trans hh

theorem affine_quad_not_same_line (x y:L) (hne:x≠y):
    affineQuad x∉L∙affineQuad y:=by
  intro h
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp h
  have he:c=1:=by simpa [affineQuad,Pi.smul_apply,smul_eq_mul] using congrFun hc 0
  exact hne (by simpa [affineQuad,he,Pi.smul_apply,smul_eq_mul] using (congrFun hc 1).symm)

theorem affine_quad_not_infinity_line (x:L):affineQuad x∉L∙(Pi.single (2:Fin 3) 1):=by
  intro h
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp h
  have hz:=congrFun hc 0
  simp [affineQuad,Pi.smul_apply,Pi.single_apply,smul_eq_mul] at hz

variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

def h5LiftTape (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (e:SourceField K→+*L):MatrixTape L (Fin 3) (Fin 3) (Fin 3) I:=(symbolicTape T).map e

def h5LiftG {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (S:RationalZeroStationData T) (e:SourceField K→+*L):MatThree L:=(rationalRowGauge S.A).map e

theorem h5LiftG_det {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (S:RationalZeroStationData T) (e:SourceField K→+*L):(h5LiftG S e).det≠0:=by
  change (e.mapMatrix (rationalRowGauge S.A)).det≠0
  rw [←e.map_det]
  exact (map_ne_zero e).mpr (rationalRowGauge_det_ne_zero S.A)

def h5LiftA {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (S:RationalZeroStationData T) (e:SourceField K→+*L):
    (Fin 3→L)≃ₗ[L](Fin 3→L):=(h5MatrixEquiv (h5LiftG S e) (h5LiftG_det S e)).symm

theorem h5LiftA_gauge {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (S:RationalZeroStationData T) (e:SourceField K→+*L) (x:Fin 3→L):
    (h5LiftG S e).mulVec (h5LiftA S e x)=x :=
  (h5MatrixEquiv (h5LiftG S e) (h5LiftG_det S e)).apply_symm_apply x

theorem h5LiftA_vec {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (S:RationalZeroStationData T) (e:SourceField K→+*L) (x:Fin 3→SourceField K):
    h5LiftA S e (fun q=>e (x q))=(fun q=>e (S.A x q)):=by
  apply Matrix.mulVec_injective_of_det_ne_zero (h5LiftG_det S e)
  rw [h5LiftA_gauge]
  funext p
  have hh:=(RationalConic.gaugeDualRows_apply S.A (S.A x) p)
  rw [S.A.symm_apply_apply] at hh
  change (∑q,(rationalRowGauge S.A) p q*S.A x q)=x p at hh
  change e (x p)=∑q,e (rationalRowGauge S.A p q)*e (S.A x q)
  simp only [←map_mul,←map_sum,hh]

theorem h5LiftA_affine {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (S:RationalZeroStationData T) (e:SourceField K→+*L) (t:SourceField K):
    h5LiftA S e (affineQuad (e t))=fun q=>e (S.A (affineQuad t) q):=by
  rw [show affineQuad (e t)=(fun q=>e (affineQuad t q)) from by funext q;fin_cases q <;> simp [affineQuad,map_pow]]
  exact h5LiftA_vec S e _

theorem h5_lift_gamma {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (S:RationalZeroStationData T) (e:SourceField K→+*L) (p:Fin 5):
    (h5LiftTape T e).gamma ((S.C p).map e)=
      conicWord S.g (fun i=>e (S.w i)) (fun j=>e (S.t j)) p:=by
  funext i
  change ((symbolicTape T).map e).gamma ((S.C p).map e) i=_
  have he:((symbolicTape T).map e).gamma ((S.C p).map e) i=e ((symbolicTape T).gamma (S.C p) i):=by
    change tracePairLin ((S.C p).map e) (((symbolicTape T).W i).map e)=e (tracePairLin (S.C p) ((symbolicTape T).W i))
    simp [tracePairLin,map_sum,map_mul]
  rw [he,S.hC]
  simp [conicWord,map_mul,map_pow]

theorem h5_lift_native_test {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (S:RationalZeroStationData T) (e:SourceField K→+*L) (p:Fin 5):
    h5LiftG S e*(S.C p).map e=movingHankelFiveTests (mapHankelRows e S.r) p := by
  change (rationalRowGauge S.A).map e*(S.C p).map e=_
  rw [←Matrix.map_mul,rationalRowGauge_test T S p]
  rfl

theorem h5_lift_high {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {P:FixedGenericProfile T} {hd:P.d=3} (S:RationalMovingZeroStation T P hd)
    (e:SourceField K→+*L) (j:Fin S.S.n) (hj:j∉S.low):
    ∃v:MatThree L,∀i,S.S.g i=j→e (S.S.w i)≠0→(h5LiftTape T e).U i∈L∙v:=by
  obtain ⟨U,hU⟩:=S.highSpec j hj
  refine ⟨U.map e,?_⟩
  intro i hi hw
  refine Submodule.mem_span_singleton.mpr ⟨e (S.sigma i),?_⟩
  rw [←h5_matrix_map_smul,←hU i hi ((map_ne_zero e).mp hw)]
  rfl

set_option pp.fullNames true
#print axioms h5_matrix_map_vecMulVec
#print axioms h5_matrix_map_smul
#print axioms colbank_all_columns_iff
#print axioms affine_quad_not_same_line
#print axioms affine_quad_not_infinity_line
#print axioms h5LiftG_det
#print axioms h5LiftA_gauge
#print axioms h5LiftA_vec
#print axioms h5LiftA_affine
#print axioms h5_lift_gamma
#print axioms h5_lift_native_test
#print axioms h5_lift_high
end M3Integration
