import HinvMappedShort

/-! Scalar-extended exact native tests, row gauge, and normal
bank. These are individually typed to avoid rebuilding a large
dependent elimination term in the terminal constructor. -/
noncomputable section
namespace M3Integration
open Classical Module MvPolynomial
open scoped Matrix BigOperators
open M3Foundation M3Native M3Conductor M3Atoms
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

def mappedHinvRows {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (S:RationalZeroStationData T):Fin 7→Fin 3→SourceClosure K:=
  fun j q=>sourceClosureEmbedding K (S.r j q)

def mappedHinvGauge {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (S:RationalZeroStationData T):MatThree (SourceClosure K):=
  (rationalRowGauge S.A).map (sourceClosureEmbedding K)

def mappedHinvTests {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (S:RationalZeroStationData T):Fin 5→MatThree (SourceClosure K):=
  fun j=>(S.C j).map (sourceClosureEmbedding K)

theorem mapped_hinv_test_independent {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (S:RationalZeroStationData T):LinearIndependent (SourceClosure K) (mappedHinvTests S):=
  physical_test_linearIndependent_map (sourceClosureEmbedding K) S.C S.hCI

theorem mapped_hinv_test_mem {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (S:RationalZeroStationData T) (j:Fin 5):mappedHinvTests S j∈
      (extendedSymbolicTape T).physicalE (extendedSymbolicSource K):=
  physicalE_test_scalar_extension (sourceClosureEmbedding K) (symbolicTape T) (symbolicSource K) (S.C j) (S.hCm j)

theorem mapped_hinv_gauge_det {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (S:RationalZeroStationData T):(mappedHinvGauge S).det≠0:=by
  change ((sourceClosureEmbedding K).mapMatrix (rationalRowGauge S.A)).det≠0
  rw [←RingHom.map_det]
  exact (map_ne_zero _).2 (rationalRowGauge_det_ne_zero S.A)

theorem mapped_hinv_test_gauge {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (S:RationalZeroStationData T) (j:Fin 5):
    mappedHinvGauge S*mappedHinvTests S j=movingHankelFiveTests (mappedHinvRows S) j:=by
  change (rationalRowGauge S.A).map (sourceClosureEmbedding K)*(S.C j).map (sourceClosureEmbedding K)=_
  rw [←Matrix.map_mul,rationalRowGauge_test T S j]
  rfl

theorem mapped_hinv_long_dim {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (S:RationalZeroStationData T):
    Module.finrank (SourceClosure K) (movingHankel5 (mappedHinvRows S)).mulVecLin.ker=4 := by
  let G:=mappedHinvGauge S
  let C:=mappedHinvTests S
  have hG':Function.Injective (leftMatrixLin G):=
    leftMatrixLin_injective G⁻¹ G (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (mapped_hinv_gauge_det S)))
  have hh:LinearIndependent (SourceClosure K) (leftMatrixLin G ∘ C):=
    (mapped_hinv_test_independent S).map' (leftMatrixLin G) (LinearMap.ker_eq_bot.mpr hG')
  have he:leftMatrixLin G ∘ C=movingHankelFiveTests (mappedHinvRows S):=funext (mapped_hinv_test_gauge S)
  rw [he] at hh
  exact moving_hankel5_ker_dim _ hh

def mappedHinvTestBank {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (S:RationalZeroStationData T):Submodule (SourceClosure K) (MatThree (SourceClosure K)):=
  Submodule.span _ (Set.range (mappedHinvTests S))

theorem mapped_hinv_test_bank_dim {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (S:RationalZeroStationData T):Module.finrank (SourceClosure K) (mappedHinvTestBank S)=5:=by
  rw [mappedHinvTestBank,finrank_span_eq_card (mapped_hinv_test_independent S),Fintype.card_fin]

theorem mapped_hinv_test_bank_mem {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (S:RationalZeroStationData T):mappedHinvTestBank S≤
      (extendedSymbolicTape T).physicalE (extendedSymbolicSource K):=
  Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩;exact mapped_hinv_test_mem S j)

theorem mapped_hinv_chart_annihilator {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (S:RationalZeroStationData T) (D:HinvCoordinateChart (mappedHinvRows S) (mappedHinvGauge S)):
    ∀X∈D.N,∀C'∈mappedHinvTestBank S,tracePairLin C' X=0:=by
  intro X hX C' hC'
  rw [D.hN] at hX
  obtain ⟨x,hx,rfl⟩:=hX
  exact longPhysical_normal_mem (mappedHinvGauge S) (mappedHinvRows S) (mappedHinvTests S)
    (mapped_hinv_test_gauge S) x hx C' hC'

set_option pp.fullNames true
#print axioms mapped_hinv_test_independent
#print axioms mapped_hinv_test_mem
#print axioms mapped_hinv_gauge_det
#print axioms mapped_hinv_test_gauge
#print axioms mapped_hinv_long_dim
#print axioms mapped_hinv_test_bank_dim
#print axioms mapped_hinv_test_bank_mem
#print axioms mapped_hinv_chart_annihilator
end M3Integration
