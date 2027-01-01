import H5NormalFrame
import SymbolicH4MatchedGauge

/-! The rank-five short frame is rational; algebraic closure is
used only to prove the native determinant no-ruling condition.
The kernel generator, row-pair and exceptional polynomial live
in the rational source field. -/
noncomputable section
namespace M3Integration
open Classical Module M3Foundation M3Native M3Conductor M3Atoms
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem symbolic_h5_raw_setup
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (hm:AtomMaximal T) (hi:Fintype.card I=21) (hAtoms:(cAtoms T).card≤1)
    (S:RationalZeroStationData T) (hRank:(movingHankel6 S.r).rank=5):
    Nonempty (H5RawFrame S.r) ∧ Nonempty (H5LeftNullData S.r) := by
  let F:=SourceField K
  let L:=AlgebraicClosure F
  let e:F→+*L:=algebraMap F L
  let T':=(symbolicTape T).map e
  let eta:Fin 3→L:=fun q=>e (symbolicSource K q)
  let r:=mapHankelRows e S.r
  let G:MatThree L:=(rationalRowGauge S.A).map e
  let C:Fin 5→MatThree L:=fun j=>(S.C j).map e
  have hCI:LinearIndependent L C:=physical_test_linearIndependent_map e S.C S.hCI
  have hCm:∀j,C j∈T'.physicalE eta:=fun j=>physicalE_test_scalar_extension e
    (symbolicTape T) (symbolicSource K) (S.C j) (S.hCm j)
  have hG0:G.det≠0:=by
    change (e.mapMatrix (rationalRowGauge S.A)).det≠0
    rw [←e.map_det]
    exact (map_ne_zero e).2 (rationalRowGauge_det_ne_zero S.A)
  have hC(j:Fin 5):G*C j=movingHankelFiveTests r j:=by
    change (rationalRowGauge S.A).map e*(S.C j).map e=_
    rw [←Matrix.map_mul,rationalRowGauge_test T S j]
    rfl
  have heta:eta≠0:=by
    intro hz
    apply symbolicSource_ne_zero K
    funext j
    exact e.injective (by simpa [eta] using congrFun hz j)
  have hgen:∀u:Fin 3→L,u≠0→∀B:MatThree L,
      (∀i,T'.maskLin eta u i*T'.beta B i=0)→B=0:=
    fun u hu B hz=>symbolic_support_zeroFree_extension hm hi hAtoms e u B hu hz
  have hNo:=native_short_hankel_pure T' ((symbolicTape_exact hm.1).map e) hi eta heta C hCI hCm G hG0 r hC hgen
  have hLI:LinearIndependent F (movingHankelFiveTests S.r):=by
    let G0:=rationalRowGauge S.A
    have hin:=leftMatrixLin_injective G0⁻¹ G0 (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (rationalRowGauge_det_ne_zero S.A)))
    have hh:=S.hCI.map' (leftMatrixLin G0) (LinearMap.ker_eq_bot.mpr hin)
    have he:leftMatrixLin G0 ∘ S.C=movingHankelFiveTests S.r:=funext (rationalRowGauge_test T S)
    rwa [he] at hh
  exact ⟨rank_five_raw_frame S.r hRank (moving_hankel5_ker_dim S.r hLI)
    (symbolic_hankel_row_aggregate hm hi hAtoms S) (mapped_short_pure_descends e S.r hNo),
    rank_five_left_null S.r hRank⟩

set_option pp.fullNames true
#print axioms symbolic_h5_raw_setup
end M3Integration
