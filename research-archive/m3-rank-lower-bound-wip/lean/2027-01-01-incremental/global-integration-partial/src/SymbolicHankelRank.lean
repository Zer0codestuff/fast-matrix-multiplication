import MovingHankelPhysicalNormal
import ConductorScalarExtension
import SymbolicSupportExtension
import SymbolicZeroStationNativeData
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! The symbolic generic Hankel short matrix has rank four, five,
or six. Full row aggregate is proved after extension to an algebraic
closure of the rational source field; all differentiation elsewhere
remains in the original rational field. This extension proof uses
only the independent five native tests and the finite support
dichotomy, not an unproved equality of extension conductor spaces. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Conductor M3Atoms Module MvPolynomial
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

def rationalRowGauge (A:(Fin 3→SourceField K)≃ₗ[SourceField K](Fin 3→SourceField K)) :
    MatThree (SourceField K):=Matrix.of (RationalConic.gaugeDualRows A)

theorem rationalRowGauge_det_ne_zero
    (A:(Fin 3→SourceField K)≃ₗ[SourceField K](Fin 3→SourceField K)) :
    (rationalRowGauge A).det≠0 := by
  intro hz
  obtain ⟨x,hx,hx0⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr hz
  apply hx
  apply A.symm.injective
  funext j
  have hh:=congrFun hx0 j
  change dotProduct (RationalConic.gaugeDualRows A j) x=0 at hh
  rw [RationalConic.gaugeDualRows_apply] at hh
  simpa using hh

theorem rationalRowGauge_test
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (S:RationalZeroStationData T) (j:Fin 5):
    rationalRowGauge S.A * S.C j=movingHankelFiveTests S.r j := by
  ext p s
  change Matrix.vecMul (RationalConic.gaugeDualRows S.A p) (S.C j) s=_
  rw [S.hHankel]
  rfl

theorem symbolic_hankel_row_aggregate
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (hm:AtomMaximal T) (hi:Fintype.card I=21)
    (hAtoms:(cAtoms T).card≤1) (S:RationalZeroStationData T):
    ∀ v:Fin 3→SourceField K,(∀ j:Fin 7,dotProduct (S.r j) v=0)→v=0 := by
  let F:=SourceField K
  let L:=AlgebraicClosure F
  let e:F→+*L:=algebraMap F L
  let T':=symbolicTape T
  let U:=T'.map e
  let eta:Fin 3→L:=fun j=>e (symbolicSource K j)
  let C:Fin 5→MatThree L:=fun j=>(S.C j).map e
  let G:MatThree L:=(rationalRowGauge S.A).map e
  let r:Fin 7→Fin 3→L:=fun j q=>e (S.r j q)
  have heta:eta≠0:=by
    intro hz
    apply symbolicSource_ne_zero K
    funext j
    exact e.injective (by simpa [eta] using congrFun hz j)
  have hCI:LinearIndependent L C:=physical_test_linearIndependent_map e S.C S.hCI
  have hCm:∀ j,C j∈U.physicalE eta:=fun j=>physicalE_test_scalar_extension e T' (symbolicSource K) (S.C j) (S.hCm j)
  have hG:G.det≠0:=by
    change (e.mapMatrix (rationalRowGauge S.A)).det≠0
    rw [←e.map_det]
    exact (map_ne_zero e).2 (rationalRowGauge_det_ne_zero S.A)
  have hC(j:Fin 5):G*C j=movingHankelFiveTests r j:=by
    change (rationalRowGauge S.A).map e*(S.C j).map e=_
    rw [←Matrix.map_mul,rationalRowGauge_test T S j]
    rfl
  have hgen:∀ u:Fin 3→L,u≠0→∀ B:MatThree L,
      (∀ i,U.maskLin eta u i*U.beta B i=0)→B=0:=
    fun u hu B hzero=>symbolic_support_zeroFree_extension hm hi hAtoms e u B hu hzero
  have hh:=native_hankel_full_row_aggregate U ((symbolicTape_exact hm.1).map e) hi eta heta C hCI hCm G hG r hC hgen
  intro v hv
  have hz:∀ j:Fin 7,dotProduct (r j) (fun q=>e (v q))=0:=by
    intro j
    change (∑ q,r j q*e (v q))=0
    simp only [r,←map_mul,←map_sum]
    change e (dotProduct (S.r j) v)=0
    rw [hv,map_zero]
  have hv0:=hh _ hz
  funext q
  exact e.injective (by simpa using congrFun hv0 q)

theorem symbolic_hankel_rank_bounds
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (hm:AtomMaximal T) (hi:Fintype.card I=21)
    (hAtoms:(cAtoms T).card≤1) (S:RationalZeroStationData T):
    4≤(movingHankel6 S.r).rank∧(movingHankel6 S.r).rank≤6 := by
  have hLI:LinearIndependent (SourceField K) (movingHankelFiveTests S.r):=by
    have hG:=leftMatrixLin_injective (rationalRowGauge S.A)⁻¹ (rationalRowGauge S.A)
      (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (rationalRowGauge_det_ne_zero S.A)))
    have hh:=S.hCI.map' (leftMatrixLin (rationalRowGauge S.A)) (LinearMap.ker_eq_bot.mpr hG)
    have he:leftMatrixLin (rationalRowGauge S.A) ∘ S.C=movingHankelFiveTests S.r:=funext (rationalRowGauge_test T S)
    rwa [he] at hh
  exact ⟨moving_hankel_rank_ge_four S.r (symbolic_hankel_row_aggregate hm hi hAtoms S)
    (moving_hankel5_ker_dim S.r hLI), by simpa using Matrix.rank_le_card_height (movingHankel6 S.r)⟩

set_option pp.fullNames true
#print axioms rationalRowGauge_det_ne_zero
#print axioms rationalRowGauge_test
#print axioms symbolic_hankel_row_aggregate
#print axioms symbolic_hankel_rank_bounds
end M3Integration
