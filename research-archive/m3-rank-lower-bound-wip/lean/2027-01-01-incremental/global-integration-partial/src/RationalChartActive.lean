import SymbolicFixedLowTransfer
import ZeroStationSevenGroupExclusion
import SymbolicInactiveBank

/-! At least one high literal must be present in the rational
zero-station chart; five distinct active low directions would force
every literal active U to be low. Hence at most four low directions,
and the exact seven-moment obstruction requires at least eight nodes. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3NoConic MvPolynomial
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem nonzero_outer_product {F:Type*} [Field F] (a b:Fin 3→F) (ha:a≠0) (hb:b≠0):
    Matrix.vecMulVec a b≠0 := by
  obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord ha
  obtain ⟨q,hq⟩:=M3Pointcap.exists_nonzero_coord hb
  intro hz
  exact mul_ne_zero hp hq (congrFun (congrFun hz p) q)

theorem binaryQuadratic_affine_eq_field {F:Type*} [Field F] (t:F):
    binaryQuadratic 1 t=affineQuad t := by
  funext j
  fin_cases j <;> simp [binaryQuadratic,affineQuad]

theorem dyad_chart_active_field {F J:Type*} [Field F]
    (a z b c:J→Fin 3→F) (w:J→F)
    (ha:∀i,a i≠0) (hb:∀i,b i≠0) (hc:∀i,c i≠0)
    (he:∀i,Matrix.vecMulVec (a i) (z i)=w i • Matrix.vecMulVec (b i) (c i)) :
    (∀i,w i≠0↔z i≠0)∧∃ sigma:J→F,(∀i,w i≠0→sigma i≠0)∧
      ∀i,w i≠0→a i=sigma i • b i := by
  have hiff(i:J):w i≠0↔z i≠0:=by
    constructor
    · intro hw hz
      have hh:=he i
      rw [hz,Matrix.vecMulVec_zero] at hh
      exact smul_ne_zero hw (nonzero_outer_product _ _ (hb i) (hc i)) hh.symm
    · intro hz hw
      have hh:=he i
      rw [hw,zero_smul] at hh
      exact nonzero_outer_product _ _ (ha i) hz hh
  have hscalar(i:J):∃ s:F,w i≠0→s≠0∧a i=s • b i:=by
    by_cases hw:w i≠0
    · obtain ⟨s,hs,hh⟩:=RationalConic.dyad_equal_implies_first_proportional
        _ _ _ _ (ha i) ((hiff i).mp hw) _ (he i)
      exact ⟨s,fun _=>⟨hs,hh⟩⟩
    · exact ⟨0,fun h=>False.elim (hw h)⟩
  choose s hs using hscalar
  exact ⟨hiff,s,fun i hi=>(hs i hi).1,fun i hi=>(hs i hi).2⟩

theorem rational_chart_active_iff
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (hm:AtomMaximal T) (hi:Fintype.card I=21)
    (P:FixedGenericProfile T) (hd:P.d=3) (S:RationalZeroStationData T)
    (hdyad:∀ i,Matrix.vecMulVec (((symbolicTape T).U i).mulVec (symbolicSource K)) (symbolicZeroStationWord P hd i)=
        S.w i • Matrix.vecMulVec (S.A (binaryQuadratic 1 (S.t (S.g i)))) (S.B (binaryQuadratic 1 (S.t (S.g i))))) :
    (∀ i,S.w i≠0↔symbolicZeroStationWord P hd i≠0)∧
    ∃ sigma:I→SourceField K,(∀ i,S.w i≠0→sigma i≠0)∧
      ∀ i,S.w i≠0→((symbolicTape T).U i).mulVec (symbolicSource K)=
        sigma i • S.A (affineQuad (S.t (S.g i))) := by
  have hmin:=exact_length21_minimal hm.1 (by decide) (by decide) (by decide) hi.le
  have hU(i:I):T.U i≠0:=minimal_U_nonzero hmin i
  have ha(i:I):((symbolicTape T).U i).mulVec (symbolicSource K)≠0:=symbolic_eval_of_nonzero_literal _ (hU i)
  have hnz (A:(Fin 3→SourceField K)≃ₗ[SourceField K](Fin 3→SourceField K)) (t:SourceField K):
      A (affineQuad t)≠0:=by
    intro hz
    have hh:=A.injective (hz.trans (map_zero A).symm)
    have h0:=congrFun hh 0
    simp [affineQuad] at h0
  have hdyad' (i:I):Matrix.vecMulVec (((symbolicTape T).U i).mulVec (symbolicSource K)) (symbolicZeroStationWord P hd i)=
        S.w i • Matrix.vecMulVec (S.A (affineQuad (S.t (S.g i)))) (S.B (affineQuad (S.t (S.g i)))) := by
    have hh:=hdyad i
    rw [binaryQuadratic_affine_eq_field] at hh
    exact hh
  exact dyad_chart_active_field _ _ _ _ S.w ha (fun i=>hnz S.A _) (fun i=>hnz S.B _) hdyad'

set_option pp.fullNames true
#print axioms dyad_chart_active_field
#print axioms rational_chart_active_iff
end M3Integration
