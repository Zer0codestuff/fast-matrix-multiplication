import HinvChartResponseGuard

/-! Exact constructor after decomposition into the scalar native
chart, independent probes, response bank and physical guard. -/
noncomputable section
namespace M3Integration
open Classical Module MvPolynomial
open scoped Matrix BigOperators
open M3Foundation M3Native M3Conductor M3Atoms
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem hinv_mapped_frame
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (hm:AtomMaximal T) (hi:Fintype.card I=21) (hAtoms:(cAtoms T).card≤1)
    (S:RationalZeroStationData T) (hRank:(movingHankel6 S.r).rank=6):
    Nonempty (HinvMappedFrame T S) := by
  have hShort:Function.Bijective (movingHankel6 (mappedHinvRows S)).mulVecLin:=
    hinv_short_bijective_scalar_extension S.r (sourceClosureEmbedding K) hRank
  have hLong:=mapped_hinv_long_dim S
  have hG:=mapped_hinv_gauge_det S
  obtain ⟨D⟩:=hinv_coordinate_chart (mappedHinvRows S) hShort hLong (mappedHinvGauge S) hG
  obtain ⟨p,hp,hAnn⟩:=independent_annihilating_probes (symbolicSource K) (symbolicSource_ne_zero K)
  obtain ⟨b,hb,hdet⟩:=mapped_hinv_response_exists hm hi hAtoms S D p hp hAnn
  have hguard:=hinv_chart_rankone_guard D hG b hdet
  exact ⟨⟨p,hp,hAnn,mappedHinvRows S,mappedHinvGauge S,rfl,rfl,hG,hShort,hLong,D,b,hb,hguard⟩⟩

set_option pp.fullNames true
#print axioms hinv_mapped_frame
end M3Integration
