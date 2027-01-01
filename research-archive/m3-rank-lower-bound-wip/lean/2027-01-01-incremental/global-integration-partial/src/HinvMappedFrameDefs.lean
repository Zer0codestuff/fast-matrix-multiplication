import HinvNodeResponse
import SymbolicHankelRank

/-! A rational invertible Hankel chart is extended to its
algebraic closure with actual native response frame and
rank-one determinant guard. No generic conductor dimension
equality after extension is used. -/
noncomputable section
namespace M3Integration
open Classical Module MvPolynomial
open scoped Matrix BigOperators
open M3Foundation M3Native M3Conductor M3Atoms
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

abbrev SourceClosure (K:Type*) [Field K]:=AlgebraicClosure (SourceField K)
def sourceClosureEmbedding (K:Type*) [Field K]:SourceField K→+*SourceClosure K:=
  algebraMap _ _
def extendedSymbolicTape (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I):
    MatrixTape (SourceClosure K) (Fin 3) (Fin 3) (Fin 3) I:=
  (symbolicTape T).map (sourceClosureEmbedding K)
def extendedSymbolicSource (K:Type*) [Field K]:Fin 3→SourceClosure K:=
  fun j=>sourceClosureEmbedding K (symbolicSource K j)

theorem short_hankel_bijective_of_rank_six {F:Type*} [Field F] (r:Fin 7→Fin 3→F)
    (hRank:(movingHankel6 r).rank=6):
    Function.Bijective (movingHankel6 r).mulVecLin := by
  let R:=movingHankel6 r
  have hh:=R.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,hRank,Module.finrank_fintype_fun_eq_card,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fin] at hh
  have hK:R.mulVecLin.ker=⊥:=Submodule.finrank_eq_zero.mp (by omega)
  refine ⟨LinearMap.ker_eq_bot.mp hK,?_⟩
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [Matrix.finrank_range_mulVecLin,hRank,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]

structure HinvMappedFrame
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (S:RationalZeroStationData T) where
  probe:Fin 2→Fin 3→SourceField K
  hProbe:LinearIndependent (SourceField K) probe
  hAnn:∀j,dotProduct (probe j) (symbolicSource K)=0
  r:Fin 7→Fin 3→SourceClosure K
  G:MatThree (SourceClosure K)
  hr:r=(fun j q=>sourceClosureEmbedding K (S.r j q))
  hG:G=(rationalRowGauge S.A).map (sourceClosureEmbedding K)
  hG0:G.det≠0
  hShort:Function.Bijective (movingHankel6 r).mulVecLin
  hLong:Module.finrank (SourceClosure K) (movingHankel5 r).mulVecLin.ker=4
  chart:HinvCoordinateChart r G
  b:Fin 2→Fin 4×Fin 2→SourceClosure K
  hFrame:Submodule.span (SourceClosure K) (Set.range b)=
    Submodule.span (SourceClosure K) (Set.range (chartResponseColumn
      (extendedSymbolicTape T) (extendedSymbolicSource K) chart
      (fun j q=>sourceClosureEmbedding K (probe j q))))
  hGuard:RankOneResponseGuard chart.M (chartResponseFrame chart b)


set_option pp.fullNames true
#print axioms short_hankel_bijective_of_rank_six
end M3Integration
