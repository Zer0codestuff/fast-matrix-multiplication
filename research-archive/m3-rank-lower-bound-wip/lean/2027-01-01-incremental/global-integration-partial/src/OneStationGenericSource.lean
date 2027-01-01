import OneStationAtomChoice
import DenseNormalizedSource
import OneStationPhysicalChart

/-! Any remaining t0 profile with a single actual station has the
exact cubic chart at one normalized source in every prescribed
nonempty polynomial open. Station support and total maximality
are preserved by normalization. The coupled/disjoint distinction
is already the actual StationCubicChart.infinity field. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms MvPolynomial Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

structure OneStationNormalizedChartData
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta u0:Fin 3→K) where
  src:LowAtomNormalizedSource T eta u0
  ht:Module.finrank K (T.secondZ eta)=0
  hd:Module.finrank K (T.conductorD eta)=3
  he:Module.finrank K (T.conductorE eta)=5
  G:Finset I
  a:Fin 3→K
  r:Fin 3→K
  ha:a≠0
  hr:r≠0
  hG:activeSlice T (Matrix.vecMulVec a r)=G
  h3:G.card=3
  unique:∀ H:Finset I,CAtom T H→H=G
  j0:I
  hj0:j0∈G
  chart:StationCubicChart T eta G j0 (Matrix.vecMulVec a r)

theorem oneStation_normalized_chart_with_open
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (P:FixedGenericProfile T)
    (hm:AtomMaximal T) (hi:Fintype.card I=21) (hAtoms:(cAtoms T).card≤1)
    (hSome:∃ G:Finset I,CAtom T G) (ht:P.t=0) (hd:P.d=3) (he:P.e=5)
    (p:MvPolynomial (Fin 3) K) (hp:p≠0) :
    ∃ eta:Fin 3→K,∃ c:I→K,∃ u0:Fin 3→K,
      (∀ i,c i≠0)∧eval eta p≠0∧Nonempty (OneStationNormalizedChartData (T.rescaleU c) eta u0) := by
  obtain ⟨eta,hη,hG⟩:=(P.dense_source hm hi hAtoms) p hp
  obtain ⟨⟨c,u0,hc,⟨src⟩⟩,hp0⟩:=hG
  let T':=T.rescaleU c
  obtain ⟨hd0,he0,ht0⟩:=P.normalized_dimensions eta hp0 c hc
  obtain ⟨a,r,j0,ha,hr,h3,hj0,hUnique⟩:=normalized_unique_atom T hAtoms hSome c hc
  let G:=activeSlice T' (Matrix.vecMulVec a r)
  obtain ⟨chart⟩:=actual_one_station_cubic_chart src.hm hi eta u0 src.heta src.hn src.hdir src.hcol src.hray src.hEvalPlane a r ha hr h3 hUnique
    (hd0.trans hd) (he0.trans he) j0 hj0
  exact ⟨eta,c,u0,hc,hη,⟨⟨src,ht0.trans ht,hd0.trans hd,he0.trans he,G,a,r,ha,hr,rfl,h3,hUnique,j0,hj0,chart⟩⟩⟩

set_option pp.fullNames true
#print axioms oneStation_normalized_chart_with_open
end M3Integration
