import SymbolicFixedLowNodesQuadric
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

theorem five_symbolic_low_nodes_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (P:FixedGenericProfile T)
    (hm:AtomMaximal T) (hi:Fintype.card I=21) (hnone:∀ G:Finset I,¬ CAtom T G)
    (hd:P.d=3) (he:P.e=5) (S:RationalZeroStationData T)
    (hact:∀ i,S.w i≠0↔symbolicZeroStationWord P hd i≠0)
    (sigma:I→SourceField K) (hsigma:∀ i,S.w i≠0→sigma i≠0)
    (hA:∀ i,S.w i≠0→((symbolicTape T).U i).mulVec (symbolicSource K)=
        sigma i • S.A (affineQuad (S.t (S.g i))))
    (j:Fin 5→Fin S.n) (hj:Function.Injective j)
    (i:Fin 5→I) (hi':∀ k,S.g (i k)=j k∧S.w (i k)≠0∧literalLowU T (i k)) : False := by
  obtain ⟨c,mu,hc,hmu,hpull⟩:=five_symbolic_low_nodes_fixed_quadric P hm hi hd S sigma hsigma hA j hj i hi'
  apply symbolic_allLow_ground_contradiction P hm hi hnone hd he
  intro l hl
  have hw: S.w l≠0:=(hact l).mpr hl
  apply fixed_quadric_literal_is_low T l c S.A mu hmu hpull
  rw [hA l hw]
  exact quad_affine_gauge_zero_field S.A _ mu (sigma l) (S.t (S.g l)) hpull

set_option pp.fullNames true
#print axioms five_symbolic_low_nodes_impossible
end M3Integration
