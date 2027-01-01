import GenericDyadGroups

/-! Generic zero-station finite-dyad branch with actual tape labels.
Only explicit generic-direction and conductor-word hypotheses, five
dyad-bank dimension, and group-count <=6 are required. -/
open scoped BigOperators Matrix
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3SharpPlane Module
variable {K P Q S I R:Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [Fintype R] [DecidableEq I]

theorem generic_finite_zero_station_atom
    {T:MatrixTape K P Q S I} (hm:T.IsMinimal)
    (hp:Fintype.card P=3) (hq:Fintype.card Q=3) (hr:Fintype.card R=3)
    (hpoint:PointCapacity T) (eta:Q→K)
    (hgen:MMRank.MatrixDirectionGeneric T.U eta)
    (hne:∀ i,(T.U i).mulVec eta≠0)
    (d:I→R→K)
    (hword:∀ p r,(fun i=>(T.U i).mulVec eta p*d i r)∈T.gammaLin.range)
    (hz:∀ x:P→K,∀ y:R→K,x≠0→y≠0→evalBank (fun i=>(T.U i).mulVec eta) x*evalBank d y≠0)
    (hspan:Module.finrank K (Submodule.span K
      (Set.range fun i=>Matrix.vecMulVec ((T.U i).mulVec eta) (d i)))=5)
    (hfinite:(projectiveGroups (fun i=>Matrix.vecMulVec ((T.U i).mulVec eta) (d i))).card≤6) :
    ∃ G:Finset I,CAtom T G := by
  classical
  let a:I→P→K:=fun i=>(T.U i).mulVec eta
  let w:I→Matrix P R K:=fun i=>Matrix.vecMulVec (a i) (d i)
  let J:=ProjectiveGroup w
  let aa:J→P→K:=fun j=>a (groupRepresentative w j)
  let dd:J→R→K:=fun j=>d (groupRepresentative w j)
  let group:I→Option J:=labelGroup w
  let wt:I→K:=labelWeight w
  have hspan' : Module.finrank K (Submodule.span K (Set.range fun j=>Matrix.vecMulVec (aa j) (dd j)))=5 := by
    rw [←dyadGroup_span w]
    exact hspan
  have hJ:Fintype.card J≤6 := by
    change Fintype.card {g // g∈projectiveGroups w}≤6
    rw [Fintype.card_coe]
    exact hfinite
  have ha:∀ j,aa j≠0 := fun j=>hne _
  have hd (j:J):dd j≠0 := by
    intro hh
    have hnon:Matrix.vecMulVec (aa j) (dd j)≠0:=(groupRepresentative_spec w j).1
    exact hnon (by simp [hh])
  have hgroup (i:I) : w i=match group i with
    | none=>0
    | some j=>wt i • Matrix.vecMulVec (aa j) (dd j) := by
    cases hi:group i with
    | none => exact (labelGroup_none_iff w i).mp hi
    | some j => exact (labelWeight_spec w i j hi).2
  have hActive (j:J):∃ i,group i=some j ∧ wt i≠0 := by
    let i:=groupRepresentative w j
    have hi:group i=some j:=groupRepresentative_label w j
    exact ⟨i,hi,(labelWeight_spec w i j hi).1⟩
  have hDistinct (j k:J) (hjk:j≠k):
    Matrix.vecMulVec (aa k) (dd k)∉K∙Matrix.vecMulVec (aa j) (dd j):=
      dyadGroup_distinct w j k hjk
  have hzeroGroup (x:P→K) (y:R→K) (hx:x≠0) (hy:y≠0) :
      evalBank aa x*evalBank dd y≠0 := by
    intro he
    apply hz x y hx hy
    funext i
    let φ:Module.Dual K (Matrix P R K):=(dotLin x).comp (rightApply y)
    have hcontract (a':P→K) (b':R→K) :
        φ (Matrix.vecMulVec a' b')=dotProduct a' x*dotProduct b' y := by
      change dotProduct x ((Matrix.vecMulVec a' b').mulVec y)=_
      rw [vecMulVec_mulVec_row,dotProduct_smul,dotProduct_comm x a']
      simp [smul_eq_mul,mul_comm]
    have hh:=congrArg φ (hgroup i)
    cases hi:group i with
    | none =>
        rw [hi] at hh
        change φ (Matrix.vecMulVec (a i) (d i))=φ 0 at hh
        rw [hcontract,map_zero] at hh
        exact hh
    | some j =>
        rw [hi] at hh
        change φ (Matrix.vecMulVec (a i) (d i))=φ (wt i • Matrix.vecMulVec (aa j) (dd j)) at hh
        rw [hcontract,map_smul,hcontract,smul_eq_mul] at hh
        have h0:=congrFun he j
        change dotProduct (aa j) x*dotProduct (dd j) y=0 at h0
        rw [h0,mul_zero] at hh
        exact hh
  have hrep (j:J) (i:I) (hi:i∈groupLabels group j) :
      ∃ c:K,c≠0 ∧ (T.U i).mulVec eta=c • aa j := by
    have hi':group i=some j:=(mem_groupLabels group j i).mp hi
    have hiw:=labelWeight_spec w i j hi'
    have hdi:d i≠0 := by
      intro hh
      have hni: w i≠0:=((labelGroup_some_iff w i j).mp hi').1
      exact hni (by simp [w,hh])
    exact dyad_equal_implies_first_proportional _ _ _ _ (hne i) hdi _ hiw.2
  have htype := generic_group_low_high T eta hgen group aa ha hne hrep
  have hreal := groupWords_of_coordinates T a d hword group wt
    (fun j=>Matrix.vecMulVec (aa j) (dd j)) hgroup
  exact finite_zero_station_atom hm hp hq hr hpoint aa dd ha hd hDistinct hzeroGroup
    group wt hreal hActive htype hJ hspan'

#print axioms generic_finite_zero_station_atom
end M3Integration
