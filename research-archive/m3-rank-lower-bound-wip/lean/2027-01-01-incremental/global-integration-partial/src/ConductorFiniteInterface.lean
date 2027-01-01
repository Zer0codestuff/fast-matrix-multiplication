import GenericFiniteZeroStation
import ConductorWordGeometry
import Mathlib.LinearAlgebra.Dimension.Free

/-! Actual first-conductor basis/coordinate connection for the
zero-station d=3,e=5 finite-dyad branch. One geometric cardinal
hypothesis remains explicit. -/
open scoped BigOperators Matrix
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3SharpPlane Module
variable {K P Q S I:Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [DecidableEq I]

noncomputable def conductorCoordinates (T:MatrixTape K P Q S I) (eta:Q→K)
    (hd:Module.finrank K (T.conductorD eta)=3) : I→Fin 3→K :=
  fun i j=>(Module.finBasisOfFinrankEq K (T.conductorD eta) hd j).val i

theorem evalBank_conductorCoordinates_range (T:MatrixTape K P Q S I) (eta:Q→K)
    (hd:Module.finrank K (T.conductorD eta)=3) :
    (evalBank (conductorCoordinates T eta hd)).range=T.conductorD eta := by
  classical
  let B:=Module.finBasisOfFinrankEq K (T.conductorD eta) hd
  have he (z:Fin 3→K) : evalBank (conductorCoordinates T eta hd) z =
      (∑ j,z j • (B j).val) := by
    funext i
    change (∑ j,(B j).val i*z j)=∑ j,z j*(B j).val i
    simp_rw [mul_comm]
  apply le_antisymm
  · rintro v ⟨z,rfl⟩
    rw [he]
    exact Submodule.sum_mem _ (fun j _=>(T.conductorD eta).smul_mem _ (B j).property)
  · intro v hv
    refine ⟨fun j=>B.repr ⟨v,hv⟩ j,?_⟩
    rw [he]
    have hh:=congrArg Subtype.val (B.sum_repr ⟨v,hv⟩)
    simpa only [Submodule.coe_sum,Submodule.coe_smul] using hh

theorem evalBank_mask_eq (T:MatrixTape K P Q S I) (eta:Q→K) :
    evalBank (fun i=>(T.U i).mulVec eta)=T.maskLin eta := by
  ext x i
  change dotProduct ((T.U i).mulVec eta) x=T.maskLin eta x i
  rw [T.maskLin_dot,dotProduct_comm]

theorem actual_conductor_dyadCode_eq (T:MatrixTape K P Q S I) (eta:Q→K)
    (hd:Module.finrank K (T.conductorD eta)=3) :
    dyadCode (fun i=>(T.U i).mulVec eta) (conductorCoordinates T eta hd)=T.conductorE eta := by
  unfold dyadCode
  rw [evalBank_mask_eq,evalBank_conductorCoordinates_range]
  rfl

theorem actual_conductor_coordinate_words (T:MatrixTape K P Q S I) (eta:Q→K)
    (hd:Module.finrank K (T.conductorD eta)=3) :
    ∀ p j,(fun i=>(T.U i).mulVec eta p*conductorCoordinates T eta hd i j)∈T.gammaLin.range := by
  intro p j
  apply T.conductorE_le_testCode eta
  rw [←actual_conductor_dyadCode_eq T eta hd]
  exact dyad_coordinate_mem _ _ p j

theorem conductor_finite_selector_atom
    {T:MatrixTape K P Q S I} (hm:T.IsMinimal)
    (hp:Fintype.card P=3) (hq:Fintype.card Q=3)
    (hpoint:PointCapacity T) (eta:Q→K)
    (hgen:MMRank.MatrixDirectionGeneric T.U eta)
    (hne:∀ i,(T.U i).mulVec eta≠0)
    (hM:Module.finrank K (T.maskSpace eta)=3)
    (hd:Module.finrank K (T.conductorD eta)=3)
    (he:Module.finrank K (T.conductorE eta)=5)
    (hz:∀ m∈T.maskSpace eta,∀ d∈T.conductorD eta,m≠0→d≠0→m*d≠0)
    (hfinite:(projectiveGroups (fun i=>Matrix.vecMulVec ((T.U i).mulVec eta)
      (conductorCoordinates T eta hd i))).card≤6) :
    ∃ G:Finset I,CAtom T G := by
  classical
  let a:I→P→K:=fun i=>(T.U i).mulVec eta
  let b:I→Fin 3→K:=conductorCoordinates T eta hd
  have hcode : dyadCode a b=T.conductorE eta:=actual_conductor_dyadCode_eq T eta hd
  have hspan:Module.finrank K (Submodule.span K (Set.range fun i=>Matrix.vecMulVec (a i) (b i)))=5 := by
    rw [←dyadCode_rank_eq_span,hcode,he]
  have hrA:(evalBank a).range=T.maskSpace eta:=by rw [evalBank_mask_eq];rfl
  have hrB:(evalBank b).range=T.conductorD eta:=evalBank_conductorCoordinates_range T eta hd
  have hiA:Function.Injective (evalBank a) := by
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    have hh:=LinearMap.finrank_range_add_finrank_ker (evalBank a)
    rw [hrA,hM,Module.finrank_fintype_fun_eq_card,hp] at hh
    omega
  have hiB:Function.Injective (evalBank b) := by
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    have hh:=LinearMap.finrank_range_add_finrank_ker (evalBank b)
    rw [hrB,hd,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    omega
  have hp0 (x:P→K) (y:Fin 3→K) (hx:x≠0) (hy:y≠0) : evalBank a x*evalBank b y≠0 := by
    apply hz
    · rw [←hrA]
      exact ⟨x,rfl⟩
    · rw [←hrB]
      exact ⟨y,rfl⟩
    · intro h
      apply hx
      apply hiA
      simpa using h
    · intro h
      apply hy
      apply hiB
      simpa using h
  exact generic_finite_zero_station_atom hm hp hq (by decide) hpoint eta hgen hne b
    (actual_conductor_coordinate_words T eta hd) hp0 hspan hfinite

#print axioms evalBank_conductorCoordinates_range
#print axioms actual_conductor_dyadCode_eq
#print axioms actual_conductor_coordinate_words
#print axioms conductor_finite_selector_atom
end M3Integration
