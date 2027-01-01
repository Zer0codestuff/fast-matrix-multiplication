import TangentPhysicalGauge
import TangentResponseRank

/-! The projected native response budget after a first-column gauge.
The two probe words for each normal are the exact coefficient rows
for weighted dyads. The resulting single rowspace is the one needed
by the tangent separation argument. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Conductor Module
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]

theorem tangent_coeff_response_budget
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (hi:Fintype.card I=21) (eta:Fin 3→K) (heta:eta≠0)
    (E:Submodule K (MatThree K)) (hE:E≤T.physicalE eta)
    (P Pinv:MatThree K) (hP:P*Pinv=1)
    (f g:Fin 3→K) (hf:dotProduct f eta=0) (hg:dotProduct g eta=0)
    (lam:I→K) (b c:I→Fin 3→K)
    (hb:∀ i,b i=(T.V i).transpose.mulVec f)
    (hc:∀ i,c i=(T.V i).transpose.mulVec g)
    (hrel:∀ i,Pinv.mulVec ((T.U i).mulVec eta)=lam i • b i) :
    let L:=frobNormalBank (E.map (leftMatrixLin Pinv))
    ∃ R:Submodule K (I→K),
      Module.finrank K R+2*Module.finrank K E≤12 ∧
      Module.finrank K L+Module.finrank K E=9 ∧
      ((tangentCoeffLin lam b b).domRestrict L).range≤R ∧
      ((tangentCoeffLin lam b c).domRestrict L).range≤R := by
  let L:=frobNormalBank (E.map (leftMatrixLin Pinv))
  let N:=L.map (tangentNormalToPhysical Pinv)
  let d:=Module.finrank K N
  let B:=Module.finBasisOfFinrankEq K N (rfl:Module.finrank K N=d)
  let probe:Fin 2→Fin 3→K:=![f,g]
  let M:Matrix (Fin d×Fin 2) I K:=Matrix.of fun p i=>physicalProbeMap N B probe (T.physicalQ eta i) p
  let R:=Submodule.span K (Set.range M.row)
  have hN:∀ X∈N,∀ C∈E,tracePairLin C X=0 := by
    rintro X ⟨Y,hY,rfl⟩
    exact tangent_normal_is_physical Pinv E Y hY
  have hProbe:∀ j,dotProduct (probe j) eta=0:=by
    intro j
    fin_cases j <;> first | exact hf | exact hg
  have hR:=projected_physical_budget T h eta heta E hE N hN B probe hProbe
  change M.rank+9+2*Module.finrank K E≤Fintype.card I at hR
  have hRR:Module.finrank K R=M.rank:=Matrix.finrank_span_range_row _
  have hE':Module.finrank K (E.map (leftMatrixLin Pinv))=Module.finrank K E:=
    (Submodule.equivMapOfInjective _ (leftMatrixLin_injective P Pinv hP) E).finrank_eq.symm
  have hL:=frobNormalBank_dimension_all (E.map (leftMatrixLin Pinv))
  change Module.finrank K L+Module.finrank K (E.map (leftMatrixLin Pinv))=9 at hL
  rw [hE'] at hL
  refine ⟨R,by omega,hL,?_,?_⟩
  · rintro w ⟨X,rfl⟩
    let Y:N:=⟨tangentNormalToPhysical Pinv X.val,⟨X.val,X.property,rfl⟩⟩
    have hh:=physical_response_word_mem T eta N B probe Y 0
    change (fun i=>dotProduct f (T.physicalQ eta i (tangentNormalToPhysical Pinv X.val)))∈R at hh
    have he:((tangentCoeffLin lam b b).domRestrict L) X=
        (fun i=>dotProduct f (T.physicalQ eta i (tangentNormalToPhysical Pinv X.val))) := by
      funext i
      rw [physical_response_gauged_coeff,hrel,←hb,Matrix.smul_vecMulVec,map_smul]
      rfl
    rwa [he]
  · rintro w ⟨X,rfl⟩
    let Y:N:=⟨tangentNormalToPhysical Pinv X.val,⟨X.val,X.property,rfl⟩⟩
    have hh:=physical_response_word_mem T eta N B probe Y 1
    change (fun i=>dotProduct g (T.physicalQ eta i (tangentNormalToPhysical Pinv X.val)))∈R at hh
    have he:((tangentCoeffLin lam b c).domRestrict L) X=
        (fun i=>dotProduct g (T.physicalQ eta i (tangentNormalToPhysical Pinv X.val))) := by
      funext i
      rw [physical_response_gauged_coeff,hrel,←hc,Matrix.smul_vecMulVec,map_smul]
      rfl
    rwa [he]

set_option pp.fullNames true
#print axioms tangent_coeff_response_budget
end M3Integration
