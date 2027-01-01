import HinvResponseLinearMaps
import RationalNativeQuartic

/-! A common projected output line for all active response maps
is impossible when each normal evaluation is onto. A single
nonzero physical probe annihilates every active literal V, and
the exact native slice immediately contradicts this. -/
noncomputable section
namespace M3Integration
open Classical Module
open scoped Matrix BigOperators
open M3Foundation M3Native M3Conductor
variable {F I:Type*} [Field F] [Fintype I] [DecidableEq I]

theorem projected_output_line_annihilator
    (probe:Fin 2→Fin 3→F) (hProbe:LinearIndependent F probe)
    (v:Fin 2→F) (hv:v≠0):
    ∃ f:Fin 3→F,f≠0∧∀x:Fin 3→F,probeLin probe x∈F∙v→dotProduct f x=0 := by
  let c:Fin 2→F:=![v 1,-v 0]
  have hc:c≠0:=by
    intro hz
    apply hv
    have h1:v 1=0:=congrFun hz 0
    have h0:v 0=0:=neg_eq_zero.mp (congrFun hz 1)
    funext j
    fin_cases j <;> assumption
  let f:Fin 3→F:=∑j:Fin 2,c j • probe j
  have hf:f≠0:=by
    intro hz
    exact hc (funext fun j=>Fintype.linearIndependent_iff.mp hProbe c hz j)
  have he:dotProduct c v=0:=by
    simp [c,dotProduct,Fin.sum_univ_two]
    ring
  refine ⟨f,hf,?_⟩
  intro x hx
  obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp hx
  have hEval:dotProduct f x=dotProduct c (probeLin probe x):=by
    simp [f,sum_dotProduct,smul_dotProduct,dotProduct,probeLin,Matrix.mulVec,
      Finset.mul_sum,mul_assoc,Fin.sum_univ_three,Fin.sum_univ_two]
    ring
  rw [hEval,←ha,dotProduct_smul,he,smul_zero]

theorem chart_response_common_output_impossible {n:Nat}
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (eta:Fin 3→F) (C0:MatThree F) (hC0:C0≠0)
    {r:Fin 7→Fin 3→F} {G:MatThree F} (C:HinvCoordinateChart r G)
    (probe:Fin 2→Fin 3→F) (hProbe:LinearIndependent F probe)
    (g:I→Fin n) (w sigma:I→F) (a:Fin n→Fin 3→F)
    (hGamma:∀i,T.gamma C0 i=w i)
    (hS:∀i,w i≠0→sigma i≠0)
    (hA:∀i,w i≠0→(T.U i).mulVec eta=sigma i • a (g i))
    (hEval:∀j,Function.Surjective (normalEvalAt C.N (a j)))
    (v:Fin 2→F) (hv:v≠0)
    (hline:∀i,w i≠0→∀y,coordinateResponseLin (chartResponseColumn T eta C probe i) y∈F∙v):
    False := by
  obtain ⟨f,hf,hF⟩:=projected_output_line_annihilator probe hProbe v hv
  have hV(i:I)(hi:w i≠0):(T.V i).transpose.mulVec f=0:=by
    have hAnn(s:Fin 3→F):dotProduct f ((T.V i).mulVec s)=0:=by
      obtain ⟨X,hX⟩:=hEval (g i) s
      change X.val.mulVec (a (g i))=s at hX
      let y:=C.B.equivFun X
      have hh:=hline i hi y
      rw [coordinate_response_eval C,chart_response_at_coordinates] at hh
      have hPhys:C.M y*G=X.val:=by
        rw [←C.hPhysical,C.B.equivFun.symm_apply_apply]
      rw [hPhys,←Matrix.mulVec_mulVec,hA i hi,←Matrix.mulVec_mulVec,Matrix.mulVec_smul,
        Matrix.mulVec_smul,hX,map_smul] at hh
      exact hF _ ((Submodule.smul_mem_iff _ (hS i hi)).mp hh)
    funext j
    have hh:=hAnn (Pi.single j 1)
    rw [Matrix.mulVec_single_one,dotProduct_comm] at hh
    exact hh
  obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord hf
  let theta:Fin 3→F:=Pi.single j (1:F)
  have hft:dotProduct f theta≠0:=by simpa [theta,dotProduct_single_one] using hj
  have hnat:=native_weighted_dyad T h C0 theta f
  have hz:weightedDyad (T.gamma C0) 1 (fun i=>(T.U i).mulVec theta)
      (fun i=>(T.V i).transpose.mulVec f)=0 := by
    unfold weightedDyad
    apply Finset.sum_eq_zero
    intro i hi
    by_cases hw:w i=0
    · simp [hGamma,hw]
    · simp [hV i hw,Matrix.vecMulVec_zero]
  rw [hz] at hnat
  exact (smul_ne_zero hft hC0) hnat.symm

set_option pp.fullNames true
#print axioms projected_output_line_annihilator
#print axioms chart_response_common_output_impossible
end M3Integration
