import NativeStationaryWord
import AtomStationarity
import SecondConductorPointWord
import SecondConductorPhysical
/-! When t>=3 the first product has rank at most one. A nonzero first
conductor is automatically a stationary mask word, and reciprocity
makes its literal native test a rank-one outer product. No extra
atom-count premise is needed in this branch. -/
open scoped BigOperators Matrix
namespace M3Foundation
open Module M3Atoms M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem MatrixTape.BrentExact.second_three_station_data
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta:Fin 3→K)
    (heta:eta≠0) (h1:1∈T.maskSpace eta)
    (hnz:∀ u:Fin 3→K,u≠0→∀ B:Matrix (Fin 3) (Fin 3) K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (ht:3≤Module.finrank K (T.secondZ eta)) (hD:T.conductorD eta≠⊥) :
    Nonempty (StationaryWordData T eta) := by
  have hE:=h.secondConductor_ge_three_physical_le_one (by simp) (by simp) (by simp) eta heta h1 hnz ht
  have hDD:=h.secondConductor_ge_three_first_le_one (by simp) (by simp) (by simp) eta heta h1 hnz ht
  obtain ⟨d,hd,hd0⟩:=(Submodule.ne_bot_iff _).mp hD
  have hdE:d∈T.conductorE eta:=conductor_le_productSpan_of_one h1 hd
  have he:K∙d=T.conductorE eta:=Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hdE)
    (by rwa [finrank_span_singleton hd0])
  have heD:K∙d=T.conductorD eta:=Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hd)
    (by rwa [finrank_span_singleton hd0])
  obtain ⟨i,hi⟩:=M3Pointcap.exists_nonzero_coord hd0
  let a:Fin 3→K:=(T.U i).mulVec eta
  have h10:=h1
  obtain ⟨u0,hu0⟩:=h10
  have ha0:dotProduct u0 a=1:=by
    have hh:=congrFun hu0 i
    rw [T.maskLin_dot] at hh
    exact hh
  have ha:a≠0:=by intro hz;rw [hz,dotProduct_zero] at ha0;exact zero_ne_one ha0
  have hstat (u:Fin 3→K) (j:I):T.maskLin eta u j*d j=dotProduct u a*d j:=by
    have hh:T.maskLin eta u*d∈T.conductorE eta:=mul_mem_productSpan (show T.maskLin eta u∈T.maskSpace eta from ⟨u,rfl⟩) hd
    rw [←he] at hh
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hh
    have hi':c*d i=T.maskLin eta u i*d i:=congrFun hc i
    have hc':c=dotProduct u a:=by rw [←T.maskLin_dot];exact mul_right_cancel₀ hi hi'
    have hj:=congrFun hc j
    change c*d j=T.maskLin eta u j*d j at hj
    rw [hc'] at hj
    exact hj.symm
  have htest:d∈T.testCode:=conductor_le_of_one h1 hd
  obtain ⟨C,hC⟩:=htest
  have hC0:C≠0:=by intro hz;rw [hz,map_zero] at hC;exact hd0 hC.symm
  let s:=Matrix.vecMul u0 C
  have houter:C=Matrix.vecMulVec a s := stationary_test_is_outer h eta heta C a u0 ha ha0 (fun u i=>by
    change T.maskLin eta u i*T.gammaLin C i=dotProduct u a*T.gammaLin C i
    rw [hC];exact hstat u i)
  have hs:s≠0:=by intro hz;apply hC0;rw [houter,hz,Matrix.vecMulVec_zero]
  refine ⟨⟨a,s,ha,hs,?_,?_⟩⟩
  · rw [←houter,show T.gamma C=d from hC]
    exact heD.symm
  · intro u j
    rw [←houter,show T.gamma C=d from hC]
    exact hstat u j

#print axioms MatrixTape.BrentExact.second_three_station_data
end M3Foundation
