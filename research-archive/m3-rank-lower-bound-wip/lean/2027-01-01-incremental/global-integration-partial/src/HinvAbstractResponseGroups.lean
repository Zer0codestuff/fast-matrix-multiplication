import HinvCommonOutput
import HinvResponseNodeCount

/-! Exact group costs and response dimensions produce the
weighted degree count, without assuming the two held banks
are proportional simultaneously. -/
noncomputable section
namespace M3Integration
open Classical Module MvPolynomial
open scoped Matrix BigOperators
variable {F J:Type*} [Field F] [IsAlgClosed F] [Fintype J] [DecidableEq J]

theorem hinv_cost_at_most_two_terminal
    {r:Fin 7→Fin 3→F} {G:MatThree F} (C:HinvCoordinateChart r G)
    (b:Fin 2→Fin 4×Fin 2→F) (hB:LinearIndependent F b)
    (hGuard:RankOneResponseGuard C.M (chartResponseFrame C b))
    (hQ:∃y:Fin 4→F,(chartResponseFrame C b y).det≠0)
    (t:J→F) (ht:Function.Injective t)
    (L:J→Submodule F (Fin 4×Fin 2→F))
    (hL:∀j,L j≤Submodule.span F (Set.range b))
    (hL0:∀j,L j≠⊥)
    (hzero:∀j,∀v∈L j,responseAtNormal C.N C.B
      (C.B.equivFun.symm (fun i=>eval ![1,t j] (C.k i))) v=0)
    (cost:J→Nat) (hcost:14≤∑j,cost j) (hcap:∀j,cost j≤2)
    (hOne:∀j,Module.finrank F (L j)≤1→cost j≤1):False := by
  let R:=chartResponseFrame C b
  let m:J→Nat:=fun j=>if cost j≤1 then 1 else 2
  have hm(j:J):m j=1∨m j=2:=by by_cases h:cost j≤1 <;> simp [m,h]
  have hdom(j:J):cost j≤m j:=by by_cases h:cost j≤1 <;> simp [m,h,hcap j]
  have hs:13≤∑j,m j:=(by decide:13≤14).trans (hcost.trans (Finset.sum_le_sum (fun j _=>hdom j)))
  have hr(j:J):(R (fun i=>eval ![1,t j] (C.k i))).det=0:=by
    obtain ⟨v,hv,hv0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot (hL0 j)
    exact chart_response_det_zero_of_nonzero_group_column C b _ v hv0 (hL j hv) (hzero j v hv)
  have hd(j:J)(hj:m j=2):R (fun i=>eval ![1,t j] (C.k i))=0:=by
    have hc:¬cost j≤1:=by intro he;simpa [m,he] using hj
    have hdim:2≤Module.finrank F (L j):=by
      by_contra! h
      exact hc (hOne j (by omega))
    have hspan:Submodule.span F (Set.range b)=L j:=by
      symm
      apply Submodule.eq_of_le_of_finrank_le (hL j)
      rw [finrank_span_eq_card hB,Fintype.card_fin]
      exact hdim
    exact chart_response_zero_of_full_group C b _ (L j) (le_of_eq hspan) (hzero j)
  exact hinv_weighted_response_terminal C.M R C.hM C.k C.hHom C.hBase C.hK C.hUnique hGuard hQ
    t ht m hm hs hr hd

theorem coordinateResponse_nonzero_functional (v:Fin 4×Fin 2→F) (hv:v≠0):
    ∃i:Fin 2,∃L:(Fin 4→F)→ₗ[F]F,L≠0∧∀y,L y=coordinateResponseLin v y i := by
  obtain ⟨k,hk⟩:=M3Pointcap.exists_nonzero_coord hv
  let L:(Fin 4→F)→ₗ[F]F:=(LinearMap.proj k.2).comp (coordinateResponseLin v)
  refine ⟨k.2,L,?_,fun y=>rfl⟩
  intro hz
  have hh:=congrArg (fun f:(Fin 4→F)→ₗ[F]F=>f (Pi.single k.1 1)) hz
  apply hk
  simpa [L,coordinateResponseLin,Pi.single_apply,ite_mul] using hh

theorem hinv_one_response_terminal
    {r:Fin 7→Fin 3→F} {G:MatThree F} (C:HinvCoordinateChart r G)
    (b:Fin 2→Fin 4×Fin 2→F)
    (hGuard:RankOneResponseGuard C.M (chartResponseFrame C b))
    (hDet:∀y,(chartResponseFrame C b y).det=0)
    (v:Fin 4×Fin 2→F) (hv:v≠0)
    (t:J→F) (ht:Function.Injective t) (hn:7≤Fintype.card J)
    (L:J→Submodule F (Fin 4×Fin 2→F))
    (hL:∀j,L j=F∙v)
    (hzero:∀j,∀w∈L j,responseAtNormal C.N C.B
      (C.B.equivFun.symm (fun i=>eval ![1,t j] (C.k i))) w=0):False := by
  obtain ⟨i,l,hl,hEval⟩:=coordinateResponse_nonzero_functional v hv
  have hroot(j:J):l (fun k=>eval ![1,t j] (C.k k))=0:=by
    rw [hEval,coordinate_response_eval C]
    have hh:=hzero j v (by rw [hL];exact Submodule.mem_span_singleton_self _)
    exact congrFun hh i
  exact hinv_linear_response_terminal C.M _ C.hM C.k C.hHom C.hBase C.hK hGuard
    l hl (fun y _=>hDet y) t ht hn hroot

theorem hinv_common_row_response_terminal
    {r:Fin 7→Fin 3→F} {G:MatThree F} (C:HinvCoordinateChart r G)
    (b:Fin 2→Fin 4×Fin 2→F)
    (hGuard:RankOneResponseGuard C.M (chartResponseFrame C b))
    (l:(Fin 4→F)→ₗ[F]F) (hl:l≠0)
    (P:Matrix (Fin 2) (Fin 2) F) (hP:P.det≠0)
    (hF:∀y,chartResponseFrame C b y=l y • P)
    (t:J→F) (ht:Function.Injective t) (hn:7≤Fintype.card J)
    (hroot:∀j,(chartResponseFrame C b (fun i=>eval ![1,t j] (C.k i))).det=0):False := by
  have hroot'(j:J):l (fun i=>eval ![1,t j] (C.k i))=0:=by
    have hh:=hroot j
    rw [hF,Matrix.det_smul,Fintype.card_fin] at hh
    by_contra hn
    exact pow_ne_zero _ hn ((mul_eq_zero.mp hh).resolve_right hP)
  have hDet(y:Fin 4→F)(hy:l y=0):(chartResponseFrame C b y).det=0:=by
    rw [hF,hy,zero_smul,Matrix.det_zero]
  exact hinv_linear_response_terminal C.M _ C.hM C.k C.hHom C.hBase C.hK hGuard
    l hl hDet t ht hn hroot'

set_option pp.fullNames true
#print axioms hinv_cost_at_most_two_terminal
#print axioms coordinateResponse_nonzero_functional
#print axioms hinv_one_response_terminal
#print axioms hinv_common_row_response_terminal
end M3Integration
