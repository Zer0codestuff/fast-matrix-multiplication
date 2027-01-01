import H5InfinityRank
import ActualAtoms
import HinvAdjugateKernelCross
import Mathlib.LinearAlgebra.Matrix.Rank

/-! A rank-two scalar response with first column zero has kernel
exactly the first axis. At any rank≥2 evaluation whose first
column is nonzero, its product with the adjugate cannot vanish. -/
noncomputable section
namespace M3Integration
open Classical Module M3Atoms
open scoped Matrix BigOperators
variable {F:Type*} [Field F]

theorem h5_response_adjugate_nonzero
    (P:Matrix (Fin 2) (Fin 3) F) (E:MatThree F)
    (hP:P.rank=2) (hP0:P.col 0=0) (hE:2≤E.rank) (hE0:E.col 0≠0):
    P*E.adjugate≠0 := by
  have hh:=P.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,hP,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
  have he0:(Pi.single (0:Fin 3) 1:(Fin 3→F))≠0:=by
    intro hz;have he:=congrFun hz 0;simp at he
  have heK:(Pi.single (0:Fin 3) 1:(Fin 3→F))∈P.mulVecLin.ker:=by
    apply LinearMap.mem_ker.mpr
    change P.mulVec (Pi.single 0 1)=0
    simpa [Matrix.mulVec_single_one] using hP0
  have hK:P.mulVecLin.ker=F∙(Pi.single (0:Fin 3) 1:(Fin 3→F)):=by
    symm
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr heK)
    rw [finrank_span_singleton he0]
    omega
  intro hz
  have hD:E.det=0:=by
    by_contra hDn
    have he:=congrArg (fun A:Matrix (Fin 2) (Fin 3) F=>A*E) hz
    rw [Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.zero_mul] at he
    have hp0:P=0:=(smul_eq_zero.mp he).resolve_left hDn
    rw [hp0,Matrix.rank_zero] at hP
    omega
  have hAdj:E.adjugate≠0:=by
    intro he
    by_cases hE':E=0
    · rw [hE',Matrix.rank_zero] at hE
      omega
    · obtain ⟨a,b,ha,hb,hEab⟩:=matrix_adjugate_zero_outer E hE' he
      have hR:E.mulVecLin.range=F∙a:=by rw [hEab];exact outer_range_eq_point a b hb
      rw [←Matrix.finrank_range_mulVecLin,hR,finrank_span_singleton ha] at hE
      omega
  obtain ⟨j,hj⟩:∃j,E.adjugate.col j≠0:=by
    by_contra! h
    apply hAdj
    ext p q
    exact congrFun (h q) p
  have hm:E.adjugate.col j∈P.mulVecLin.ker:=by
    apply LinearMap.mem_ker.mpr
    rw [Matrix.mulVecLin_apply,←Matrix.col_mul_eq_mulVec_col,hz]
    rfl
  rw [hK] at hm
  obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp hm
  have ha0:a≠0:=by intro he;apply hj;rw [←ha,he,zero_smul]
  have he:E.mulVec (E.adjugate.col j)=0:=by
    rw [←Matrix.col_mul_eq_mulVec_col,Matrix.mul_adjugate,hD,zero_smul]
    rfl
  rw [←ha,Matrix.mulVec_smul,Matrix.mulVec_single_one] at he
  exact hE0 ((smul_eq_zero.mp he).resolve_left ha0)

set_option pp.fullNames true
#print axioms h5_response_adjugate_nonzero
end M3Integration
