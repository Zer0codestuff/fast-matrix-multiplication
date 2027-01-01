import H5PhysicalResponseFrame
import NonzeroProjectedGroupBank

/-! Seven native projected moments for the complete H5 group
bank. At least one group bank is nonzero by the exact quartic
killing the low directions; no extremal decomposition is needed. -/
noncomputable section
namespace M3Integration
open Classical Module M3Foundation M3Native M3Conductor M3Atoms
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

def h5ProjectedGroupBank {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {P:FixedGenericProfile T} {hd:P.d=3} (S:RationalMovingZeroStation T P hd)
    (probe:Fin 2→Fin 3→SourceField K) (j:Fin S.S.n):
    Matrix (Fin 2) (Fin 3) (SourceField K):=
  ∑i∈Finset.univ.filter (fun i=>S.S.g i=j),
    (S.S.w i*S.sigma i) • projectedVBank probe ((symbolicTape T).V i)

theorem h5_projected_group_seven_moments
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    {P:FixedGenericProfile T} {hd:P.d=3} (S:RationalMovingZeroStation T P hd)
    (probe:Fin 2→Fin 3→SourceField K)
    (he:∀j,dotProduct (probe j) (symbolicSource K)=0):
    ∀k:Fin 7,∑j:Fin S.S.n,(S.S.t j)^k.val • h5ProjectedGroupBank S probe j=0 := by
  let F:=SourceField K
  let pi:=probeLin probe
  have hpi:pi (symbolicSource K)=0:=funext he
  intro k
  ext p q
  have hh:=field_quartic_native_seven_moments (symbolicTape T) (symbolicTape_exact h)
    (symbolicSource K) pi hpi S.S.A S.S.g S.S.w S.sigma S.S.t S.hEval S.S.C S.S.hC (Pi.single q 1) k
  have hp:=congrFun hh p
  simp only [Matrix.mulVec_single_one,fieldQuarticMomentBank,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hp
  change _=0
  simpa [h5ProjectedGroupBank,projectedVBank,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,pi,probeLin,Matrix.mulVec,dotProduct,Matrix.mul_apply,Matrix.transpose_apply,Matrix.col] using hp

theorem h5_projected_group_nonzero
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    {P:FixedGenericProfile T} {hd:P.d=3} (S:RationalMovingZeroStation T P hd)
    (probe:Fin 2→Fin 3→SourceField K) (hp:LinearIndependent (SourceField K) probe):
    ∃j,h5ProjectedGroupBank S probe j≠0 := by
  by_contra! hz
  let f:=probe 0
  have hf:f≠0:=hp.ne_zero 0
  obtain ⟨q,hq⟩:=M3Pointcap.exists_nonzero_coord hf
  let theta:Fin 3→SourceField K:=Pi.single q 1
  have hft:dotProduct f theta≠0:=by rwa [dotProduct_single_one]
  apply field_high_groups_cannot_all_vanish (symbolicTape T) (symbolicTape_exact h) f theta hft
    S.S.g S.S.w S.sigma S.S.t S.S.C S.S.hC S.S.hCI S.low S.hlow S.highSpec
  intro j s
  have hh:=congrFun (congrFun (hz j) 0) s
  simpa [h5ProjectedGroupBank,projectedVBank,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.mulVec,dotProduct,Matrix.transpose_apply,f,mul_comm] using hh

set_option pp.fullNames true
#print axioms h5_projected_group_seven_moments
#print axioms h5_projected_group_nonzero
end M3Integration
