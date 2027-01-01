import HinvAbstractGeometryTerminal
import HinvSexticResponseRelations

/-! Complete response-count to sextic geometry bridge. Once each
active direction contributes one determinant root, and a
two-dimensional response group contributes a double root, the
strict effective count fourteen rules out invertible Hankel.
The separate linear-relation alternative includes the common-row
exception and the one-dimensional response space. -/
noncomputable section
namespace M3Integration
open Classical MvPolynomial
open scoped Matrix BigOperators
variable {F J:Type*} [Field F] [IsAlgClosed F] [Fintype J] [DecidableEq J]

def SexticKernelParam (M:(Fin 4→F)→ₗ[F]MatThree F)
    (k:Fin 4→MvPolynomial (Fin 2) F):Prop :=
  ∀ x:Fin 2→F,x≠0→
    let T:=M (fun j=>eval x (k j))
    T≠0∧T.mulVec (fun i=>eval x (binaryVeronese i))=0

def RankOneResponseGuard (M:(Fin 4→F)→ₗ[F]MatThree F)
    (R:(Fin 4→F)→ₗ[F]Matrix (Fin 2) (Fin 2) F):Prop :=
  ∀ y:Fin 4→F,(M y)≠0→(M y).adjugate=0→(R y).det≠0

theorem sextic_kernel_data_from_response (M:(Fin 4→F)→ₗ[F]MatThree F)
    (R:(Fin 4→F)→ₗ[F]Matrix (Fin 2) (Fin 2) F)
    (k:Fin 4→MvPolynomial (Fin 2) F)
    (hK:SexticKernelParam M k) (hGuard:RankOneResponseGuard M R)
    (hzero:∀x:Fin 2→F,(R (fun j=>eval x (k j))).det=0):
    SexticKernelData M k := by
  intro x hx
  let y:Fin 4→F:=fun j=>eval x (k j)
  let w:Fin 3→F:=fun j=>eval x (binaryVeronese j)
  have hw:w≠0:=by
    obtain ⟨i,hi⟩:=binaryVeronese_basepointFree x hx
    intro hz
    exact hi (congrFun hz i)
  have hK':M y≠0∧(M y).mulVec w=0:=hK x hx
  refine ⟨?_,?_,hK'.2⟩
  · intro hz
    exact hGuard y hK'.1 hz (hzero x)
  · exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨w,hw,hK'.2⟩

theorem response_det_curve_root_count
    (R:(Fin 4→F)→ₗ[F]Matrix (Fin 2) (Fin 2) F)
    (k:Fin 4→MvPolynomial (Fin 2) F) (hk:∀i,(k i).IsHomogeneous 6)
    (t:J→F) (ht:Function.Injective t) (m:J→Nat)
    (hm:∀j,m j=1∨m j=2) (hcount:13≤∑j,m j)
    (hroot:∀j,(R (fun i=>eval ![1,t j] (k i))).det=0)
    (hdouble:∀j,m j=2→R (fun i=>eval ![1,t j] (k i))=0):
    ∀ x:Fin 2→F,(R (fun j=>eval x (k j))).det=0 := by
  let S:Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) F):=
    (linearMatrixPolynomial R).map (aeval k)
  have hS(i j:Fin 2):(S i j).IsHomogeneous 6:=
    homogeneous_substitution_uniform _ k 1 6 (linearMatrixPolynomial_homogeneous R i j) hk
  have he(x:Fin 2→F):S.map (eval x)=R (fun j=>eval x (k j)):=by
    rw [←linearMatrixPolynomial_eval R (fun j=>eval x (k j))]
    ext i j
    exact eval_comp_substitution k x _
  have hr(j:J):eval ![1,t j] (S 0 0*S 1 1-S 0 1*S 1 0)=0:=by
    rw [←Matrix.det_fin_two, RingHom.map_det]
    change (S.map (eval ![1,t j])).det=0
    rw [he]
    exact hroot j
  have hd(j:J)(hj:m j=2):eval ![1,t j] (S 0 0)=0∧eval ![1,t j] (S 0 1)=0∧
      eval ![1,t j] (S 1 0)=0∧eval ![1,t j] (S 1 1)=0:=by
    have hh:=he ![1,t j]
    rw [hdouble j hj] at hh
    exact ⟨congrFun (congrFun hh 0) 0,congrFun (congrFun hh 0) 1,
      congrFun (congrFun hh 1) 0,congrFun (congrFun hh 1) 1⟩
  have hDet:S.det=0:=by
    rw [Matrix.det_fin_two]
    exact sextic_response_det_pullback_zero (S 0 0) (S 0 1) (S 1 0) (S 1 1)
      (hS 0 0) (hS 0 1) (hS 1 0) (hS 1 1) t ht m hm hcount hr hd
  intro x
  rw [←he]
  change ((eval x).mapMatrix S).det=0
  rw [←RingHom.map_det,hDet,map_zero]

theorem response_linear_curve_root_count (L:(Fin 4→F)→ₗ[F]F)
    (k:Fin 4→MvPolynomial (Fin 2) F) (hk:∀i,(k i).IsHomogeneous 6)
    (t:J→F) (ht:Function.Injective t) (hn:7≤Fintype.card J)
    (hroot:∀j,L (fun i=>eval ![1,t j] (k i))=0):
    ∀x:Fin 2→F,L (fun j=>eval x (k j))=0 := by
  let p:=linearScalarPolynomial L k
  have hp:p.IsHomogeneous 6:=by
    change p∈homogeneousSubmodule (Fin 2) F 6
    apply Submodule.sum_mem
    intro i hi
    exact (hk i).C_mul _
  have hP:p=0:=sextic_linear_pullback_zero p hp t ht hn (fun j=>by
    rw [linearScalarPolynomial_eval]
    exact hroot j)
  intro x
  rw [←linearScalarPolynomial_eval]
  change eval x p=0
  rw [hP,map_zero]

theorem hinv_weighted_response_terminal
    (M:(Fin 4→F)→ₗ[F]MatThree F) (R:(Fin 4→F)→ₗ[F]Matrix (Fin 2) (Fin 2) F)
    (hM:Function.Injective M)
    (k:Fin 4→MvPolynomial (Fin 2) F) (hk:∀i,(k i).IsHomogeneous 6)
    (hb:BinaryBasepointFree k) (hK:SexticKernelParam M k) (hU:SexticUniqueKernelData M k)
    (hGuard:RankOneResponseGuard M R) (hQ:∃y:Fin 4→F,(R y).det≠0)
    (t:J→F) (ht:Function.Injective t) (m:J→Nat)
    (hm:∀j,m j=1∨m j=2) (hcount:13≤∑j,m j)
    (hroot:∀j,(R (fun i=>eval ![1,t j] (k i))).det=0)
    (hdouble:∀j,m j=2→R (fun i=>eval ![1,t j] (k i))=0):False := by
  have hzero:=response_det_curve_root_count R k hk t ht m hm hcount hroot hdouble
  have hK':=sextic_kernel_data_from_response M R k hK hGuard hzero
  apply hinv_quadric_geometry_impossible M R k hk hb hK' hU hQ hzero
  intro y hy hr hd hz
  have hMy:M y≠0:=fun he=>hy (hM (he.trans (map_zero M).symm))
  exact hGuard y hMy hz hr

theorem hinv_linear_response_terminal
    (M:(Fin 4→F)→ₗ[F]MatThree F) (R:(Fin 4→F)→ₗ[F]Matrix (Fin 2) (Fin 2) F)
    (hM:Function.Injective M)
    (k:Fin 4→MvPolynomial (Fin 2) F) (hk:∀i,(k i).IsHomogeneous 6)
    (hb:BinaryBasepointFree k) (hK:SexticKernelParam M k)
    (hGuard:RankOneResponseGuard M R)
    (L:(Fin 4→F)→ₗ[F]F) (hL:L≠0) (hDet:∀y,L y=0→(R y).det=0)
    (t:J→F) (ht:Function.Injective t) (hn:7≤Fintype.card J)
    (hroot:∀j,L (fun i=>eval ![1,t j] (k i))=0):False := by
  have hzero:=response_linear_curve_root_count L k hk t ht hn hroot
  have hK':=sextic_kernel_data_from_response M R k hK hGuard (fun x=>hDet _ (hzero x))
  apply hinv_linear_relation_impossible M k hk hb hK' L hL hzero
  intro y hy hl hd hz
  have hMy:M y≠0:=fun he=>hy (hM (he.trans (map_zero M).symm))
  exact hGuard y hMy hz (hDet y hl)

set_option pp.fullNames true
#print axioms sextic_kernel_data_from_response
#print axioms response_det_curve_root_count
#print axioms response_linear_curve_root_count
#print axioms hinv_weighted_response_terminal
#print axioms hinv_linear_response_terminal
end M3Integration
