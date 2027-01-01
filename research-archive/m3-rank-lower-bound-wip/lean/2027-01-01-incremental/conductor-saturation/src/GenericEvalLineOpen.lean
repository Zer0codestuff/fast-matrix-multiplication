import EvalLineSubspace
import GenericPairProjection
/-! Simultaneous generic preservation of all evaluation-rank-one
conditions for a finite family of fixed matrix subspaces. -/
open scoped BigOperators Matrix
namespace M3Foundation
variable {K J : Type*} [Field K] [Infinite K] [Fintype J]

noncomputable def evalPairCrossPoly (A B:Matrix (Fin 3) (Fin 3) K) (p r:Fin 3) : MvPolynomial (Fin 3) K :=
  MMRank.matrixVectorPolynomial A p*MMRank.matrixVectorPolynomial B r-
  MMRank.matrixVectorPolynomial A r*MMRank.matrixVectorPolynomial B p

theorem evalPairCrossPoly_eval (A B:Matrix (Fin 3) (Fin 3) K) (p r:Fin 3) (x:Fin 3→K) :
    MvPolynomial.eval x (evalPairCrossPoly A B p r) =
      A.mulVec x p*B.mulVec x r-A.mulVec x r*B.mulVec x p := by
  simp [evalPairCrossPoly,MMRank.matrixVectorPolynomial_eval]

theorem evalLine_witness_cross (L:Submodule K (Matrix (Fin 3) (Fin 3) K))
    (x:Fin 3→K) (h:2≤Module.finrank K (evalOn L x).range) :
    ∃ A B:L,∃ p r:Fin 3,A.val.mulVec x p*B.val.mulVec x r-A.val.mulVec x r*B.val.mulVec x p≠0 := by
  let R:=(evalOn L x).range
  have hn:R≠⊥ := by intro hz; change 2≤Module.finrank K R at h; rw [hz,finrank_bot] at h;omega
  obtain ⟨a,ha,ha0⟩:=(Submodule.ne_bot_iff _).mp hn
  have hB : ∃ b∈R,b∉K∙a := by
    by_contra! hbad
    have hdim := Submodule.finrank_mono (show R≤K∙a from hbad)
    rw [finrank_span_singleton ha0] at hdim
    change 2≤Module.finrank K R at h
    omega
  obtain ⟨b,hb,hb0⟩:=hB
  obtain ⟨A,hA⟩:=ha
  obtain ⟨B,hB⟩:=hb
  refine ⟨A,B,?_⟩
  by_contra! hbad
  have hcross (p r:Fin 3):a p*b r=a r*b p := by
    rw [← hA,← hB]
    exact sub_eq_zero.mp (hbad p r)
  obtain ⟨c,hc⟩:=M3Pointcap.proportional_of_cross ha0 hcross
  exact hb0 (Submodule.mem_span_singleton.mpr ⟨c,(funext hc).symm⟩)

theorem finite_evalLine_open (L:J→Submodule K (Matrix (Fin 3) (Fin 3) K)) :
    ∃ g:MvPolynomial (Fin 3) K,g≠0 ∧ ∀ eta,MvPolynomial.eval eta g≠0→
      ∀ j,Module.finrank K (evalOn (L j) eta).range≤1→
        ∀ x:Fin 3→K,Module.finrank K (evalOn (L j) x).range≤1 := by
  classical
  let H := {j:J // ∃ x:Fin 3→K,2≤Module.finrank K (evalOn (L j) x).range}
  have he (j:H) : ∃ x:Fin 3→K,2≤Module.finrank K (evalOn (L j.val) x).range := j.property
  choose x hx using he
  have hW (j:H) : ∃ A B:L j.val,∃ p r:Fin 3,evalPairCrossPoly A.val B.val p r≠0 := by
    obtain ⟨A,B,p,r,hpr⟩:=evalLine_witness_cross (L j.val) (x j) (hx j)
    refine ⟨A,B,p,r,?_⟩
    intro hz
    have hh:=congrArg (MvPolynomial.eval (x j)) hz
    rw [evalPairCrossPoly_eval,map_zero] at hh
    exact hpr hh
  choose A B p r hp using hW
  let f:H→MvPolynomial (Fin 3) K:=fun j=>evalPairCrossPoly (A j).val (B j).val (p j) (r j)
  obtain ⟨g,hg,hgood⟩:=MMRank.polynomial_open_finset f hp
  refine ⟨g,hg,fun eta heta j hj y=>?_⟩
  by_contra! hy
  let j':H:=⟨j,⟨y,hy⟩⟩
  have hh:=hgood eta heta j'
  change MvPolynomial.eval eta (evalPairCrossPoly (A j').val (B j').val (p j') (r j'))≠0 at hh
  rw [evalPairCrossPoly_eval] at hh
  exact hh (sub_eq_zero.mpr (evalLine_pair_cross (L j) eta hj (A j') (B j') (p j') (r j')))

/-- A nonzero member of each nonzero family space can also be kept
nonzero at the generic evaluation. -/
theorem finite_evalZero_open (L:J→Submodule K (Matrix (Fin 3) (Fin 3) K)) :
    ∃ g:MvPolynomial (Fin 3) K,g≠0 ∧ ∀ eta,MvPolynomial.eval eta g≠0→
      ∀ j,Module.finrank K (evalOn (L j) eta).range=0→L j=⊥ := by
  classical
  let H := {j:J // L j≠⊥}
  have he (j:H) : ∃ A:L j.val,∃ p:Fin 3,MMRank.matrixVectorPolynomial A.val p≠0 := by
    obtain ⟨A,hA,hA0⟩:=(Submodule.ne_bot_iff _).mp j.property
    have hcoord:∃ p q:Fin 3,A p q≠0 := by
      by_contra! hz
      exact hA0 (Matrix.ext hz)
    obtain ⟨p,q,hpq⟩:=hcoord
    refine ⟨⟨A,hA⟩,p,?_⟩
    intro hz
    have hh:=congrArg (MvPolynomial.eval (Pi.single q (1:K))) hz
    rw [MMRank.matrixVectorPolynomial_eval,map_zero] at hh
    exact hpq (by simpa [Matrix.mulVec,dotProduct_single] using hh)
  choose A p h using he
  let f:H→MvPolynomial (Fin 3) K:=fun j=>MMRank.matrixVectorPolynomial (A j).val (p j)
  obtain ⟨g,hg,hgood⟩:=MMRank.polynomial_open_finset f h
  refine ⟨g,hg,fun eta heta j hj=>?_⟩
  by_contra hn
  let j':H:=⟨j,hn⟩
  have hh:=hgood eta heta j'
  change MvPolynomial.eval eta (MMRank.matrixVectorPolynomial (A j').val (p j'))≠0 at hh
  rw [MMRank.matrixVectorPolynomial_eval] at hh
  have hz : (evalOn (L j) eta).range=⊥ := Submodule.finrank_eq_zero.mp hj
  have hm : (A j').val.mulVec eta∈(evalOn (L j) eta).range:=⟨A j',rfl⟩
  rw [hz,Submodule.mem_bot] at hm
  exact hh (congrFun hm (p j'))

#print axioms finite_evalLine_open
#print axioms finite_evalZero_open
end M3Foundation
