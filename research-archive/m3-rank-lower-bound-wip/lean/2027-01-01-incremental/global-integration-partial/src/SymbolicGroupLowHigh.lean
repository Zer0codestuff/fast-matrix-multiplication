import SymbolicZeroStationNativeData
import PolynomialDirections
import SmoothConicNoLine

/-! Projectively equal evaluated rows at the rational generic source
force literal U proportionality unless both have one common physical
column. This is obtained by polynomial identity and the actual
pointwise linear dependence lemma, not by specialization guesses. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms MvPolynomial
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

def literalLowU (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (i:I):Prop:=
  ∃ p:Fin 3→K,p≠0∧T.U i∈pointBank p

theorem symbolic_eval_cross_to_all_sources
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (i j:I)
    (h:∀ p q:Fin 3,((symbolicTape T).U i).mulVec (symbolicSource K) p *
        ((symbolicTape T).U j).mulVec (symbolicSource K) q=
      ((symbolicTape T).U i).mulVec (symbolicSource K) q *
        ((symbolicTape T).U j).mulVec (symbolicSource K) p) :
    ∀ x:Fin 3→K,crossProp ((T.U i).mulVecLin x) ((T.U j).mulVecLin x) := by
  intro x p q
  let R:=MvPolynomial (Fin 3) K
  let F:=SourceField K
  have hp:physicalMaskPolynomial T i p*physicalMaskPolynomial T j q=
      physicalMaskPolynomial T i q*physicalMaskPolynomial T j p := by
    apply IsFractionRing.injective R F
    change algebraMap (MvPolynomial (Fin 3) K) (SourceField K) (_*_)=
      algebraMap (MvPolynomial (Fin 3) K) (SourceField K) (_*_)
    rw [map_mul,map_mul,physicalMaskPolynomial_symbolic,physicalMaskPolynomial_symbolic,
      physicalMaskPolynomial_symbolic,physicalMaskPolynomial_symbolic]
    simp only [physicalMaskPolynomial_eval]
    exact h p q
  have hh:=congrArg (eval x) hp
  simp only [map_mul,physicalMaskPolynomial_eval] at hh
  exact hh

theorem symbolic_group_high_proportional
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (i j:I)
    (hhigh:¬literalLowU T i)
    (h:∀ p q:Fin 3,((symbolicTape T).U i).mulVec (symbolicSource K) p *
        ((symbolicTape T).U j).mulVec (symbolicSource K) q=
      ((symbolicTape T).U i).mulVec (symbolicSource K) q *
        ((symbolicTape T).U j).mulVec (symbolicSource K) p) :
    ∃ c:K,T.U j=c • T.U i := by
  have hU:T.U i≠0:=by
    intro hz
    apply hhigh
    refine ⟨Pi.single (0:Fin 3) (1:K),?_,?_⟩
    · intro he;have hh:=congrFun he 0;simp at hh
    · rw [hz];exact Submodule.zero_mem _
  have hLin:(T.U i).mulVecLin≠0:=by
    intro hz
    apply hU
    apply Matrix.mulVecLin_injective
    simpa using hz
  have hloc:=symbolic_eval_cross_to_all_sources T i j h
  rcases pointwise_dependent_maps (T.U i).mulVecLin (T.U j).mulVecLin hLin hloc with ⟨c,hc⟩|⟨v,hv,hline⟩
  · refine ⟨c,?_⟩
    apply Matrix.mulVecLin_injective
    apply LinearMap.ext
    intro x
    rw [hc]
    change c • (T.U i).mulVec x=(c • T.U i).mulVec x
    rw [Matrix.smul_mulVec]
  · exfalso
    apply hhigh
    refine ⟨v,hv,?_⟩
    intro q
    have hh := (hline (Pi.single q 1)).1
    rwa [Matrix.mulVecLin_apply,Matrix.mulVec_single_one] at hh

theorem symbolic_group_low_high_scaled {n:Nat}
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (A:(Fin 3→SourceField K)≃ₗ[SourceField K](Fin 3→SourceField K))
    (g:I→Fin n) (w sigma:I→SourceField K) (t:Fin n→SourceField K)
    (hsigma:∀ i,w i≠0→sigma i≠0)
    (hA:∀ i,w i≠0→((symbolicTape T).U i).mulVec (symbolicSource K)=sigma i • A (affineQuad (t (g i)))) :
    ∀ j:Fin n,
      (∀ i,g i=j→w i≠0→literalLowU T i) ∨
      ∃ U:MatThree (SourceField K),∀ i,g i=j→w i≠0→(symbolicTape T).U i=sigma i • U := by
  intro j
  by_cases hh:∀ i,g i=j→w i≠0→literalLowU T i
  · exact Or.inl hh
  · right
    push_neg at hh
    obtain ⟨i0,hg0,hw0,hhigh⟩:=hh
    let U:MatThree (SourceField K):=(sigma i0)⁻¹ • (symbolicTape T).U i0
    refine ⟨U,?_⟩
    intro i hgi hwi
    have hcross(p q:Fin 3):((symbolicTape T).U i0).mulVec (symbolicSource K) p*
        ((symbolicTape T).U i).mulVec (symbolicSource K) q=
        ((symbolicTape T).U i0).mulVec (symbolicSource K) q*
        ((symbolicTape T).U i).mulVec (symbolicSource K) p:=by
      rw [hA i0 hw0,hA i hwi,hg0,hgi]
      simp only [Pi.smul_apply,smul_eq_mul]
      ring
    obtain ⟨c,hc⟩:=symbolic_group_high_proportional T i0 i hhigh hcross
    have hmap:(symbolicTape T).U i=sourceEmbedding K c • (symbolicTape T).U i0:=by
      change (T.U i).map (sourceEmbedding K)=_
      rw [hc]
      ext p q
      simp [symbolicTape,MatrixTape.map,Matrix.smul_apply,smul_eq_mul,map_mul]
    have hσ:sigma i=sourceEmbedding K c*sigma i0:=by
      have hh:=congrArg (fun M:MatThree (SourceField K)=>M.mulVec (symbolicSource K)) hmap
      rw [Matrix.smul_mulVec,hA i hwi,hA i0 hw0,hgi,hg0,smul_smul] at hh
      have hv:A (affineQuad (t j))≠0:=by
        intro hz
        have h0:=A.injective (hz.trans (map_zero A).symm)
        have hh0:=congrFun h0 0
        simp [affineQuad] at hh0
      have hz:(sigma i-sourceEmbedding K c*sigma i0) • A (affineQuad (t j))=0:=by
        rw [sub_smul,hh,sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hv)
    rw [hmap,hσ]
    change _=(sourceEmbedding K c*sigma i0) • ((sigma i0)⁻¹ • (symbolicTape T).U i0)
    rw [smul_smul,mul_assoc,mul_inv_cancel₀ (hsigma i0 hw0),mul_one]

set_option pp.fullNames true
#print axioms symbolic_eval_cross_to_all_sources
#print axioms symbolic_group_high_proportional
#print axioms symbolic_group_low_high_scaled
end M3Integration
