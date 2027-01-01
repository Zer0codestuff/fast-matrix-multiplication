import T4ConicTape
import GenericSecondBudget
/-! Simultaneous generic normalization for t≤3, assuming the upstream
smooth no-conic polynomial-open theorem. Nonzero U rescaling preserves
that conic exclusion; V-pair projection genericity is unchanged. -/
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3SharpPlane Module
variable {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem no_conic_rescaleU (T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (eta:Fin 3→K) (c:I→K) (hc:∀ i,c i≠0)
    (hno:∀ A:(Fin 3→K)≃ₗ[K](Fin 3→K),∃ i,conicEquation (A.symm ((T.U i).mulVec eta))≠0) :
    ∀ A:(Fin 3→K)≃ₗ[K](Fin 3→K),∃ i,conicEquation (A.symm (((T.rescaleU c).U i).mulVec eta))≠0 := by
  intro A
  obtain ⟨i,hi⟩ := hno A
  refine ⟨i,?_⟩
  change conicEquation (A.symm (((c i)⁻¹•T.U i).mulVec eta))≠0
  rw [Matrix.smul_mulVec,map_smul,conicEquation_smul]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (hc i))) hi

theorem MatrixTape.BrentExact.exists_normalized_t_le_three_of_open_no_conic
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h : T.BrentExact) (hI:Fintype.card I=21)
    (p : MvPolynomial (Fin 3) K) (hp:p≠0)
    (hno:∀ eta,MvPolynomial.eval eta p≠0→∀ A:(Fin 3→K)≃ₗ[K](Fin 3→K),
      ∃ i,conicEquation (A.symm ((T.U i).mulVec eta))≠0) :
    ∃ eta : Fin 3→K,∃ c:I→K,∃ hT:(T.rescaleU c).BrentExact,eta≠0∧MvPolynomial.eval eta p≠0∧(∀ i,c i≠0)∧
      1∈(T.rescaleU c).maskSpace eta∧
      (∀ u:Fin 3→K,u≠0→∀ B:Matrix (Fin 3) (Fin 3) K,
        (∀ i,(T.rescaleU c).maskLin eta u i*(T.rescaleU c).beta B i=0)→B=0)∧
      MMRank.MatrixDirectionGeneric (T.rescaleU c).U eta∧
      MatrixPairProjectionGeneric (T.rescaleU c).V eta∧
      (∀ G:Finset I,Module.finrank K (evalOn (activeU (T.rescaleU c) G) eta).range≤2→
        ∀ x:Fin 3→K,Module.finrank K (evalOn (activeU (T.rescaleU c) G) x).range≤2)∧
      Module.finrank K (hT.secondResponseSpace eta)≤5∧
      Module.finrank K ((T.rescaleU c).conductorE eta)≤5∧
      Module.finrank K ((T.rescaleU c).secondZ eta)≤3 := by
  classical
  obtain ⟨q,hq,hPair⟩ := matrixPairProjection_open T.V
  obtain ⟨r,hr,hEval⟩ := T.evalPlane_open
  obtain ⟨eta,c,heta,hpqr,hc,hT,h1,hnz,hdir,he⟩ := h.exists_normalized_generic_e_le_five hI (p*q*r) (mul_ne_zero (mul_ne_zero hp hq) hr)
  simp only [map_mul] at hpqr
  have hpq := (mul_ne_zero_iff.mp hpqr).1
  have hr' := (mul_ne_zero_iff.mp hpqr).2
  have hp' := (mul_ne_zero_iff.mp hpq).1
  have hq' := (mul_ne_zero_iff.mp hpq).2
  have hgen : MatrixPairProjectionGeneric (T.rescaleU c).V eta := hPair eta hq'
  have hV (i:I) : (T.rescaleU c).V i≠0 := by
    have hmin := hT.isMinimal_of_card_eq21 hI
    intro hz
    apply hmin.no_zero_product i
    intro p q q' s s' p'
    simp [hz]
  have ht := second_conductor_not_four_of_no_conic hT eta heta hgen hV h1 hnz (no_conic_rescaleU T eta c hc (hno eta hp'))
  have hgood (G:Finset I) (hG:Module.finrank K (evalOn (activeU (T.rescaleU c) G) eta).range≤2)
      (x:Fin 3→K) : Module.finrank K (evalOn (activeU (T.rescaleU c) G) x).range≤2 := by
    rw [T.activeU_rescaleU c hc G] at hG ⊢
    exact hEval eta hr' G hG x
  have hl := hT.secondResponse_rank_le_five hI eta heta hgood
  exact ⟨eta,c,hT,heta,hp',hc,h1,hnz,hdir,hgen,hgood,hl,he,ht⟩

#print axioms no_conic_rescaleU
#print axioms MatrixTape.BrentExact.exists_normalized_t_le_three_of_open_no_conic
end M3Integration
