import GenericPairProjection
import TraceAnnihilator
/-! Conciseness makes the full literal V-bank span all of Mat3. The
pair-projection open implies no projected literal V can vanish. -/
namespace M3Foundation
open M3Conductor
variable {K I : Type*} [Field K] [Infinite K] [Fintype I]

theorem MatrixTape.BrentExact.literalV_span_top
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h : T.BrentExact) :
    Submodule.span K (Set.range T.V)=⊤ := by
  let L:=Submodule.span K (Set.range T.V)
  have he : traceAnnihilator L=⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro B hB
    apply h.betaLin_injective
    rw [map_zero]
    funext i
    have hh := (mem_traceAnnihilator_iff L B).mp hB (T.V i) (Submodule.subset_span ⟨i,rfl⟩)
    exact (tracePairLin_symm B (T.V i)).trans hh
  have hd := finrank_traceAnnihilator L
  change Module.finrank K L + Module.finrank K (traceAnnihilator L) = _ at hd
  rw [he,finrank_bot,add_zero] at hd
  simp only [Fintype.card_fin] at hd
  apply Submodule.eq_top_of_finrank_eq
  simpa [Module.finrank_matrix] using hd

theorem MatrixTape.BrentExact.literalV_pair_exists
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h : T.BrentExact)
    (i:I) (hi:T.V i≠0) :
    ∃ j:I,LinearIndependent K (![T.V i,T.V j]:Fin 2→Matrix (Fin 3) (Fin 3) K) := by
  classical
  by_contra! hbad
  have hle : Submodule.span K (Set.range T.V)≤K∙T.V i := by
    apply Submodule.span_le.mpr
    rintro X ⟨j,rfl⟩
    by_contra hn
    apply hbad j
    apply (LinearIndependent.pair_iff' hi).mpr
    intro c he
    exact hn (Submodule.mem_span_singleton.mpr ⟨c,he⟩)
  rw [h.literalV_span_top] at hle
  have hd := Submodule.finrank_mono hle
  simp only [finrank_top,Module.finrank_matrix,Fintype.card_fin,Module.finrank_self,finrank_span_singleton hi] at hd
  omega

theorem MatrixTape.BrentExact.generic_projected_V_nonzero
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h : T.BrentExact)
    (eta : Fin 3→K) (hgen:MatrixPairProjectionGeneric T.V eta) (i:I) (hi:T.V i≠0) :
    ∃ B:Matrix (Fin 3) (Fin 3) K,B.mulVec eta=0∧T.beta B i≠0 := by
  by_contra! hbad
  obtain ⟨j,hj⟩ := h.literalV_pair_exists i hi
  have hz : columnWedge eta (T.V i)=0 := by
    have he := T.beta_restriction_proportional_wedge eta i j 0 (fun B hB=>by simpa using hbad B hB)
    simpa using he
  exact ((hgen i j hj).ne_zero (0:Fin 2)) hz

#print axioms MatrixTape.BrentExact.literalV_span_top
#print axioms MatrixTape.BrentExact.generic_projected_V_nonzero
end M3Foundation
