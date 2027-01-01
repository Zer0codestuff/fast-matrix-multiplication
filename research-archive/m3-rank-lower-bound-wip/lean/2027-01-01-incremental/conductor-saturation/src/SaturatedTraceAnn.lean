import TraceAnnihilator
import E6Annihilator
open scoped BigOperators
namespace M3Foundation
open M3Conductor
variable {K P S Q I : Type*} [Field K]
variable [Fintype P] [Fintype S] [Fintype Q] [Fintype I]

theorem MatrixTape.BrentExact.saturated_traceAnnihilator_rank [Nonempty Q]
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (eta : Q → K) (heta : eta ≠ 0) (s : Q → K) (hs : s ≠ 0)
    (horth : dotProduct s eta = 0)
    (hcard : Fintype.card I = Fintype.card P * Fintype.card S +
      (Fintype.card Q - 1) * Module.finrank K (T.conductorE eta))
    (hnz : ∀ u : P → K, u ≠ 0 → ∀ B : Matrix S Q K,
      (∀ i, T.maskLin eta u i * T.beta B i = 0) → B = 0)
    (X : Matrix S P K) (hX : X ≠ 0) (hm : X ∈ traceAnnihilator (T.physicalE eta)) :
    2 ≤ X.rank := by
  by_contra! hn
  obtain ⟨a,b,ha,hb,he⟩ := exists_nonzero_outer_of_rank_le_one X hX (by omega)
  have hann := (mem_traceAnnihilator_iff _ _).mp hm
  rw [he] at hann
  exact h.saturated_annihilator_no_outer eta heta s hs horth hcard hnz a ha b hb hann

/-- The dimension-six extremal conductor produces an actual 3-dimensional
rank-one-free matrix space, under the already established generic-mask
nonzero-product property. -/
theorem MatrixTape.BrentExact.e6_traceAnnihilator_rankonefree
    [Nonempty Q] {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (hP : Fintype.card P = 3) (hQ : Fintype.card Q = 3)
    (hS : Fintype.card S = 3) (hI : Fintype.card I = 21)
    (eta : Q → K) (heta : eta ≠ 0)
    (he : Module.finrank K (T.conductorE eta) = 6)
    (hnz : ∀ u : P → K, u ≠ 0 → ∀ B : Matrix S Q K,
      (∀ i, T.maskLin eta u i * T.beta B i = 0) → B = 0) :
    Module.finrank K (traceAnnihilator (T.physicalE eta)) = 3 ∧
      ∀ X ∈ traceAnnihilator (T.physicalE eta), X ≠ 0 → 2 ≤ X.rank := by
  have hdim := finrank_traceAnnihilator (T.physicalE eta)
  rw [h.finrank_physicalE eta, he,hP,hS] at hdim
  refine ⟨by omega, ?_⟩
  intro X hX hX0
  obtain ⟨s,hs,horth⟩ := exists_nonzero_orthogonal_vector eta heta (by omega)
  exact h.saturated_traceAnnihilator_rank eta heta s hs horth
    (by rw [hI,hP,hQ,hS,he]) hnz X hX0 hX

#print axioms MatrixTape.BrentExact.e6_traceAnnihilator_rankonefree
#print axioms MatrixTape.BrentExact.saturated_traceAnnihilator_rank
end M3Foundation
