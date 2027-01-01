import ConductorWordGeometry

/-! Zero-station predicate implies zero-free first conductor, using
the independently compiled word-local geometric reduction. -/
open scoped BigOperators Matrix
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms Module
variable {K P Q S I:Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [DecidableEq I]

theorem zero_station_conductor_nozero [Nonempty Q]
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (hp : Fintype.card P=3) (hq : Fintype.card Q=3)
    (eta : Q→K) (heta : eta≠0) (u0 : P→K)
    (hn : ∀ i,T.maskLin eta u0 i=1)
    (hpt : WordPointCap T eta) (hmeet : PlaneWordMeetsAtom T eta)
    (hnone : ∀ G : Finset I, ¬ CAtom T G) :
    ∀ m∈T.maskSpace eta, ∀ d∈T.conductorD eta,
      m≠0 → d≠0 → m*d≠0 := by
  classical
  have hfull : ∀ d∈T.conductorD eta, d≠0 → evalSpan T eta d=⊤ := by
    intro d hd hd0
    by_cases hdim1 : Module.finrank K (evalSpan T eta d)≤1
    · obtain ⟨C,hC,hA⟩ :=
        small_eval_word_actual_local h eta heta u0 hn hq hpt d hd hd0 hdim1
      exact (hnone _ hA).elim
    by_cases hdim2 : Module.finrank K (evalSpan T eta d)=2
    · obtain ⟨G,hA,j,hj,hjd⟩ := hmeet d hd hdim2
      exact (hnone _ hA).elim
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card,hp]
    have hle : Module.finrank K (evalSpan T eta d)≤Fintype.card P := by
      simpa using Submodule.finrank_le (evalSpan T eta d)
    omega
  intro m hm d hd hm0 hd0 hprod
  exact hm0 (full_evalSpan_nozero_product eta d (hfull d hd hd0) m hm hprod)

#print axioms zero_station_conductor_nozero
end M3Integration
