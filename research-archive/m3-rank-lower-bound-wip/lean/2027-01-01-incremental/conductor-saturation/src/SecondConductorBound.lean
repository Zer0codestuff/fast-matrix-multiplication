import RectangularCodes
open scoped BigOperators
namespace M3Foundation
open M3Conductor
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]
theorem MatrixTape.BrentExact.secondConductor_bound [Nonempty P] [Nonempty S]
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (eta : Q → K)
    (heta : eta ≠ 0) (hP : Fintype.card P = 3)
    (hQ : Fintype.card Q = 3) (hS : Fintype.card S = 3)
    (h1 : 1 ∈ T.maskSpace eta)
    (hnz : ∀ u : P → K, u ≠ 0 → ∀ B : Matrix S Q K,
      (∀ i, T.maskLin eta u i * T.beta B i = 0) → B = 0) :
    Module.finrank K (conductor (T.zeroBetaCode eta) (T.maskSpace eta)) ≤ 4 := by
  have hB := h.finrank_zeroBetaCode eta heta
  rw [hQ,hS] at hB
  let M := T.maskSpace eta
  let Z := conductor (T.zeroBetaCode eta) M
  have hm := h.finrank_maskSpace eta heta
  change Module.finrank K M = _ at hm
  have hM : M ≠ ⊥ := by
    intro he
    rw [he,finrank_bot] at hm
    omega
  by_cases hZ : Z = ⊥
  · change Module.finrank K Z ≤ 4
    rw [hZ,finrank_bot]
    omega
  · have hzero : ∀ a ∈ M, ∀ b ∈ Z, a ≠ 0 → b ≠ 0 → a*b ≠ 0 := by
      intro a ha b hb ha0 hb0 he
      obtain ⟨u,rfl⟩ := ha
      obtain ⟨B,hB',rfl⟩ := Submodule.mem_map.mp (conductor_le_of_one h1 hb)
      have hu : u ≠ 0 := by
        intro hu
        apply ha0
        rw [hu,map_zero]
      have hz := hnz u hu B (fun i => congrFun he i)
      apply hb0
      rw [hz,map_zero]
    have hhopf := productSpan_finrank_hopf M Z hM hZ hzero
    have hle := Submodule.finrank_mono (productSpan_conductor_le M (T.zeroBetaCode eta))
    change Module.finrank K (productSpan M Z) ≤ _ at hle
    change Module.finrank K Z ≤ 4
    omega

#print axioms MatrixTape.BrentExact.secondConductor_bound
end M3Foundation
