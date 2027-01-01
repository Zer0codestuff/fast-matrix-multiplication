import SecondConductorBound
/-! Equality in Hopf's product bound in the maximal t=4 case. -/
open scoped BigOperators
namespace M3Foundation
open M3Conductor
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

theorem MatrixTape.BrentExact.secondConductor_max_product [Nonempty P] [Nonempty S]
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (eta : Q → K)
    (heta : eta ≠ 0) (hP : Fintype.card P = 3)
    (hQ : Fintype.card Q = 3) (hS : Fintype.card S = 3)
    (h1 : 1 ∈ T.maskSpace eta)
    (hnz : ∀ u : P → K, u ≠ 0 → ∀ B : Matrix S Q K,
      (∀ i, T.maskLin eta u i * T.beta B i = 0) → B = 0)
    (ht : Module.finrank K (conductor (T.zeroBetaCode eta) (T.maskSpace eta)) = 4) :
    productSpan (T.maskSpace eta) (conductor (T.zeroBetaCode eta) (T.maskSpace eta)) =
      T.zeroBetaCode eta := by
  let M := T.maskSpace eta
  let Z := conductor (T.zeroBetaCode eta) M
  have hm := h.finrank_maskSpace eta heta
  change Module.finrank K M = _ at hm
  have hM : M ≠ ⊥ := by
    intro he
    rw [he,finrank_bot] at hm
    omega
  have hZ : Z ≠ ⊥ := by
    intro he
    change Module.finrank K Z = 4 at ht
    rw [he,finrank_bot] at ht
    omega
  have hzero : ∀ a ∈ M, ∀ b ∈ Z, a ≠ 0 → b ≠ 0 → a*b ≠ 0 := by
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
  have hB := h.finrank_zeroBetaCode eta heta
  rw [hQ,hS] at hB
  change Module.finrank K Z = 4 at ht
  apply Submodule.eq_of_le_of_finrank_le (productSpan_conductor_le M (T.zeroBetaCode eta))
  change Module.finrank K (T.zeroBetaCode eta) ≤ Module.finrank K (productSpan M Z)
  omega

#print axioms MatrixTape.BrentExact.secondConductor_max_product
end M3Foundation
