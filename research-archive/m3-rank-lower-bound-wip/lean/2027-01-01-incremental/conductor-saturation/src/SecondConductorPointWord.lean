import IvanovConductorBridge
/-! A nonzero first conductor in the t≥3 branch is a single point word;
the already verified prior point-word capacity eliminates t=4 there. -/
open scoped BigOperators
namespace M3Foundation
open M3Conductor
variable {K P Q S I : Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]
variable [Nonempty P] [Nonempty Q] [Nonempty S]

theorem MatrixTape.BrentExact.secondConductor_ge_three_first_le_one
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (hP : Fintype.card P = 3) (hQ : Fintype.card Q = 3) (hS : Fintype.card S = 3)
    (eta : Q → K) (heta : eta ≠ 0)
    (h1 : 1 ∈ T.maskSpace eta)
    (hnz : ∀ u : P → K, u ≠ 0 → ∀ B : Matrix S Q K,
      (∀ i, T.maskLin eta u i * T.beta B i = 0) → B = 0)
    (ht : 3 ≤ Module.finrank K (conductor (T.zeroBetaCode eta) (T.maskSpace eta))) :
    Module.finrank K (T.conductorD eta) ≤ 1 := by
  have hle := Submodule.finrank_mono (conductor_le_productSpan_of_one (N := T.testCode) h1)
  exact hle.trans (h.secondConductor_ge_three_physical_le_one hP hQ hS eta heta h1 hnz ht)

theorem MatrixTape.BrentExact.secondConductor_ge_four_first_zero
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (hP : Fintype.card P = 3) (hQ : Fintype.card Q = 3) (hS : Fintype.card S = 3)
    (eta : Q → K) (heta : eta ≠ 0)
    (h1 : 1 ∈ T.maskSpace eta)
    (hnz : ∀ u : P → K, u ≠ 0 → ∀ B : Matrix S Q K,
      (∀ i, T.maskLin eta u i * T.beta B i = 0) → B = 0)
    (ht : 4 ≤ Module.finrank K (conductor (T.zeroBetaCode eta) (T.maskSpace eta))) :
    T.conductorD eta = ⊥ := by
  classical
  by_contra hd
  have he := h.secondConductor_ge_three_physical_le_one hP hQ hS eta heta h1 hnz (by omega)
  obtain ⟨w,hw,hw0⟩ := (Submodule.ne_bot_iff _).mp hd
  have hwe : w ∈ T.conductorE eta := conductor_le_productSpan_of_one (N := T.testCode) h1 hw
  have hpos : 0 < Module.finrank K (T.conductorE eta) := by
    by_contra! he0
    have hz : T.conductorE eta = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    exact hw0 (by simpa [hz] using hwe)
  have he1 : Module.finrank K (T.conductorE eta) = 1 := by omega
  have hspan := eq_span_singleton_of_mem_of_finrank_eq_one he1 hwe hw0
  have hpw : MMRank.IsPointWord (T.maskSpace eta) w := by
    refine ⟨hw0,fun m hm => ?_⟩
    have hz : m*w ∈ T.conductorE eta := mul_mem_productSpan hm hw
    rw [hspan,Submodule.mem_span_singleton] at hz
    obtain ⟨c,hc⟩ := hz
    exact ⟨c,hc.symm⟩
  let alg := T.toIvanov h
  let F := MMRank.coordinateHyperplane eta
  have hm : alg.toCoefficients.alphaOn F = T.maskSpace eta := T.ivanov_maskSpace h eta heta
  have hb : alg.toCoefficients.betaInto F = T.zeroBetaCode eta := T.ivanov_zeroBetaCode h eta
  have hn : alg.toCoefficients.gamma.range = T.testCode := by
    change (T.toIvanov h).toCoefficients.gamma.range = T.gammaLin.range
    rw [T.ivanov_gammaLin h]
  have hF : Module.finrank K F = 2 := by
    have hf := MMRank.finrank_coordinateHyperplane_add_one eta heta
    rw [hQ] at hf
    change Module.finrank K (MMRank.coordinateHyperplane eta) = 2
    omega
  have hzero : ∀ a∈T.maskSpace eta, ∀ b∈T.zeroBetaCode eta,
      a*b=0 → a=0 ∨ b=0 := by
    intro a ha b hb hab
    obtain ⟨u,rfl⟩ := ha
    obtain ⟨B,hB,rfl⟩ := Submodule.mem_map.mp hb
    by_cases hu : u = 0
    · left
      rw [hu,map_zero]
    · right
      have hB0 := hnz u hu B (fun i => congrFun hab i)
      rw [hB0,map_zero]
  have hwm : w ∈ MMRank.conductor alg.toCoefficients.gamma.range (alg.toCoefficients.alphaOn F) := by
    rw [hn,hm,← conductor_eq_ivanov]
    exact hw
  have hh := alg.secondConductor_finrank_le_three_of_point_word_direct F hS hF
    (by rw [hP,hQ,hF]) (by rw [hm]; exact h1)
    (by rw [hm,hb]; exact hzero) ⟨w,hwm⟩ (by
      change MMRank.IsPointWord (alg.toCoefficients.alphaOn F) w
      rw [hm]
      exact hpw)
  rw [hm,hb,← conductor_eq_ivanov] at hh
  omega

#print axioms MatrixTape.BrentExact.secondConductor_ge_three_first_le_one
#print axioms MatrixTape.BrentExact.secondConductor_ge_four_first_zero
end M3Foundation
