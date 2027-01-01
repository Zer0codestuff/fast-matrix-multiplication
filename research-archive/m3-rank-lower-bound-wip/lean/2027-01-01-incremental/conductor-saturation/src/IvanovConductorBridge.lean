import SecondConductorBound
import Floor21ExactTapeBridge
import MMRank.CriticalConductorDimensionsDirect
/-! Exact agreement of the D conductor codes with the already audited,
ported Ivanov conductor formalization. -/
open scoped BigOperators
namespace M3Foundation
open M3Conductor
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

theorem MatrixTape.ivanov_alphaLin (T : MatrixTape K P Q S I) (h : T.BrentExact) :
    (T.toIvanov h).toCoefficients.alpha = T.alphaLin := by
  apply LinearMap.ext
  intro A
  funext i
  exact (T.alpha_eq_ivanovTrace A i).symm

theorem MatrixTape.ivanov_betaLin (T : MatrixTape K P Q S I) (h : T.BrentExact) :
    (T.toIvanov h).toCoefficients.beta = T.betaLin := by
  apply LinearMap.ext
  intro B
  funext i
  exact (T.beta_eq_ivanovTrace B i).symm

theorem MatrixTape.ivanov_gammaLin (T : MatrixTape K P Q S I) (h : T.BrentExact) :
    (T.toIvanov h).toCoefficients.gamma = T.gammaLin := by
  apply LinearMap.ext
  intro C
  funext i
  change (∑ s, ∑ p, T.W i s p * C p s) = ∑ p, ∑ s, C p s * T.W i s p
  rw [Finset.sum_comm]
  simp [mul_comm]

theorem MatrixTape.ivanov_maskSpace (T : MatrixTape K P Q S I) (h : T.BrentExact)
    (eta : Q → K) (het : eta ≠ 0) :
    (T.toIvanov h).toCoefficients.alphaOn (MMRank.coordinateHyperplane eta) =
      T.maskSpace eta := by
  classical
  rw [MMRank.Coefficients.alphaOn, T.ivanov_alphaLin h]
  ext z
  constructor
  · intro hz
    obtain ⟨A,hA,he⟩ := Submodule.mem_map.mp hz
    obtain ⟨u,hu⟩ := MMRank.hyperplaneInput_surjective eta het ⟨A,hA⟩
    have hv : Matrix.vecMulVec eta u = A := congrArg Subtype.val hu
    exact ⟨u, by change T.alphaLin (Matrix.vecMulVec eta u) = z; rw [hv,he]⟩
  · rintro ⟨u,rfl⟩
    refine ⟨(MMRank.hyperplaneInput eta u).val, (MMRank.hyperplaneInput eta u).property, ?_⟩
    rfl

theorem zeroBeta_matricesInto (eta : Q → K) :
    MMRank.matricesInto (S := S) (MMRank.coordinateHyperplane eta) =
      (rightApply (S := S) eta).ker := by
  classical
  ext B
  constructor
  · rintro ⟨r,rfl⟩
    change (rightApply eta (MMRank.rowsInclusion _ r)) = 0
    funext s
    change dotProduct ((r s).val) eta = 0
    have hr := (r s).property
    change dotProduct eta ((r s).val) = 0 at hr
    simpa only [dotProduct_comm] using hr
  · intro hB
    refine ⟨fun s => ⟨B s, ?_⟩, rfl⟩
    change dotProduct eta (B s) = 0
    have hz := congrFun (LinearMap.mem_ker.mp hB) s
    change dotProduct (B s) eta = 0 at hz
    exact (dotProduct_comm eta (B s)).trans hz

theorem MatrixTape.ivanov_zeroBetaCode (T : MatrixTape K P Q S I) (h : T.BrentExact)
    (eta : Q → K) :
    (T.toIvanov h).toCoefficients.betaInto (MMRank.coordinateHyperplane eta) =
      T.zeroBetaCode eta := by
  rw [MMRank.Coefficients.betaInto, T.ivanov_betaLin h, zeroBeta_matricesInto]
  rfl

theorem conductor_eq_ivanov (M N : Submodule K (I → K)) :
    M3Conductor.conductor N M = MMRank.conductor N M := by
  ext x
  exact MMRank.mem_conductor.symm

theorem productSpan_eq_mul (M N : Submodule K (I → K)) :
    productSpan M N = M * N := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro z ⟨m,hm,n,hn,rfl⟩
    exact Submodule.mul_mem_mul hm hn
  · apply Submodule.mul_le.mpr
    intro m hm n hn
    exact mul_mem_productSpan hm hn

theorem MatrixTape.BrentExact.secondConductor_ge_three_physical_le_one
    [Nonempty P] [Nonempty Q] [Nonempty S] [IsAlgClosed K]
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (hP : Fintype.card P = 3) (hQ : Fintype.card Q = 3) (hS : Fintype.card S = 3)
    (eta : Q → K) (heta : eta ≠ 0)
    (h1 : 1 ∈ T.maskSpace eta)
    (hnz : ∀ u : P → K, u ≠ 0 → ∀ B : Matrix S Q K,
      (∀ i, T.maskLin eta u i * T.beta B i = 0) → B = 0)
    (ht : 3 ≤ Module.finrank K (M3Conductor.conductor (T.zeroBetaCode eta) (T.maskSpace eta))) :
    Module.finrank K (T.conductorE eta) ≤ 1 := by
  let alg := T.toIvanov h
  have hm : alg.toCoefficients.alphaOn (MMRank.coordinateHyperplane eta) = T.maskSpace eta :=
    T.ivanov_maskSpace h eta heta
  have hb : alg.toCoefficients.betaInto (MMRank.coordinateHyperplane eta) = T.zeroBetaCode eta :=
    T.ivanov_zeroBetaCode h eta
  have hgam : alg.toCoefficients.gamma.range = T.testCode := by
    change (T.toIvanov h).toCoefficients.gamma.range = T.gammaLin.range
    rw [T.ivanov_gammaLin h]
  have hzero : ∀ a ∈ T.maskSpace eta, ∀ b ∈ T.zeroBetaCode eta,
      a * b = 0 → a = 0 ∨ b = 0 := by
    intro a ha b hb hab
    obtain ⟨u,rfl⟩ := ha
    obtain ⟨B,hB,rfl⟩ := Submodule.mem_map.mp hb
    by_cases hu : u = 0
    · left
      rw [hu,map_zero]
    · right
      have hB0 := hnz u hu B (fun i => congrFun hab i)
      rw [hB0,map_zero]
  have ht' : 3 ≤ Module.finrank K (MMRank.conductor (T.zeroBetaCode eta) (T.maskSpace eta)) := by
    rwa [← conductor_eq_ivanov]
  have hbound := alg.saturated_finrank_le_one_of_secondConductor_ge_three hP hQ hS eta heta
    (by rw [hm]; exact h1) (by rw [hm,hb]; exact hzero) (by rw [hm,hb]; exact ht')
  rw [hm,hgam,← conductor_eq_ivanov,← productSpan_eq_mul] at hbound
  exact hbound

#print axioms MatrixTape.ivanov_maskSpace
#print axioms MatrixTape.ivanov_zeroBetaCode
#print axioms conductor_eq_ivanov
#print axioms productSpan_eq_mul
#print axioms MatrixTape.BrentExact.secondConductor_ge_three_physical_le_one
end M3Foundation
