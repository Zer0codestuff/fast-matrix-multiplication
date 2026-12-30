import HopfBound
import Mathlib.Tactic.FieldSimp
/-! Normalized coordinate codes attached to an actual rectangular Brent tape. -/
open scoped BigOperators
namespace M3Conductor
variable {K I : Type*} [Field K] [Fintype I]

theorem conductor_le_of_one {M N : Submodule K (I → K)} (h : 1 ∈ M) :
    conductor N M ≤ N := by
  intro d hd
  simpa using hd 1 h

theorem conductor_le_productSpan_of_one {M N : Submodule K (I → K)}
    (h : 1 ∈ M) : conductor N M ≤ productSpan M (conductor N M) := by
  intro d hd
  simpa using mul_mem_productSpan h hd

theorem span_two_of_finrank_two (M : Submodule K (I → K))
    (h1 : (1 : I → K) ∈ M) (h10 : (1 : I → K) ≠ 0)
    (hd : Module.finrank K M = 2) :
    ∃ x ∈ M, M = Submodule.span K ({1,x} : Set (I → K)) := by
  let L : Submodule K (I → K) := K ∙ 1
  have hl : L ≤ M := (Submodule.span_singleton_le_iff_mem _ _).2 h1
  have hl1 : Module.finrank K L = 1 := finrank_span_singleton h10
  have hlt : L < M := lt_of_le_of_ne hl (fun he => by rw [he,hd] at hl1; omega)
  obtain ⟨x,hx,hxL⟩ := exists_mem_notMem_of_lt hlt
  refine ⟨x,hx,?_⟩
  have hs : L ⊔ K ∙ x ≤ M := sup_le hl ((Submodule.span_singleton_le_iff_mem _ _).2 hx)
  have hd' := Submodule.finrank_sup_span_singleton hxL
  have he : L ⊔ K ∙ x = M := Submodule.eq_of_le_of_finrank_le hs (by omega)
  rw [← he]
  change (K ∙ 1) ⊔ (K ∙ x) = _
  rw [← Submodule.span_union]
  congr 1

theorem span_three_of_finrank_three (M : Submodule K (I → K))
    (h1 : (1 : I → K) ∈ M) (h10 : (1 : I → K) ≠ 0)
    (hd : Module.finrank K M = 3) :
    ∃ x ∈ M, ∃ y ∈ M, M = Submodule.span K ({1,x,y} : Set (I → K)) := by
  let L : Submodule K (I → K) := K ∙ 1
  have hl : L ≤ M := (Submodule.span_singleton_le_iff_mem _ _).2 h1
  have hl1 : Module.finrank K L = 1 := finrank_span_singleton h10
  have hlt : L < M := lt_of_le_of_ne hl (fun he => by rw [he,hd] at hl1; omega)
  obtain ⟨x,hx,hxL⟩ := exists_mem_notMem_of_lt hlt
  let L' := L ⊔ K ∙ x
  have hl' : L' ≤ M := sup_le hl ((Submodule.span_singleton_le_iff_mem _ _).2 hx)
  have hd' : Module.finrank K L' = 2 := by
    change Module.finrank K (↑(L ⊔ K ∙ x) : Type _) = 2
    rw [Submodule.finrank_sup_span_singleton hxL,hl1]
  have hlt' : L' < M := lt_of_le_of_ne hl' (fun he => by rw [he,hd] at hd'; omega)
  obtain ⟨y,hy,hyL⟩ := exists_mem_notMem_of_lt hlt'
  refine ⟨x,hx,y,hy,?_⟩
  have hs : L' ⊔ K ∙ y ≤ M := sup_le hl' ((Submodule.span_singleton_le_iff_mem _ _).2 hy)
  have hd'' := Submodule.finrank_sup_span_singleton hyL
  have he : L' ⊔ K ∙ y = M := Submodule.eq_of_le_of_finrank_le hs (by omega)
  rw [← he]
  change (K ∙ 1 ⊔ K ∙ x) ⊔ K ∙ y = _
  rw [← Submodule.span_union,← Submodule.span_union]
  congr 1
  ext a; simp; tauto

end M3Conductor

namespace M3Foundation
open M3Conductor
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

def rightApply (eta : Q → K) : Matrix S Q K →ₗ[K] (S → K) where
  toFun B := B.mulVec eta
  map_add' B C := by simp [Matrix.add_mulVec]
  map_smul' a B := by simp [Matrix.smul_mulVec]

theorem rightApply_surjective (eta : Q → K) (h : eta ≠ 0) :
    Function.Surjective (rightApply (S := S) eta) := by
  classical
  obtain ⟨q0,hq0⟩ := M3Pointcap.exists_nonzero_coord h
  intro v
  refine ⟨fun s q => if q = q0 then v s / eta q0 else 0,?_⟩
  funext s
  simp [rightApply,Matrix.mulVec,dotProduct,ite_mul,hq0]

def MatrixTape.zeroBetaCode (T : MatrixTape K P Q S I) (eta : Q → K) :
    Submodule K (I → K) := (rightApply (S := S) eta).ker.map T.betaLin

theorem MatrixTape.BrentExact.finrank_maskSpace [Nonempty S]
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (eta : Q → K) (heta : eta ≠ 0) :
    Module.finrank K (T.maskSpace eta) = Fintype.card P := by
  obtain ⟨q0,hq0⟩ := M3Pointcap.exists_nonzero_coord heta
  have hi : Function.Injective (T.maskLin eta) := by
    intro u v he
    have he' := h.alphaLin_injective he
    funext p
    have hh : eta q0 * u p = eta q0 * v p := congrFun (congrFun he' q0) p
    exact mul_left_cancel₀ hq0 hh
  exact (LinearEquiv.ofInjective _ hi).finrank_eq.symm.trans (Module.finrank_fintype_fun_eq_card K)

theorem MatrixTape.BrentExact.finrank_testCode [Nonempty Q]
    {T : MatrixTape K P Q S I} (h : T.BrentExact) :
    Module.finrank K T.testCode = Fintype.card P * Fintype.card S := by
  change Module.finrank K T.gammaLin.range = _
  rw [← (LinearEquiv.ofInjective _ h.gammaLin_injective).finrank_eq,Module.finrank_matrix,Module.finrank_self,mul_one]

theorem MatrixTape.BrentExact.finrank_zeroBetaCode [Nonempty P]
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (eta : Q → K) (heta : eta ≠ 0) :
    Module.finrank K (T.zeroBetaCode eta) + Fintype.card S =
      Fintype.card S * Fintype.card Q := by
  have hr := LinearMap.finrank_range_add_finrank_ker (rightApply (S := S) eta)
  rw [LinearMap.range_eq_top.mpr (rightApply_surjective eta heta),
    finrank_top,Module.finrank_fintype_fun_eq_card,Module.finrank_matrix,Module.finrank_self,mul_one] at hr
  have he := (Submodule.equivMapOfInjective T.betaLin h.betaLin_injective
    (rightApply (S := S) eta).ker).finrank_eq
  change Module.finrank K (rightApply (S := S) eta).ker =
    Module.finrank K (T.zeroBetaCode eta) at he
  omega

theorem MatrixTape.BrentExact.dot_native
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (A : Matrix Q P K) (B : Matrix S Q K) (C : Matrix P S K) :
    dotProduct (T.gammaLin C) ((T.alphaLin A)*(T.betaLin B)) =
      tracePairLin C (B*A) := by
  rw [← h.mul_eq A B,map_sum]
  simp only [dotProduct,Pi.mul_apply,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i hi
  change T.gamma C i * (T.alpha A i * T.beta B i) =
    T.alpha A i * T.beta B i * (tracePairLin C (T.W i))
  change (tracePairLin C (T.W i)) * _ = _
  ring

theorem MatrixTape.BrentExact.zeroBeta_orth
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (eta : Q → K) :
    ∀ n ∈ T.testCode, ∀ b ∈ T.zeroBetaCode eta, ∀ m ∈ T.maskSpace eta,
      dotProduct n (m*b) = 0 := by
  intro n hn b hb m hm
  obtain ⟨C,rfl⟩ := hn
  obtain ⟨B,hB,rfl⟩ := Submodule.mem_map.mp hb
  obtain ⟨u,rfl⟩ := hm
  have hB0 : B.mulVec eta = 0 := hB
  have he : B * outerColumnLin eta u = 0 := by
    ext s p
    change (∑ q, B s q * (eta q * u p)) = 0
    simp_rw [← mul_assoc,← Finset.sum_mul]
    change (B.mulVec eta) s * u p = 0
    rw [hB0]; simp
  change dotProduct (T.gammaLin C) (T.alphaLin (outerColumnLin eta u)*T.betaLin B) = 0
  rw [h.dot_native,he,map_zero]

theorem MatrixTape.BrentExact.zeroBeta_conductor_hopf [Nonempty P] [Nonempty S]
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (eta : Q → K)
    (heta : eta ≠ 0) (hP : Fintype.card P = 3)
    (hB : Module.finrank K (T.zeroBetaCode eta) = 3)
    (h1 : 1 ∈ T.maskSpace eta)
    (hnz : ∀ u : P → K, u ≠ 0 → ∀ B : Matrix S Q K,
      (∀ i, T.maskLin eta u i * T.beta B i = 0) → B = 0) :
    Module.finrank K (conductor (T.zeroBetaCode eta) (T.maskSpace eta)) ≤ 1 := by
  let M := T.maskSpace eta
  let Z := conductor (T.zeroBetaCode eta) M
  have hm := h.finrank_maskSpace eta heta
  change Module.finrank K M = _ at hm
  have hM : M ≠ ⊥ := by
    intro he
    rw [he,finrank_bot] at hm
    omega
  by_cases hZ : Z = ⊥
  · change Module.finrank K Z ≤ 1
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
    change Module.finrank K Z ≤ 1
    omega

#print axioms rightApply_surjective
#print axioms MatrixTape.BrentExact.finrank_maskSpace
#print axioms MatrixTape.BrentExact.finrank_testCode
#print axioms MatrixTape.BrentExact.finrank_zeroBetaCode
#print axioms MatrixTape.BrentExact.zeroBeta_orth
#print axioms MatrixTape.BrentExact.zeroBeta_conductor_hopf
end M3Foundation
